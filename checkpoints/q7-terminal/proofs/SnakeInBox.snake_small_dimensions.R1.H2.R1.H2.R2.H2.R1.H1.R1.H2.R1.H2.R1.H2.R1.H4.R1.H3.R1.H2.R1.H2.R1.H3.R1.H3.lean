import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360486915)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 648721082183211673325238550535)))) (.fork (.fork (leaf 4210951) (leaf 40133852209159)) (.fork (leaf 40133852209157) (.fork (leaf 653673446877058986333161201668) (leaf 653673446877058986333161201670))))) (.fork (.fork (.fork (leaf 653673446877058981934644903940) (leaf 653673445696395303623195672580)) (.fork (leaf 4227337) (.fork (leaf 4342025) (leaf 4374793)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 42334217674757)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 43433863536647)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 61028197326863) (leaf 4210959)))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))))) (.fork (.fork (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4342037)))) (.fork (.fork (leaf 30238247673863) (leaf 48930482233365)) (.fork (leaf 84114854322197) (.fork (leaf 84118612418581) (leaf 84114854322185)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84116465000473) (leaf 84118612484121)) (.fork (leaf 53332286906393) (.fork (leaf 85216110813211) (leaf 85216110829595)))) (.fork (.fork (leaf 85216110796811) (leaf 85218258542619)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))) (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 34636831121435) (.fork (leaf 52229017165851) (leaf 52228882915351)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 53328528793625)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777241) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (leaf 713101822022495500225963294736)) (.fork (leaf 70925010083873) (.fork (leaf 4342049) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724199943) (leaf 56628540137479)))) (.fork (.fork (leaf 32438747504683) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4374829) (leaf 61027123585067)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 35737416622125) (.fork (leaf 62125695688749) (leaf 62126769446957)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4276531)))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 65425170161715)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100609542250547) (leaf 100613300412471)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 767558489956262898957153517590)))) (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 4210999) (.fork (leaf 35737953558581) (leaf 66524279136309))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897)))) (.fork (.fork (leaf 66524816023577) (leaf 772530197463219540782976663576)) (.fork (leaf 70926620696633) (.fork (leaf 4276537) (leaf 34638576115739)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 12, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 35738356228129) (leaf 35738222010401)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953509409) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)))) (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 4243781) (.fork (leaf 4342085) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 4211015) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))) (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342091)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391243) (leaf 51132458688581)) (.fork (leaf 51132727140365) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093)))) (.fork (.fork (leaf 52232104534087) (leaf 61029271330891)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 44535523156041)))) (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 62128917192783))))) (.fork (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 63227757764691)))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 51133264076821)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 4342101)) (.fork (leaf 52232641470535) (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654))))) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391)) (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 53332287348821)))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 66526426882121)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 52233044189211))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 68725718605901)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 53332690034775) (leaf 53332690034767))))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4391263)) (.fork (leaf 53332555800657) (.fork (leaf 53332555800609) (leaf 53332555735073)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801751228515)))) (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (leaf 64328209031237)) (.fork (leaf 55531981545509) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 65428391780451) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 66527500755017) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 70926621089897)) (.fork (leaf 4276585) (.fork (leaf 67627415068771) (leaf 61030076801099)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 58830516477995) (.fork (leaf 62129722712109) (leaf 68726792478765))))) (.fork (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (leaf 62129856929871)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897103)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 906244044492244896076461097006) (leaf 4260207)))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64329148555347) (leaf 67627952005219)) (.fork (leaf 65428660183123) (.fork (leaf 65428660183091) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (leaf 70926889590901)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511255)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 66528440393833) (.fork (leaf 66528440393785) (leaf 66528306077785))))) (.fork (.fork (.fork (leaf 66528306077753) (leaf 66528305946681)) (.fork (leaf 66527500640313) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 68727732068443) (leaf 68727732068411))))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595)))) (.fork (.fork (leaf 137997098901563) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525)))) (.fork (.fork (leaf 4391293) (leaf 69827243728959)) (.fork (leaf 69826975096895) (.fork (leaf 4235779) (leaf 70927023841393))))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023611969) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4571523) (leaf 81922811273347)))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4538757)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4505991)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 88520954880137) (leaf 101716168220809))))) (.fork (.fork (.fork (leaf 119310501748873) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 88520417992845) (.fork (leaf 114908697059469) (leaf 114909770817677))))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 119311307055253)))) (.fork (.fork (leaf 134704470073493) (leaf 4522389)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 101717107744919) (leaf 119311441272983)))) (.fork (.fork (leaf 4407703) (leaf 101715631349911)) (.fork (leaf 101715631349909) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571545) (leaf 87421711769627)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627)))) (.fork (.fork (leaf 4538779) (leaf 88521223397517)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 87421577519247)) (.fork (leaf 105014032031887) (.fork (leaf 1025081454921766890906921844766) (leaf 4571551)))) (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 88521223381137) (.fork (leaf 106113677893785) (leaf 106113677861009)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1030033819615609698666218127392) (leaf 4424097)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903)))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 128104447402149)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 129204361732267)))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4506029)) (.fork (leaf 96218744414351) (.fork (leaf 105015105872015) (leaf 131403384938639)))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526761)))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241))))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099)))) (.fork (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)) (.fork (leaf 101717107974323) (.fork (leaf 4555187) (leaf 1079557465668652625654730358836)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4555189))))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 100617327796375)) (.fork (leaf 135801968418967) (.fork (leaf 100617327665207) (leaf 105015642742935)))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 106115288719541)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (leaf 101717107875993)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 101716973658265))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 103915996946589)))) (.fork (.fork (leaf 139100905971885) (leaf 106115691372719)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200551833775)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 141304358510783)) (.fork (leaf 141300197744829) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 117111478853765) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108040133912984830020)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311307448517) (leaf 4473285)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 113812943986823)))) (.fork (.fork (leaf 118210990497927) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 128107132035271) (leaf 119311039013061))))) (.fork (.fork (.fork (leaf 128107132035269) (leaf 128107668906181)) (.fork (leaf 128107668971721) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 4424137) (leaf 4473289)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (.fork (leaf 131405532684431) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 4587983) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132505178595473) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 1148880900271092483464258715728) (leaf 4506065)) (.fork (leaf 120410953392339) (.fork (leaf 121510599237829) (leaf 134704738771141)))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737994057491022557568221270) (leaf 119311441764553)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 119311441666201)) (.fork (leaf 119311307448473) (.fork (leaf 1168690358751333830316596461656) (leaf 4473305)))) (.fork (.fork (leaf 140202699579599) (leaf 4563499)) (.fork (leaf 127008962797667) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 127008828350631)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 128108474212521) (leaf 132506789159081)) (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 4473321) (leaf 4506089))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773255855)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358904047) (leaf 132507192074449)) (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 141303419314385)))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 134706483716275) (.fork (leaf 138005287166179) (leaf 138005018599603)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134706483601589) (leaf 134705544077493)) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 4473333) (leaf 140204310323383)))) (.fork (.fork (leaf 140204310192311) (leaf 4497955)) (.fork (leaf 140204713140347) (.fork (leaf 140204578857083) (leaf 140204578791547))))) (.fork (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 141304358985951) (leaf 1262776220732490710621275799678)))) (.fork (.fork (leaf 4432411) (leaf 4588031)) (.fork (leaf 141304359002353) (.fork (leaf 141304358904001) (leaf 1089541)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2089087) (.fork (leaf 2105473) (leaf 99516070404121)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000454344751) (leaf 138000722780211)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 138003004481621)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 16107266160)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 13422977096) (.fork (leaf 13825630286) (leaf 14228283476)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 16107462768)))) (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 100067638165556)))) (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 131953475846196) (.fork (leaf 105565330604086) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 113262583201856)))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14228676692) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 131954818023496) (leaf 116562057658446)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 1 41 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 42 0 (by decide)),⟨(jointC h 35 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 117661971955796)) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2465803)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307))))) (.fork (.fork (.fork (leaf 2727947) (leaf 2891787)) (.fork (leaf 2891915) (.fork (leaf 3022859) (leaf 3022987)))) (.fork (.fork (leaf 3088395) (leaf 3121163)) (.fork (leaf 3121291) (.fork (leaf 3285003) (leaf 3285131)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 1 47 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩,⟨(endpointC h 4 1 61 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3350539) (leaf 3350667)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891)))) (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 4071435))))) (.fork (.fork (.fork (leaf 4071563) (leaf 21543125008)) (.fork (leaf 22079995920) (.fork (leaf 23690608656) (leaf 24764350480)))) (.fork (.fork (leaf 25301221392) (leaf 25569656848)) (.fork (leaf 27448705040) (.fork (leaf 28522446864) (leaf 28925100048)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 11 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 35 0 (by decide)),⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 11 1 (by decide)),⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29327753232) (leaf 29461970960)) (.fork (leaf 30133059600) (.fork (leaf 33354285072) (leaf 2629779)))) (.fork (.fork (leaf 2891923) (leaf 3022995)) (.fork (leaf 3088531) (.fork (leaf 3121299) (leaf 3350675))))) (.fork (.fork (.fork (leaf 3481747) (leaf 3530899)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3842195)))) (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩,⟨(endpointC h 7 0 31 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2891811) (.fork (leaf 2891939) (leaf 3022883)))) (.fork (.fork (leaf 3023011) (leaf 3088419)) (.fork (leaf 3121187) (.fork (leaf 3121315) (leaf 3285027))))) (.fork (.fork (.fork (leaf 3285155) (leaf 3350563)) (.fork (leaf 3350691) (.fork (leaf 3481635) (leaf 3481763)))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3596451) (.fork (leaf 3678243) (leaf 3678371)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 1 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 0 61 0 (by decide)),⟨(endpointC h 16 1 61 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 0 11 1 (by decide))⟩,⟨(endpointC h 16 1 11 1 (by decide)),⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 26 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743907) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 21543370798) (leaf 22080241710)))) (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26106773550))))) (.fork (.fork (.fork (leaf 26912079918) (leaf 27448950830)) (.fork (leaf 28522692654) (.fork (leaf 30133305390) (leaf 30670176302)))) (.fork (.fork (leaf 33354530862) (leaf 20201242676)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22348726324)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 21 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22482944052) (leaf 22885597236)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25301516340)))) (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 27448999988) (.fork (leaf 28522741812) (leaf 28925394996))))) (.fork (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 31072878644) (.fork (leaf 33354580020) (leaf 21543436342)))) (.fork (.fork (leaf 22080307254) (leaf 22348742710)) (.fork (leaf 22482960438) (.fork (leaf 23690919990) (leaf 24764661814)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 41 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 11 1 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩,⟨(endpointC h 25 0 38 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩,⟨(endpointC h 26 0 38 0 (by decide)),⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 27449016374) (.fork (leaf 28522758198) (leaf 30133370934)))) (.fork (.fork (leaf 33354596406) (leaf 21543518272)) (.fork (leaf 22080389184) (.fork (leaf 22348824640) (leaf 23691001920))))) (.fork (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 27449098304)))) (.fork (.fork (leaf 28522840128) (leaf 28925493312)) (.fork (leaf 29328146496) (.fork (leaf 30133452864) (leaf 30670323776)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 11 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 61 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩,⟨(endpointC h 31 0 25 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31072976960) (leaf 31609847872)) (.fork (leaf 33354678336) (.fork (leaf 2482243) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2891843))))) (.fork (.fork (.fork (leaf 2891971) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3088451) (leaf 3088579)))) (.fork (.fork (leaf 3121219) (leaf 3121347)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3350723)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 42 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 1 55 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 1 61 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3678275)))) (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4186307))))) (.fork (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 23691067464) (.fork (leaf 24764809288) (leaf 25301680200)))) (.fork (.fork (leaf 25570115656) (leaf 26912292936)) (.fork (leaf 27449163848) (.fork (leaf 28522905672) (leaf 28925558856)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩,⟨(endpointC h 35 0 47 0 (by decide)),⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩,⟨(endpointC h 35 0 11 1 (by decide)),⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328212040) (leaf 30133518408)) (.fork (leaf 33354743880) (.fork (leaf 20738326606) (leaf 21543632974)))) (.fork (.fork (leaf 22080503886) (leaf 22348939342)) (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 25301729358))))) (.fork (.fork (.fork (leaf 25570164814) (leaf 26107035726)) (.fork (leaf 26912342094) (.fork (leaf 27449213006) (leaf 28522954830)))) (.fork (.fork (leaf 28925608014) (leaf 29328261198)) (.fork (leaf 30133567566) (.fork (leaf 34294317134) (leaf 20335722580)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩,⟨(endpointC h 38 0 47 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 1 1 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 62 1 (by decide)),(endpointC h 41 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 22348988500) (.fork (leaf 22483206228) (leaf 23691165780)))) (.fork (.fork (leaf 24764907604) (leaf 25301778516)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 27449262164))))) (.fork (.fork (.fork (leaf 28523003988) (leaf 30133616724)) (.fork (leaf 33354842196) (.fork (leaf 34294366292) (leaf 21543698518)))) (.fork (.fork (leaf 22080569430) (leaf 23691182166)) (.fork (leaf 24764923990) (.fork (leaf 25570230358) (leaf 26912407638)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩,⟨(endpointC h 41 0 37 0 (by decide)),⟨(endpointC h 41 0 38 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩,⟨(endpointC h 41 0 61 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 41 0 62 1 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 47 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449278550) (leaf 28523020374)) (.fork (leaf 29328326742) (.fork (leaf 30133633110) (leaf 33354858582)))) (.fork (.fork (leaf 34294382678) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22349217904))))) :=
  ⟨⟨⟨(endpointC h 42 0 11 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 25 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 62 1 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691395184) (leaf 25570443376)) (.fork (leaf 26107314288) (.fork (leaf 26912620656) (leaf 27449491568)))) (.fork (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29328539760))) (.fork (leaf 30133846128) (.fork (leaf 31476023408) (leaf 33355071600))))) :=
  ⟨⟨⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 55 0 1 1 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩,⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360486915)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 648721082183211673325238550535)))) (.fork (.fork (leaf 4210951) (leaf 40133852209159)) (.fork (leaf 40133852209157) (.fork (leaf 653673446877058986333161201668) (leaf 653673446877058986333161201670))))) (.fork (.fork (.fork (leaf 653673446877058981934644903940) (leaf 653673445696395303623195672580)) (.fork (leaf 4227337) (.fork (leaf 4342025) (leaf 4374793)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 42334217674757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 43433863536647)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 61028197326863) (leaf 4210959)))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))))) (.fork (.fork (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4342037)))) (.fork (.fork (leaf 30238247673863) (leaf 48930482233365)) (.fork (leaf 84114854322197) (.fork (leaf 84118612418581) (leaf 84114854322185)))))) (.fork (.fork (.fork (.fork (leaf 84116465000473) (leaf 84118612484121)) (.fork (leaf 53332286906393) (.fork (leaf 85216110813211) (leaf 85216110829595)))) (.fork (.fork (leaf 85216110796811) (leaf 85218258542619)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))) (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 34636831121435) (.fork (leaf 52229017165851) (leaf 52228882915351)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 53328528793625)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777241) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (leaf 713101822022495500225963294736)) (.fork (leaf 70925010083873) (.fork (leaf 4342049) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724199943) (leaf 56628540137479)))) (.fork (.fork (leaf 32438747504683) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))))) (.fork (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4374829) (leaf 61027123585067)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 35737416622125) (.fork (leaf 62125695688749) (leaf 62126769446957))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4276531)))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 65425170161715)))))) (.fork (.fork (.fork (.fork (leaf 100609542250547) (leaf 100613300412471)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 767558489956262898957153517590)))) (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 4210999) (.fork (leaf 35737953558581) (leaf 66524279136309))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897)))) (.fork (.fork (leaf 66524816023577) (leaf 772530197463219540782976663576)) (.fork (leaf 70926620696633) (.fork (leaf 4276537) (leaf 34638576115739))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 35738356228129) (leaf 35738222010401)))))) (.fork (.fork (.fork (.fork (leaf 35737953509409) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)))) (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 4243781) (.fork (leaf 4342085) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 4211015) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))))) (.fork (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))) (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391243) (leaf 51132458688581)) (.fork (leaf 51132727140365) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093)))) (.fork (.fork (leaf 52232104534087) (leaf 61029271330891)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 44535523156041)))) (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 62128917192783))))) (.fork (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 63227757764691)))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 51133264076821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 4342101)) (.fork (leaf 52232641470535) (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654))))) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391)) (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 53332287348821)))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 66526426882121)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 52233044189211))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 68725718605901)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 53332690034775) (leaf 53332690034767))))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4391263)) (.fork (leaf 53332555800657) (.fork (leaf 53332555800609) (leaf 53332555735073)))))) (.fork (.fork (.fork (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801751228515)))) (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (leaf 64328209031237)) (.fork (leaf 55531981545509) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 65428391780451) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 66527500755017) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313)))))) (.fork (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 70926621089897)) (.fork (leaf 4276585) (.fork (leaf 67627415068771) (leaf 61030076801099)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 58830516477995) (.fork (leaf 62129722712109) (leaf 68726792478765))))) (.fork (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (leaf 62129856929871)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 906244044492244896076461097006) (leaf 4260207)))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 64329148555347) (leaf 67627952005219)) (.fork (leaf 65428660183123) (.fork (leaf 65428660183091) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (leaf 70926889590901)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 66528440393833) (.fork (leaf 66528440393785) (leaf 66528306077785))))) (.fork (.fork (.fork (leaf 66528306077753) (leaf 66528305946681)) (.fork (leaf 66527500640313) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 68727732068443) (leaf 68727732068411))))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595)))) (.fork (.fork (leaf 137997098901563) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525)))) (.fork (.fork (leaf 4391293) (leaf 69827243728959)) (.fork (leaf 69826975096895) (.fork (leaf 4235779) (leaf 70927023841393))))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023611969) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))))) (.fork (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4571523) (leaf 81922811273347)))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4538757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4505991)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))))) (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 88520954880137) (leaf 101716168220809))))) (.fork (.fork (.fork (leaf 119310501748873) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 88520417992845) (.fork (leaf 114908697059469) (leaf 114909770817677))))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 119311307055253)))) (.fork (.fork (leaf 134704470073493) (leaf 4522389)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 101717107744919) (leaf 119311441272983)))) (.fork (.fork (leaf 4407703) (leaf 101715631349911)) (.fork (leaf 101715631349909) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 4571545) (leaf 87421711769627)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627)))) (.fork (.fork (leaf 4538779) (leaf 88521223397517)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 87421577519247)) (.fork (leaf 105014032031887) (.fork (leaf 1025081454921766890906921844766) (leaf 4571551)))) (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 88521223381137) (.fork (leaf 106113677893785) (leaf 106113677861009))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030033819615609698666218127392) (leaf 4424097)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903)))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 128104447402149)))))) (.fork (.fork (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 129204361732267)))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4506029)) (.fork (leaf 96218744414351) (.fork (leaf 105015105872015) (leaf 131403384938639)))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))))) (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526761)))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241))))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099)))) (.fork (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)) (.fork (leaf 101717107974323) (.fork (leaf 4555187) (leaf 1079557465668652625654730358836)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4555189))))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 100617327796375)) (.fork (leaf 135801968418967) (.fork (leaf 100617327665207) (leaf 105015642742935)))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 106115288719541)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (leaf 101717107875993)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 101716973658265))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 103915996946589)))) (.fork (.fork (leaf 139100905971885) (leaf 106115691372719)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200551833775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 141304358510783)) (.fork (leaf 141300197744829) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 117111478853765) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108040133912984830020)))))) (.fork (.fork (.fork (.fork (leaf 119311307448517) (leaf 4473285)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 113812943986823)))) (.fork (.fork (leaf 118210990497927) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 128107132035271) (leaf 119311039013061))))) (.fork (.fork (.fork (leaf 128107132035269) (leaf 128107668906181)) (.fork (leaf 128107668971721) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 4424137) (leaf 4473289))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (.fork (leaf 131405532684431) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 4587983) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132505178595473) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 1148880900271092483464258715728) (leaf 4506065)) (.fork (leaf 120410953392339) (.fork (leaf 121510599237829) (leaf 134704738771141)))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737994057491022557568221270) (leaf 119311441764553)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 119311441666201)) (.fork (leaf 119311307448473) (.fork (leaf 1168690358751333830316596461656) (leaf 4473305)))) (.fork (.fork (leaf 140202699579599) (leaf 4563499)) (.fork (leaf 127008962797667) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 127008828350631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 128108474212521) (leaf 132506789159081)) (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 4473321) (leaf 4506089))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773255855)))))) (.fork (.fork (.fork (.fork (leaf 141304358904047) (leaf 132507192074449)) (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 141303419314385)))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 134706483716275) (.fork (leaf 138005287166179) (leaf 138005018599603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134706483601589) (leaf 134705544077493)) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 4473333) (leaf 140204310323383)))) (.fork (.fork (leaf 140204310192311) (leaf 4497955)) (.fork (leaf 140204713140347) (.fork (leaf 140204578857083) (leaf 140204578791547))))) (.fork (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 141304358985951) (leaf 1262776220732490710621275799678)))) (.fork (.fork (leaf 4432411) (leaf 4588031)) (.fork (leaf 141304359002353) (.fork (leaf 141304358904001) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2089087) (.fork (leaf 2105473) (leaf 99516070404121)))))) (.fork (.fork (.fork (.fork (leaf 138000454344751) (leaf 138000722780211)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 138003004481621)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 16107266160)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 13422977096) (.fork (leaf 13825630286) (leaf 14228283476)))))) (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 16107462768)))) (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 100067638165556)))) (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 131953475846196) (.fork (leaf 105565330604086) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))))) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 113262583201856)))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14228676692) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 131954818023496) (leaf 116562057658446)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 117661971955796)) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2465803)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307))))) (.fork (.fork (.fork (leaf 2727947) (leaf 2891787)) (.fork (leaf 2891915) (.fork (leaf 3022859) (leaf 3022987)))) (.fork (.fork (leaf 3088395) (leaf 3121163)) (.fork (leaf 3121291) (.fork (leaf 3285003) (leaf 3285131)))))) (.fork (.fork (.fork (.fork (leaf 3350539) (leaf 3350667)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891)))) (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 4071435))))) (.fork (.fork (.fork (leaf 4071563) (leaf 21543125008)) (.fork (leaf 22079995920) (.fork (leaf 23690608656) (leaf 24764350480)))) (.fork (.fork (leaf 25301221392) (leaf 25569656848)) (.fork (leaf 27448705040) (.fork (leaf 28522446864) (leaf 28925100048))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29327753232) (leaf 29461970960)) (.fork (leaf 30133059600) (.fork (leaf 33354285072) (leaf 2629779)))) (.fork (.fork (leaf 2891923) (leaf 3022995)) (.fork (leaf 3088531) (.fork (leaf 3121299) (leaf 3350675))))) (.fork (.fork (.fork (leaf 3481747) (leaf 3530899)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3842195)))) (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))))) (.fork (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2891811) (.fork (leaf 2891939) (leaf 3022883)))) (.fork (.fork (leaf 3023011) (leaf 3088419)) (.fork (leaf 3121187) (.fork (leaf 3121315) (leaf 3285027))))) (.fork (.fork (.fork (leaf 3285155) (leaf 3350563)) (.fork (leaf 3350691) (.fork (leaf 3481635) (leaf 3481763)))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3596451) (.fork (leaf 3678243) (leaf 3678371))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3743907) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 21543370798) (leaf 22080241710)))) (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26106773550))))) (.fork (.fork (.fork (leaf 26912079918) (leaf 27448950830)) (.fork (leaf 28522692654) (.fork (leaf 30133305390) (leaf 30670176302)))) (.fork (.fork (leaf 33354530862) (leaf 20201242676)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22348726324)))))) (.fork (.fork (.fork (.fork (leaf 22482944052) (leaf 22885597236)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25301516340)))) (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 27448999988) (.fork (leaf 28522741812) (leaf 28925394996))))) (.fork (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 31072878644) (.fork (leaf 33354580020) (leaf 21543436342)))) (.fork (.fork (leaf 22080307254) (leaf 22348742710)) (.fork (leaf 22482960438) (.fork (leaf 23690919990) (leaf 24764661814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 27449016374) (.fork (leaf 28522758198) (leaf 30133370934)))) (.fork (.fork (leaf 33354596406) (leaf 21543518272)) (.fork (leaf 22080389184) (.fork (leaf 22348824640) (leaf 23691001920))))) (.fork (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 27449098304)))) (.fork (.fork (leaf 28522840128) (leaf 28925493312)) (.fork (leaf 29328146496) (.fork (leaf 30133452864) (leaf 30670323776)))))) (.fork (.fork (.fork (.fork (leaf 31072976960) (leaf 31609847872)) (.fork (leaf 33354678336) (.fork (leaf 2482243) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2891843))))) (.fork (.fork (.fork (leaf 2891971) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3088451) (leaf 3088579)))) (.fork (.fork (leaf 3121219) (leaf 3121347)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3350723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3678275)))) (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4186307))))) (.fork (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 23691067464) (.fork (leaf 24764809288) (leaf 25301680200)))) (.fork (.fork (leaf 25570115656) (leaf 26912292936)) (.fork (leaf 27449163848) (.fork (leaf 28522905672) (leaf 28925558856)))))) (.fork (.fork (.fork (.fork (leaf 29328212040) (leaf 30133518408)) (.fork (leaf 33354743880) (.fork (leaf 20738326606) (leaf 21543632974)))) (.fork (.fork (leaf 22080503886) (leaf 22348939342)) (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 25301729358))))) (.fork (.fork (.fork (leaf 25570164814) (leaf 26107035726)) (.fork (leaf 26912342094) (.fork (leaf 27449213006) (leaf 28522954830)))) (.fork (.fork (leaf 28925608014) (leaf 29328261198)) (.fork (leaf 30133567566) (.fork (leaf 34294317134) (leaf 20335722580))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 22348988500) (.fork (leaf 22483206228) (leaf 23691165780)))) (.fork (.fork (leaf 24764907604) (leaf 25301778516)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 27449262164))))) (.fork (.fork (.fork (leaf 28523003988) (leaf 30133616724)) (.fork (leaf 33354842196) (.fork (leaf 34294366292) (leaf 21543698518)))) (.fork (.fork (leaf 22080569430) (leaf 23691182166)) (.fork (leaf 24764923990) (.fork (leaf 25570230358) (leaf 26912407638)))))) (.fork (.fork (.fork (.fork (leaf 27449278550) (leaf 28523020374)) (.fork (leaf 29328326742) (.fork (leaf 30133633110) (leaf 33354858582)))) (.fork (.fork (leaf 34294382678) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22349217904))))) (.fork (.fork (.fork (leaf 23691395184) (leaf 25570443376)) (.fork (leaf 26107314288) (.fork (leaf 26912620656) (leaf 27449491568)))) (.fork (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29328539760))) (.fork (leaf 30133846128) (.fork (leaf 31476023408) (leaf 33355071600))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,35421459800942293979139,43893531317140859200334999466348549,62721974620447916003342,29856974738307892275596510602104848,329669314667782341886561420658827857937,1862084285640941804983915515925,29856945013238511299420266272559126,249914984625692740376979467474434691095,26611551472501694385986224773140518,3644649027684030516660369002543,43974660955555465882030788471492656,204715715923834479875035254791665913907,252573765106094788093570493781053444149,2795589178279578608743152335584827031729545696354209435706,43567507215594198805125342282715196,252573765135816230549585931142220648509,42512821916204311943080085215842366,252573765106100831984798803976665862210,65041907921175605201674990179909239969990794612810,3763488851832612090560235606092,19180040270022906191279623248289334568771031119,32886730854116157514563312765433374896712696565844,29856974738307891843248747082846296,244597423605431251298329449129104019548,204715716399240931661029344854877540450,43567269502090665129625028923592805,6253333159251664197366657288734209573450635047274383052902,252573765581478272060221599536183152745,17525824332698954829484502415052908,233962301535226727747133575536386150510,3169205089899514502266808701039,281811994949073091083036218040371122288,34400878286054996355003299541553267,139864739956,140940972150,145237708919,110339657849,3644650234838908657026756776058,281815159004971260743622292214492958844,3644650234838908665822849798269,252573765135816230549585931148931764351,271179793743935201530920368754601496704,24989711405599679413259709092335746,111951057028,42269670743487100654289191162679430,29856974738307892383682901658996871,149531234440,129667010697,139865002122,149533528203,212692057483959033993285391561339703436,212692057414605377573633345066795798669,140938743950,3347527697054309484932488564879,129667797138,146311647379,281811264772426257750606996552715341973,142013272214,3644632100508856551023087980697,285803329829589708031888176537700602011,1287211731688800043706501192404475069912759643485245597,3288099320137791868688260272286,3288099321908733349556975440031,30507200271690417960916900147597473,3268289863133344097525284802722,26854801702185222375792807223038116,28337441763843861024934,2314078288610224768659475242361886428565680,212692057929625910616795628322530791672,233962301564951795799709967101868380456,233962301564954213651349200758264303913,763339390025471147872255084604825497445779221895352628,230707273534196588899778504400459311905473869713085385019087295093796942385517,124962117781848481573545151930575917424,212692057483959033993285395959386706289,3169281252668872079474821173620,220668398984603230484223859161219600758,1677031139817766893050037790876274155721079,249914984595977343288003923809345999227,212692057335377215059369014069516308861,3624840776063483376198047175038,225985960004859882678661500509356691839,15482503000894379133810356135731280802727098923186678933351730136754360127760468808088,265862476112590165051119559366939251098,1904778991048910978919210083271349522018016851096394053236377110419037388035068369,1889953984792138484240562982509065399764118044164554058802218602348599843098202617,1889953984792259815527935319001627664313228009424465750524352697675114820336620028,421297581372037185107695190489769229442350395999925107583707779583]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 12462989961605410209402518793576094175696101275455569169990202543517771101753027591909763770962874880196433388284899560241927294759670305314764807145113936890789674428408474790462917982884177087272927115151237862517115855892598769651647045811780005536829479785317108247527228178442095611577590776010262999169706503173387305112254510251024882121547323765875364054680281653675944076740420698279618300073807984312196437505332271112102192381098153981497452720529766428556756106959280607691085760536627701634469957610519983935623106153444661533524823622778107555197559603216116596513157537497462113102774490797084701958059231897457506422652838916566233698416397275054645426112643373194731770677978725010059479433799921447955817920621834380344120720989770903908787966475016450735600241919327568464957934398059834462247618066310646261070759385350127960037761457924887681950025731595755804808334486224367204625928619214652712028949420172799748200862509589441049692278726311656440223822628740690358976978957117650810205183515278180404905353356698919121243961439241539997744147622014706282600915684242222899398974437845493701556502705998271009731655194294164138452519444922829663267305125280161723174676017837168101423706998712626044400491025736424522699111874636744518750204786301649542991481893579021508902037275378760322083795866342609146047532255378913081377434009338320299779578802488950936886474734554361840911899184746557417804783709320069018970785574958328568694752909475597796392272652618372221419660159832359391940540573628379977422787028260385914934595164605607128498759632254370527761537562482805874898613666765063333692000532722862810827886102306284609586558019684031183343573113709837682722898078385325957172174113473029502766176246970301213766366359816992625887258536038007575497553010520078527955206696957254122059385207907030635349039985314784186469958708312283714840959549104937703619925631394170738948764606685606509471576313780722042048273580703951421803406246265042147506662422539868321566068224883795946507181837783531176259158242550109927928780242124186284060807947120758740494588977215902935522213629970251643964855912322023136172064420779349872506427883510973652895506129723173094836177098529459082267230675000530357751141752442272071544651316628164571769730070067907533740822858127700888478619631845003862819930085421350676320349088700353728937283975361226501377606062032500657026544185231956943612527196860824954668768273159296471917954279702365953142957137991251653604871045455588747325952437972336044021677820671734215031427026892203579122719701414313727215331886641823183149065902064700763858662675159783470643144572041837038159635049605279279136984558074648199327293362648367931492144657593184398827841575918331521592017974666050526422968712776766161653253854391992364643059465002836132389494216742480595023459244687684814483738335007869014088862707303530287845993899776492078168503689301400487589606878840606501593772725407056893703006164379531563798655199215939663875834947813560734318062324319930315365353652409984234135769322062038901300651925704643139970595414051226206678612027074713879486546653253287559741315347991255902929480563167278913486811259681816576361378090062)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [34401264525765547754731697400451616,26936109646286007343011323707789859,43162096766047774152942870219264551,24989711368122979023220606944547399,2341300877964058310528334680080217579885131,43242750948432238402841872903017037,66265298808847388578405,285803329997958015855437189731939979879,271179793743935201531046476141237637737,30830530399284353119650688324735594,1731607412549244859683519886320878990940055540758266583479593688959775184582162907673341203056,25962722349988821341376621411570292,265862475835286759219624245176182510203,25962752089563983969351706162401921,2373971972385598695489881776565209921917570,289791500535351403257753963260164870787,4679299420362882635243105253337331794880715414036591036201924973538669060199309587899029563982240558879347335,271179956122054274810828167504234025609,2341300878207387803441047987334787848639117,25962682735907564155164629111149199,29856945013238511299404873109770896,2221506200552036980309000792616955120718481,571203542524692605430443733887842144860496652153430123527097116665086798999046891765947344988228207252115,2341300881777161219535163002771723456516756,25962752089563983807211123655053976,41657524977320113908159717963498964063937754141341,285803329997958016003047179914728379038,42594189297145527381072347183256224,281815565128544398711162796566763541154,35374632025900666463176820036080292,249914984625687903935524994637622907558,4912455596463820795857493037735,29856974723800339286011030179058346,2269384910301549173790316720316906385306086221630789215463429657315681988575663005938158670509,16415090794923741379123705045641839308094575281,44542568424457712653901311507501747,41945152189828673927506035142103736,2733473160643470340087429075647,30830976061325863755319076650914498,4912454387537965143628763894469,34400779250852148744550678072136391,2236792334680197396410021589302356334729262727332134235453251410126011887779449618639224312521,30830530399284353119650679734309579,3704068939758483449699226030797,29856974723799453788243500499112654,2674044785497858175912212894415,24502874109260193320881697697501905,32453915510860388548708139377627860,148460835541,4679299420362482096915244126517063203974450189043231350793550368280416946729451105517508403973988502907392729,22392612138036380899976930207601374,40242836263157024156072184019194593,26936099741556029352577140663915237,1699014836927893069637802373405684837558851005416002330543430027718373988462084172718384091878,265862475865002157194043504385235358440,249914984625692740376979467476850610921,25962752089563983933327306921513707,289791419692923541869961864077247124209,32453915510862602248077768600621813,34401264537855543892709526683783928,42837340469862738669863241236419326,43486615319706200879726026239841025,2232718262727528424240135143768941915754335724556477628210098825449221889000078389738434204422,45110475893359959425771834543510280,45434994447018386152554990564086537,138791064330,138791326475,138792375052,138790015758,138791850767,138791981840,138792112913,138792243986,138793423635,41944676733798531495709248820712212,41944914447302065171209562179834645,139867362070,139863954199,139865527064,139865789209,139866051354,42269433000960491897992718200410908,145236661022,145236923167,145237971744,2204199759058845619029726458287806284152439233033479255443073162936341786983236231340289954593,2204199759058845619032376904131210621499615167045154520701192859158260550803391675851866641186,2220496046869521507719874023795081309440850980182806745448162286531176837381342924989757133605,44218049870799285927118155486925606,140937696039,140938875688,140939399977,140939727658,140939793195,140940448556,42593713841115384949275560861864749,142013141806,142013207343,142014452528,42918232394773811676058716882441009,42918707850803954107855503203832626,143087670067,143086883636,143084786486,143085179703,143085572920,143086752569,143086949178,143087014715,143087276860,43242988661935772078342186262139709,144159970110,144158528319,144160363329,147384931138,147384472387,147385389892,147384996677,147386045254,147386569543,147385914184,147387487049,147387093835,148457952076,148461097805,148458738510,148459787087,148460049235,2253088622490873285100169154809631360017674474481461725458340533720846938177556312288691491668,149531956053,149531693910,2269384910301549173792967166160310722653262155642464480721549353537600752395818450449735357272,150605697881,150605435738,2285681198112225062480464285824181410594497968780116705468518780910517038973769699587625849693,43243404621879115461828206064210782,41945350216704183943947613135672159,8762595218031459531729805416698720,42269611266746657269405941041075041,43567685481380364176538565123380066,119639282215865296166928737912486237027,42270799756893072633023721590887268,44217594224227918884573400583508837,44542112777886345611356556604085094,44866631331544772338139712624661351,45191149885203199064922868645237608,45515668438861625791706024665813865,130278461768362170333713658214304846698,159523262527675440884594720916302336875,136926386599331871045230000882409673580,43893095480028267547037878207058797,44866651141003547727387346268787566,44217831937731452542039522345358191,45515925961823639690518998765474672,44867027501375695995801217406473073,25963197756440607443559670334100338,40242836246231619887554211526120307,1646051901543196431394160136977909109746956855422873178073772534149983958525515455291814581108,1654200045448534375739454802574590587632040293159942532247723173903062226211784167167801955189,14485701100529791900509687312740453290445081731558089436873186870871675075511730130320088808035190,26936753373896771997326899487871863,30830976061325863755319075576124280,26936753365434291260024493385880441,26936753373896771997313700248064890,32291636424574613711617968346076027,3089975717721452691906410320764,3169281252668908119266956415869,3169281252668872081673844429694,2614616411533125878225601500031,2614616411533125878225601434496,2733434475017242671953838478209,4437086614293784211702045217666,4437010451524426632295009489795,4437086614293820249297304687492,30830500683885788332523516058833797,30830500677841897104213320446415750,4952064843050818288247934423943,3763492480381300689683561190280,2614577723545570838075144278921,2614616411532981747643557483402,3644650234838872628229737812875,216680227991626147812073671582868935564,4516285764802221305012859179917,4516285765982939033117443494798,4516285765982939033116906623887,4912455596463784758257938600848,3307889435804919377075756274577,3307908778618033211142551573394,3307908780684086572792720855955,4674761435005335321266385851284,3466384448673483194015612343189,2852291226636452418628463629206,3248480404358026903089242706839,3248480404358026903088705835928,3347527697054273456135469601689,5051104882929962842485103203226,4516285765982812925730270483355,4516266421989107470946063881116,215350837716757361801984392577199215517,3565402728330794740662689600414,3288099321908733349558586053535,3288099321908679299764377228192,4575714142308998702819847902113,4912455596463820795851050587042,4912437462133768681051288769443,4120135278462438794664872514468,4833217762395335503453115126693,280485769175771770241790212776003834790,4437086614293820240499064181671,4437086614293820249297305211816,4437086614293820249295157203881,3169281252668908119269104423850,3644650234838908665829293298603,3644650234838908665829292250028,3307908780684086572792722690989,4595523601084369933857034867630,3248480404358026903089244672943,3248461060364195340917863093168,3248480403177309174984658391985,3248480404357900795702069695410,4476666848432160529054062220211,4476666848432160535651939324852,25962603507745050016945417319617461,220665883688486002845391156710414390198,29856974723800339592255804840252343,29856974723799454148540266781774776,3169272794910591342927906902969,4437085405367964597072870511546,25962722379003041012127721604518843,25962722369331634563314672255538108,220668399459958907385740074008964404157,34401264525766285732600836907078590,26936277996459205673996728802874303,220665883688486002845391156707193164736,26936278003712760627722096963097537,40242836263157024156124960578114498,28559851261624356414445016544875459,30507200268063640538086415674381252,2341313509524280540927540774751361975096261,28559851265248772581947881634042822,571203542524692599462564808042077904737071588888147230326613459516701270284848743480345711828471608972231,265862475865004575045682733644121641929,249914984625695158228618696735200089035,26611551472501989533895802172478412,35374939035030261663501614721930196,26936753373896771997313703469290456,22392701337419202919728546404504537,281815240302981611722361493741374804954,12163153856342387330883731875086823016473211476660699272155,1484759985137642026444994002446335716239624950720500703,2896563935180329289225474785376220488995808,181245115373247317113187939999496747845973966066660,2341300877963929563555027906908830953804773,265862394982955378107340423002442961894,265862476172014914599450145013847561191,281815158995077412869040008558193939432,1365007463576532866309478492432755451420145734470603755,220660853759855111717377115745044272108,249914984625692740376979467482219418605,353584789282056866021444330250694628337,69726994937099249858080538420313742366526219487108887792591388492084767012868407823256150406041441267,285803330275256584802972368094839116790,10544766670267242479508822560052658957732427532658234889208,150108592584295850568886120927115450437149505782926368868965797978904244164030498999267404469359875065,3288206918668078472369946366970,36347989610424589072672802137445371,26936753373896771997313699174061053,30830976061325863755319075576910847]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 23654971558040945631987116482770161334879142207332426227444054876186121069820886116313792581684437522333107741846150943476884060220506498724668777789243236213379336951372922990760678802902962537993461344175094108790668319580251550108454388204680359859599069622789292094839021194979145536251647911527102774296877329587239830800308067274112338663583682184620613037212043728699176705360753238032770584380076885516727831588976305605364030912705136936339888361223339745665723539173746118894836475575246711668307210494658714326001210456288995324724615034614825461983265696734772511474789969702628876713146071134802906193762964685844739428115704730989192168831425207810474338036687346671488150713127137219474444284759135087814508733235409666896326693934970195191553425028843352348847596342203003914307920188269485264100235158724144592316290427689668955093958169127315492960642661125925697703191270179665436474971773348080195286638185934316810229196653735107754391782247126969518935188961453246302608126332669304363588150102961099528942401365980391756954652382708059778164072988912144312327547370067933236816812512306643024972497631306247785636972297436067469929095374918500247965316590874180921726807830221196165751656227142472451704143574114152462797481066990685034434730981658315910223260209434433696635154669556797647886612358068478479995654124770110956522119180435296567397945936787394885228655480709859914706703726184586624145841148759070956759190008901266161371461795905793171804949398631314143543825380701816123223004287009090351916502788410045475602105630925852395954007362491955251646515853645235940650819568615149027210947514834865126714490771419053332220785955002828497327064358330870498965372376565685600754703394850031936708791053717033403861581220447801136908354763048320688533728147171471328589085474929456549724563803141319465744379931013150988154861286544138901211303283329707987736973732504611202358395139075232024797240000796066744989224833259335625614036332984306182378499428432516635292683134300382472592656959726594782789112315723194257610217368707635308371552539647313124648827169551943950596006046116815487568767067439216752985053027720750660430530353083327568111348194049736854526269625552971814760470618190480785220097057039116630108389856656595786283183319006484540911930848898284775608410639919470175339028937489872852168207162517152291881952297994909903209572499771791091014804398036721629803813399111171923296703165646200613637112904990676418632530137414957941502142105534142994671990219842884898605773014780563786028039893397282847022977003792858085997991125428085793978694832366384363506610033912139142994693633028593712235833497796232441782341500502572013326845748274280214130468943756473540758962181752339781431455959946477276578874361567024394008340258408885624100598512788544045345678204652821379748259184913838028049603266614679666895976722452460824615851283787624101772306378096793916144730129220914827390122934384278153304423534670001405303185379266388163781508895846553470491900326558993003902195982878316692158368559121133183265772914440076308280422477978832019976358480113045200020865210301126061571144260869370907048401168833238331454930879347747381469215499212238115355590785254880866051573493447583759234627614443520808473388643813373127632125474496446321537312519827810893188833734867191503605189913531778463191851884794026455073733054872870855380891971805732908100749758449561391395358581538377578415246668236201389102375946009430168252453763285241537703477260542861619657051109949479573774457717373704711076466508677168590463197304732774832831639479428655063840129833150213871355742700306165312403168611267747974131590398235794038546108313462522158433494229641362022416394773211327025286886083661603433221564944373825709753934756933970543198339125969721296061232833624467497006988911360761778131122070388419919928878804457138494444293887301201736542220111352948851564811729257741127274957797006841207423281559287750877176768452705516484673483552621157708340079977701955094073593123256366357376259272632385143067577107198183349379125773944206191264049194400849525413444134392043608024309874753734827320809437536013)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [252563705030931376126233574522846286849,2204199759058845619030499736964670256850068812847319304636481332126386377306337762565899686915,9927211731502707828337153451869550686038601669509680362525999882914289778682073653316495639391399456769840135,157130338340923956260304210153492876997173915685897,249914984625687902164817707546600707083,2308629782568823610469485178274284269999117,33270094733350402477907622713074398924995000102140038435054728124565003385158783996943,29856974740725743986936147869996049,2814898823222011153470953464510555282019346,30830530399283615249872336041448468,3248595254672217664877708317717,3248592836820578435619358970902,29856974733472188510733840984478745,2308601204166914234778217746422488242590747,249914984625687902164655582358061945884,2874788520043643710325391624171279861748765,5051104882929962842476510155808,25962752094399687247816819930993698,329669314667782341296265610299314705446,329669314667782341296247582706665690151,32453915510860388548481635418674216,18323802805700177071397231558485772758441101780142379012324925845995913960271905389759095917515817,285799435537612702230394078295844394026,1677031144686099795064038543006562897466412,25962752094399687139712835882325037,30830530399283615249887734573470768,571203542524717052846099136537727441891412376592191327001165816440480584317559949403992725094481017705524,571203542524708904703286712901329696927780052628103654193288437581924127448887036333085069906265751688246,26611551471292768566371595600467000,233962301564917945138891016528707687483,233962301564917945138872997732151694396,26936109645077081523396694264648767,26936109651121710621469840138179648,2285681198112225062480464285824181410594497971337923003981776486427174859043414765419012559938,5620408538847735341439116704470729969573631044,2068999877609126981555367684919829447742533,28559851265248772599960081387230282,3288206923538307164594506208331,26286993318060046824709804441834573,204715715834672574343773432228915319886,1916619174419807806578237947275339799303247,265862475865002155865607695309296112720,8141586134879372922817173994998779313848241154857617167446,4516285765982921018718397142104,233962301564917945138945061923259389018,233962301564917944991317059540984763483,34238985495089327422093531833013340,2253088622490873285100169154809631360017674477039268023971598239237504758247201378120078201950,1341090720299871455868478214488672755377476238050759776,233962301564951795799709984695933473889,233962301564951795799655930503409701986,281815159004974888111430989679873496163,233962301564937288689946671139265156196,233962301564917945138891016524679582826,265862476172013705378482625205320029291,751327671079381300143742187551609514912241527158019181,281815159173344405303593612030386639984,36997412994932236667391094057833586,36348613619248819020188510105638005,249914984625692740376979487273428685944,150108592584295850568930585089382579856192157041169706852503101807041559141510763043425514404069250169,5051104882929818692085002245243,29856905399157254167244872430818428,233962301564946960096377471987784619136,45191318289781158529746954191279234,19179936804909312769443233098106911814829118596,36997412993724048717539406822773893,10544766676478624438165159962418319496776630366195948196999,25962752021863252519134941309998217,1677031148742631301095789977472634523882636,29856974723799896564157659196331150,3248480403915305045320213468305,1916619174419807806577795081300183672394898,30830530399283615249898732911465620,30830530399283615051696364278158485,204715715527663444600999124053932512406,3248480404358008888690196354200,273045939292016283741457713537885294766755704020052250302238388288986578618496657482323098,69726994937096265311318642221933354099131373590170695031773790228350300518486237520000320075135980702,52093929536524157818018,2204272368494217313203160412913735896514683802982980045633691370935987858288067629295795180708,289791500535351403848500148974770361515,2814898825899734948486219871193763530478764,244588336937369965121498335071832544430,26449272401930184010181749831210159,2814875558243352006872210167063627717481648,289791500574969112473386983034631886002,289791500535351403996074101564446774452,36348603640774365979214356245157050,269408099157023010857464874322448136472502234062623932,3644641772358171363418626856126,2308629782487614741473922008970908514129089,3307889435804919377075757356227,285803329829580036330057194135986017477,36997502145959058812132676432303302,121319087369427989526499044688662689905019254314190,35537218114064400044272287634527440,10073995642926072405080245989220768153368308162056503411384657765576192802474166584592773399874624701992539347,204715715923878005484186006542571312340,3644650234838908665820970751193,265862394982954168886535065768265520346,522114914923078462297478832722982376971572563404142223236745325064500410549536598877384424740258601561517343541564647,329669314667782341296247521126498342124,271180037132861326126063841157587932398,34400957516636542958292661924271343,163707095801495743951940147488657074507309240292597,571203542524692602446504270964960024798780829411215889813816380385991833477176188962605165818501103359223,33103021951285464729818228757009663,41965017434389698994899431035885241410077246356048445281603365106438444290,30830530399283615249872344632399107,30507200263227494501776518104749321,212690515951494842859704873955001111818,3763488853013491957046961411342,353584464743682867896637870471059150095,30507200271690417996945697166497043,3644650234838872628229469377813,289791500624483086086589599843102627095,353584951580955029456525739244800513305,252563705030939839788697532302248219932,25962682755250377395114879172908321,40242836263157024156133766066607394,354245183993957794326849152608494523685,2047303554053635309039967933707229289092390,22124680539817591831485038769703506774580434215,25962752079892577412450068075025704,279013818128933723447322300515647144847961177829620422911523956011704492582647057988719914,348267877318712142683245419468543038764,212690516010925636152086164764332397869,2308629782568744379888528384419723834823982,212690515951494842859830994535776785711,69726994937099249858080538420313742366526219487108887792591388492084767012868407823256150406041441584,281811994919364948582176132473665361202,265862476172014913714006429475520648500,212686864563100137711684613937781183797,36997502145959058920225662143010103,29856826160113374148393130110915896,233962301564917944991317048532981880122,455767690506018993347859773,26531462013442404763155739223878394438307616732773584352112272946950689733308177716544,3194239696795664131147258314963054095395783374656461384470470768718542731924215108,25962752021862366931282220647486792,2308629783948037364619671061099467362276681,312388539099347892855931011531362997578,36348613544294680064089377620137292,271179956003212031039719917882912281935,271180037271499730046202059476307809616,271180037271510610378578591138880165201,233962301564917944548451073376585028946,30507200268063640538101809642476884,2177924134394696958790757577728824579724630,2308629782568754283408842757536114598483287,36347989616469661018706706166715736,36347989616469513300632327317919066,29857420400348812579478538015905115,233962301564954213651421278145392121180,30507200268063640447961637977888093,233962301564954213651187057966533350750,2177945402286097666895687446139895498151263,36348603698803543262561294213354849,271179956122054274515806374113321948516,2700778631646068291820592459300206359778663,36348613544294975410161736666748265,289791500822568000662839593871653606762,289788985605692233279457030375621662059,38332820851612734414404179848871797887035254485408664451072899243457232599580271367779994389045318008011217180012,69726994937096264582832618169198962980599559190447659951979182069909823032818450131878138650936481133,2047303553810246390169370862121538977174895,204715715923878001794837172006498735472,29856945022911246021895213595137393,271179956122074826697839982942993782131,281812643986184034713948628240204830070,281812644075325390720066467934923658617,154929522061197964722051639129158319831460158379387,291121621264178891503251301274023040381,281815158975264327168581900466495165822,134472424053356799471116692638978624781721787176319,4912455596463658604682418623872,3169272790188170816862733473154,40242687687381390667784777257948547,10544838505994917615988695301111162089145938901406823224708,2177923469780758495919401224712934495098247,1287211729547928504647561370817046115738516938911126921,271180036964461581656105927390750479755,25962603507745050016945417319388556,1287211732447319389738636352083324209726735972291581325,281811021314183953288591506789509633422,34401264523347253393620483181909392,271180036964461581656322212317681587601,3644646608061341673967591003538,2308629783948027463517798767140080752792980,149835186243697974078465529991816837305466550886313710352524402670406966383306450850110478775195538838,10691910169163352806344408622477431478374183553507003209112,265862394982954168886372903193915430297,25962722349988821341376621411341722,265865153450081387399248813215248291229,265862394705648344612942549387177366945,2943916169519694873247561717574021342166095267,281811183622980802515359192178484319652,281815158995077412426246040418568639909,265862475835275876673440246468148991399,33103002145452433817909320525551017,281811183563557262187635827371307963818,271180036974392908297564157524103140779,33103021987555305858152680596968877,271179956003212031039557772898600752559,717521946815716441880821705164445294881978920020289562225969370545,1197396607302843642783419493070795664877457201143748019,212690516010925636151978058582066206132,249914984556357215335738345605862004149,28559851227771334232054041977853366,2341300881452504015382672551962631566988727,2341300879343272075559443289259857728181688,10294117756187307002889851859277418405938959409185246391225236182810916894608162512057022227223602313575273917,37484418605178179447921781963789758,281815159173344404860799685675424421311,285803573386873259675482277098955412928,35537218121317955232211248051066306,28559851265248772599962280142050756,351586728002387962581041538487933834694,249914984625695158228618696741105702343,249914984595977343288292189362085074376,18056804426210063311110518604974910202990216791335314908431770814614571381413145450192033597101513,271180037271470711399096540311254209995,233962301564917945434110974904051733964,26936109651121710621469832621757903,2177924133907869592566920800272141586535888,54455112777958980425169,3683345481734087740616422155639751818658639406841154511164002475534826286111790546,25802961178857756361595497408163981805274085844079917429869616636143701476567526413779,27422946905149826026989546490664404,21905774882800077508576728058009045,36672854840491327065965033857062358,26773830558788354846927137632523735,26936753379942138965160792841164248,3169277632975053047279622985177,26936753379942138965160789619938778,71783180026113715598324720848911570395,3644650234838854561045811729884,25963197755239945819331059543709149,3644646608061449760358647895518,4437010451524300507314308257247,3169277634155644652601455580640,4437086614293658086721343985121,3644646608061449813135206028770,30507200268063640285865039963526627,30507200270481491925094298313004516,32453915507237153225034192329905637,5476886125610784634690838173158,5397655544949697129464526444007,5556111869978225804651614344680,5516497788721093635854842369513,5159874335076400882013458011626,5120204632899912386988392814059,5358043881839388128300522247660,5437269626206829298261298419181,5476883707463961467058070394350,5556143305886674766909057471983,5397684562711358952885683885552,5278658539781617894542712935921,219331625744263154920669218513753314802,28559851265248772473837299709253107,69726994937097757645330170968161834924639668915945881942712877440657334554245058934028464391966954996,24502874092334789106400322591856117,28559851265248772599960081120138742,36348613619248818894087720539559415,3248480405686318590380841637368,281815159094115033715935707226313070073,281815159173355285193176217340144260602,4516296646167723597784045884923,34400779244806634040597222914266620,36348613544294975211994556972963325,281815889340101016653311479441190557182,30507200268063640285884827950683647]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 338604150574479708905929400452030501713449813291414939108388186860807318256951519397755591258559250067931216201423334678798814886666603900996074422517280858963847177336037218899209910934915498331144485155356099409298780356295869124340490787072687048553782634061394301773059227914910513486938912244732187341239266430198781042453740429537481094852645453590788133769356151574494324873663384851817198408294109761466718947428060969218893687563793907024012670555076173871495212797046457621896047494606179718808934805675938985024285692639441525533780918250855306078623588425844040146991688562944148344026729017048430666016551563155770524641884473229474314614410812880728939784049966050842961285469932742130381306299563619960171467384067909735168089772141672255093978844722188455518892790992498783336468833052625591503183424650530046864874030234351960553392822155183185173657263757755517558547515419655752551938977022569692432809761225027975726686838300832766370679997231131641698806618887280658515615839535299461559851194729999623728898702643009434353567260742881621411864529301352375382326687439991799242106973743449309315638470899673197736619763933354656394498374267550856699112342755139271903199225095608786399612900935621363326834848371711283112787021575388688804535946910039147722691987807759853557900153251658389749594525016146904589519176209461518596558123319810324323787929679378132139994766668165574115842528688077238299142463565056807170687853724064933366821979379161656639306371262265254895899268526996221024729531476269166436300955917982746628182384113273956830049522541689411559956106963581784861789659707772864896275160456517283846023407911584944184949863229063710881344331400891409957835799447755764701778983463832294596186433193180922439339186179788376250395447902696269241392313449524258987941410686408390459243667452053438341402398540582497814042906265291497662008243809984812915618187976812676038158915788475421835991867374678777732309052237560486362859948708908857858195589642945399826983060903761125486505033882921464266633693037943187409526089375511150546000177728358923464320599796769430581551847745442491295743032305828118371213270294842662651078838123867426538266506301287081451949252642993569681783272419236913901073913423761809617849228975290415141045896683450856080291156095731635864416887131541488054642165745549841696331376729587824461300976574079035162893418538914396936816759947419454383019568327504318731804686617779750074872059379062486285671408046942519317416867727762301420065016546085543201501891719781140645981873904002673849710302128620479478584310666831571433924474866067067477369928316522050025505442596857284106515021870848661359829310867331935090992543156233092109954516482857857035355730317602621105145816657329105984376959436277137738825440391358054035349921105723878298197128555314385309551091021409338903461480052438246476626021698621707919033744557626240188526899368998330541233987286470969013386884885734049865259502168156683755078694271684509350868319909432339433432161159688228007580353183279310242276201653305697795167865275229336982685057308484069451734499312002823850622801831004993367852436700090763948223401930486824338151403013513859077052484318255258287725936595246013814203839273039029285705577244494315755246902665906760766875076818871114770044968718530496630324421926915092062728832383921643917602459710795016743828326247678187079907402082089672515505970168861834135650938058864648913005893663219073236857179747406836068409826577646242541752119873349424506120877855906995346276775090166067102189660014526831885622262076618722655149253352890672194587308007368211767495669495344736150500528042432942024746200008158780187703382780107694402659294896608859934652469512129386230074136594667541806238761684505181869602362042896855072458296210645175990480023415351662229837793797747190377962732496582469332330659940483322451571624096453255120535967080410302613465139165851153440106857037040251769054065608100237911743488679828710713969287648709179113765074738602650361373013910232073321647175456979603529915837332895521263586448244977822526430519140854812194)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [34400957528725801118401359754040833,265862475855098636879760462186579236354,16714646801676253789700927842096643,22124647872710854139793449264175849685822739972,19473054507772880967357754018108933,15903132540083272745814655543744006,19983776342956023431629691417193557049031792135,571203542524717054339890186789110639679581198083563368132248809554850637672935607392866221813806181914120,249914984595977342549972029067302180362,265862476172011286936547585587996530187,1484759992229295328476936901707767183290829680346142222,1211817838318201639201312677230169761465838227713737758736353267649580650879746912056980566619563315697167,163707363317855402327695093332853109212567240611344,1287211731688832716795413882423629771671471279035389459,1287202963437332084736957993318950218541094544068843029,87588128273402520507124119655136813270384987553759181552391702,3238703859062793550189909573206390252011439048768067361061622480977581373705950743,3149775534528534712104607056719717938780127700544855407879319056459504090142479896,55635704398676391728665,27422946905149825990960749471700506,26773830569670458164952863059580443,8762595218031459423623622881809948,8511596061657441118814716810518802723059253168702815764196512285545054543935158077454801992947230,3169281252668782003083959244319,22124647872710854139794658189995464314997446176,993845969037969559076463646693601009167681156938831393,41965017434389698994899431035885241410077246356043609283158967218520299042,350923899094260177253269396172833101349,43893095500583696027472894103885351,44542112798440445962242664922519080,26936159162678652884555691091957293,33103021952493062383989320865027631,26611551472500956498200064340235824,249914984625687903788257317617523234354,249914984595977341221968587545823057465,43242770778445114142980012639426107,147921341859512838644461733894020320048188496824789954362632242929067515832112659992001987541593495100,249914984625695158228618694538324350526,26611719851691621198959957067961924,666201497081014974878120987358892923978968154966862099345689679835195122147651738043849921070475942860526756303476295,666201497081014974878120987358892923978976296598136598140680399670078545516172671089646723922634967221902312695404104,87588128090819312850985819501747450041106151140857559750448713,289786876145961771415217476801295685194,244591987919657472651088220817162933835,39593719909542588444285720059876940,218001829662727834747757170540064904786,539746387153924151535757361444083591564473143712834717659756074581,3167065182958135558226153972464794630839440982,65887010150625506511631089732596156705984235308453672570164824,271179956122054274810954279288916678234,2177945404801116451703865372547618703939165,13070175645038446692148217973164693865272059348551031133790,2896563935017990779398043879188531699062367,4595523601084369933855957096032,36672854840491326993900825030858337,26936753379942138965162995085645410,69726994937098255150877073028664751252528041656520305046452842307152422686402769220193118887577392739,102286268005,24989711416489013764852949767591527,281815159004974887521045105129060308588,233962301564937288689946673336139388525,25962752089563983915312908680468078,4437010450491282843585693619824,329669233399491015512162449047757952625,30830500683885788332490530710001266,26936278024267008336379222115620467,110285931953222798264412677055629987372146114069757429977454199,4516285765540217175348414256761,18056804426210063311091520250627055979539310588090295287793114076360185624387388231711471960594042,2308597880447788622713950763157472522016379,1595471651057511637145781069908116348316134054427727484,30830530399284353119661683441014397,30830500683885788332508126117271167,271179955834848555524960163888471217793,30830500683885788332508122896045698,36348603698803543262541502466758275,364890367446768142612498218911770252934,233962301564937288689856594747060557447,233962301564946962457776897199837288072,271179956122074826550266030353585804937,271180036964486969098570148354213025418,329668097554835392978500526735466337931,40242687687381390649757184340432527,4516285765835365080527230211732,29856974723798420806612965607773846,30343732754501496582094242084230809,29856974723799896546138862640338586,2814896166957044781165346664106196923913883,36997412993724048735553802916239004,4437085405367838472092169279134,29856974723800044570458016686970527,2923770571688446628979705273270462346237600,29856905399157844156814854253352610,3941850151993125098955074541221,354247131343001714000621606652441073320,40242826342711010006213884897695401,94768633514,233962301564954213651421284744609404587,329669233399483758415451884721966323372,29856905399157844138796057965860525,271180036964486970131641859677476361904,271180036954583449817358817478283368113,271180037251692689122488069902330762932,343611846874858987872655140025574594231,19179936792281565749173969120292328886955841208,3496097431895658550305350358713,26611551483382469574447648922146490,40242836263157024138059985339193019,23773814068625296102186661914524421141567903429,10142324025361441522943000325822152,1921986594551649649267268345641602916652747,36348603698803543136440712900679377,8029210258143395572575752797456063657709016791,19447578403764350494485233679613207966105736923,2373964665282911193225364101751031268513501,3644646608061215570974169536223,2373971310124390039708249346681830655825635,249914984625692740376979460881928394469,44866740315001141342709766756210407,40567315194272303165123300609857259,2308629783948037376709519607059730924836591,120974352219143707451026935364485289713,281815158995071367797147947480680503028,36997412991305311526497230684722933,28477394470477356009708587325921014,3733735970368301969457898133240,2236792334680197396410794867979220307426892307145974284646659579316056478102551149864834045690,289791500822568000662839604866769884925,44542449573744375997458735486310143,571203542524717054339890186789110639679581198083563368136998868282137660402082715384940322814580010522368,3327632183597052388275212089702043128365485095911483013887983146900017706133100289,18824324433768419273541641257096962,2308629783948037367038113050142697527187203,16714488301824730090027308998465288,45191149905757299415808976963671818,36347989616469513300632329734067986,204715715834702797636837746145348458262,3773350051625434138254670108440,3179279078495198955583523264283,350926332983410195683655685715863607069,26044713632156326664020482336888608,29938936276057447385418354583803682,29856945022911246148011396324300579,312389269266093624316066273632409294628,34401353679209778997006357381781293,114098476846,271179956003210821818590253090073220916,33103031854804450847416890883315509,571203542524753719493976788230015078339964768298292286775848875102711950582445497360300376010895951140662,1104521098978861947449668380842029057175752682901149502,93181702348395664878327935800807336741499735119679,2248360270018290800717692245826,348932491296809660466281005539713423172,14185327923603413846063235513209563521092910955536146918639649160581996849822511580479543415674695,140912934415194274757947432848311654218,4437085405367838472087873820491,116206206350159165741223487767307504503353601077065768947724829258910598792459114123168746138403084113,154929522082976036205090729937225467561592650733395,33103031852386599208192030580414293,25962682755250377268998695906449238,281815158995067740428888890052562917207,25962722379003040868005932969006938,10348547683050981102456519965861136751056394077,13045727560881768275969815133385986162723694757184938252126,44866799730080611750315052947904351,115709613920,17201523623840541539299230637102945,44541984052677983956524303715145571,212686621748657982367621637866387248996,3327632183597052388275212089693062565242750396991279314243925905495658657269421928,69726994937096264582832618169198962980599559190447662875383870145289210656735758493351848469909215082,28640545140307069604022170619484014,159521964027565905987051476491411920752,353584464723875827563219733036420634483,281815159173340778526134768148231231348,93181078020086909823375234861109129228505150920571,30830500683886526202271074499336060,28559851261625537006045940329486205,20690395307020363406096616950208385,81324305640115875988044933449018194093739431972523934105225213236409622325993380243090474749020757384173703403395,25111423198109535113332885581654124277511383157483258131879814,460617562613519507898079113,18912295172821465680104449812030700557232773004,3268295909090913988742438033293,2436540451517046901664355391375,138253748573827632040485981406441772944,3763488853013203693685460866962,34400759436557670040780546606634899,250574081778457597195904783995239503764,3169277632975053034082530236309,3169281252668854067275066939287,3288099322646693184499247093657,30507200268063640538033633747441562,29856964834787577992552119096743835,30830530399284352705286530546440092,2069001871613459173593639282677774916884381,28559851261625537006028346532829086,30507200263227051725820569107208095,34888131550802225155689387042215840,281815159173333524528423154010167711649,19983776307063703390506008487597511636887541667,136925088099223546697522448507526453156,1229689590450551611840479634734299928257199619530600437075649937030035599446802983226703081361686198228901,153389468671470368455496749123991109955239590216734187751021703910155010129426909195642909596578224038,163707095463903068420109254433208756959603638671271,1053712003611705592291315170503120633263531596153526184,9927211731502707828337153634217095524161025278571831573891217456787279663829208473353993766533634866461284265,1211817838318201639201312677236503245868075419494739939335269547360232854436282821855293191236457496844203,13462141313365143617471599815054015888952075427289453172652,82376122453397850703898785805811667792110022733512139484104719666357187243791992384365058389169571256765713487789,3031204435149522927990870368070821521138379236247239470302914490435401045391185839,2060145019191591904061881325488,5278679097571677947133996210097,148883677931155638797698606565929523122,150108592584295851054746049161128716307345419875131964405967360278160102359884057047322067886880069555,13144250228509732085025277803941118475626628276869793126324,14604483842678171126063670352779191,18198567897909798284192021653301050113233000376,132938378182530959275584872833445009338,8921299992337240414333398960455116248431990719,28559851264043388645262002928752577,9220451074183046821757665455994304450777031447255215773635,8028758316631221398439829035508165547103721414,204715715834671364975213941032007899079,220665883638975654828929671084488693704,26611719850481367213785215750379466,285804709508811731431063030512051754955,1053718575729995875105113833959558941624897860394653645,3327632183597052388275212089693062565153541967691439820194732986044174498133153744,271179956122050645967460099145922779092,271179956122053063819099328404272191445,82523071487761766843983537503064436063852976789924305535404851693750936433379042787294862326980546288220090406873,122050016572272969576960012746510266573359180879836,20690098154257662375062526068660190,11574627622626413566241890029462239166208865540612387674080,11374643307681167020338084883143624603819317222,249914984625687902164655582360477865959,696981374021346674534600306441713573304297,154207648707907483289269317788803274731,1229735796255624072885772237733938324557777106795764700282847323591053962269307211441906399677872979056622,2024940593141410850678753624612828526359657842828447320631388403533480989968718220291843037170,1023782637246374174374468139226923248000974142375565301,271180037271498519054347108591663323126,341258444614200913996833975057638725687079334980982775,676071989424578165549626542642768698267015111594334768631416213647006234753747816243774250640071422921928621131569144,2874788522477691342063081152862347763980281,26936109643867417779956117622102011,680645160573946205408298928809460843681788,8762912169371864912962428359251966,211377857977202740114446480340769599582144223029857206153607037671980132623453302355924991]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 701262790065997336211661236047022191158632679295458166075979130502936429333881575578669190471869013555658485533054353765518779177568875945054698347847310954208181323506822967697628208817356245165415192133558312256664509335673563951078607359636734998904927649512518933998624884805011813546044845482842727166621139685858026392547147021612078467801321714837419002874791027560711969214530264181444722453037542391000091594258960129833807715324905341451958098946447649054010469152069686206135716725727056586486596858486391588400235533605650981609203817965711721489861433362528048257625201530207228551723041843155723164454344537075288730582168240264785657517556506630715046176031306726674217537843056423123559775711188758482491603717800486617200754973086660117774755485912759128762015192098386789728405286587090575925302553459136118660178302124989351074340138667061414962043742433480789263897763370069052205872756184635142820715345558652347504442427927252706036859009421840066793073139613063977619628312520440920296036838352007594899725540356273534052137244116486326728123520748455453076299832168617698725321246908619171435705050618980789837831865801706078323813491117768313923468207932807860882394970217329766733672337488735736196346870675462964986002533403623659963855524332849256528897554393385728786853384447155162872991158032223542774022985905644234560134505900820298275274298344536212037961016313366321354129553413010376332953115200409428547228336612127072086996052342575428720174267814953305572057848002253300032143053147141218984489024077196114741412825793208873464466680970376356404577902136712639851466228448214501544054913139376508555055119651555976677384127317194799240045959886923345902357167070970485527262757799626457199500778930311349266865725405693876627014753878602176239759973467942313496467914037903824033658213303519363080405242219035644396656036813213337633134704944397737678738339986366911208805215006582017069903480107061653781450545158536391031969954968742985550728027661280423163508329393296213643029425426833021180093509935010050096060770187617528863402134039761416331252547758079380902624072623210485075433466090721262587179416108995982063350984233799569253845455993220178069910469080912868549623654123479908710304831804149867188233954231907953747598748562418866438148568196122669284897434111775600039617976960921407389655294882260109643636074324970574486629500448955329310130077401772859511818722731364405452556335138847499080920690798758688000569186338552682049380081822886630990215335377179177417511062539726446063873670135118579901057173444694447225946799058934106302199952177254363845082836977675385267245046461548440917969777966850513514831850266547238767336023400335759207955071055742232867401354862124076667590340692193449588700211216381664670156457678105776137253017643782099603577609226322957943536036122854096949876600421563291412582401432561207398426674294829952025963700862252415612380737323521008403167340185983167691712082296312391835844509179231038646347872977961047364484941769305234550182432184956773163363111576996896573718057125049071312259926017138282911642333115476187257311955855694998983442137220644511126301282843031002436446545741745341311617622169384495507701823467809156294386646189293996247504594889908481840690517814833529302335387580326208155178431174365101617299037273636826293007476298504192503866692679979002274043236885582306982700312406193736777400831701485411499506302579535245011254123185479529536625528943184188962396792225283539004126641996337585241799646475346690914310889948329633929745848649655867122575001198824332925128923378440463827633836476243229957594971854169988944284592508646970085876104799329776406605675748982780746170697386694485935159839979058774304206512451328606851208273483039043134814069553225386110843059430881699360771962973072231074462250614832211726232172046270938949935029215867128200964437363221987597903577165880135037620521535574651481550052559111679540395431166587058018708397050226083342009329148473948639779252882303357964302548857264889002904403997257482299015187019942258685202932971468772566)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1159801950698672566216278506050596796897287,3763488853012987520906568308745,10074257693060907208172881392263255596352545670401778019806006441232855491547799579901084516599395688433326090,44217762628805878349397486129551371,116206206350159165741223487767307612349724095836815198940003019439962950984787950601492656552323586062,362231911405671037298512738395688704017,9119521700719049055365615159301802537670377720248786702877599393684502087263877386889260752681763263784425495,106870600178743445582902140097963123118081358136567760084342810,282480259840127418054408643319870986271,249914984556356007737922172495750404128,18824324424095979590810715439765537,571203542524725202483795687792240609392136026791812455085465314138965559777227117315052229291381826787377,996767506261729140419416827554299739851031915157592118,993845963730354090201972629828691740098415605212878903,44542469366282470133262180394637368,43243335325048703648575686997055545,37484279964356260222626800415053883,343615579006593158382684746884321712188,24503517952928574582014416838400061,81323424936647335800551878338433510091055566930013799973897572368826051064660666124430371997892198467351597291584,83086567264701361609020360454845110341,252570520663333108910138647590993303623,9991414494102374362094068463009369012697045078,5159885217327112643771672991832,42269690548109729736927379731912795,26936278010966315509361283783071836,154206026194372191734505688885481445474,370205900027974678770231356408006350947,1306817891319626282659812391102177872713829,14185327923603413846063235402849023484616324277272762814915751626881791200550199737537411374651494,134831242798593198850035110392935510854925107665006,364888988044835015278616128166884972655,579284300198148244279009890291325492694439033891186931847733024881,8238818232178861562310504453171343172779434703524916697123769447470090490659720898612836075043697099262138485,271180037271510610378452472757127747703,1053711998972627876073664464152440909164230584576645240,159526183283815438914518523382678689914,32291636445128713828308099138689147,271180037271496099726842235054797363325,348942470242333447867071971596747675774,106066542606493086379902592935316510124457564058732461224695935,33103002166009043196203233568364674,63734730825571101020855466036071979196114690126927026835679598098965175797428763152438382476739617775503731595399,571203542524717054339890186789110639679581198083563368134075865007475854565675345719507756775268145436808,1731607412549244859683519886320878990940055541854392811477770877612538809119375172415290611851,233962301564917945138945061925138471052,233962301564917944991317063940373485709,15578673360393458889242213577300111,151202217946687356531020487234144612388475407774291544913803851411473832220334296035900925876778834065,2024940593141410850678753624601309391758521183890137698305518676043283121583236434106163665042,271179956122053063819099328406688110739,247185130998707378349377836634250439436039615682957479443963003553622322015447394443335828,282478231539718122755743202235409766552,271180037271498519054347108594079242393,249914984625692740376979460881928427674,289791501119667565757524818067067639964,36347989618888102827630134586546334,25962752021862662169265993107380384,1125538959511611326649943728169652744143338671090833570,25111423254985698341095803805211146194404319159180538088331428,30830500677841159234443774994192550,28559851265248772635991076624144552,1677031139817756985902503183017230333515945,1287202963437326636231403270948787185835954454936426666,30831689114788491990253233103575211,4040897443360881755720910543021,285804709201811064316636008327815829678,3831672420585703273945420019742591548696688969573855614466540440085778290398533811,249914984625687902164925800543048964276,3288099321908715335158465960118,233962301535236399153582388585734084791,233962301495612646489965377941788432610,233962301535236401514927777199328073955,25962722369331634527283676212893963,15482503043417529841084797543172946189341659533654714763578676562686177919413273499916,750430433181945815379398576720712732711729806218020373497479960846,10073941889052260137775212992671907221766357279722639924155038392850398561063134107038406393499405367214872852,128626952999618272787523561836642186912851334895896,3169243775968500065764688533786,220665883638958728981813157163832842523,204715715527662235232439632857025091868,16950243382032016258489582540312572082906765600,3211666673355196745085684786210872366706301218,2177945404801116462586411520497713007827236,10544766676478624438165159962418319498990401784627679729959,271179793743935201531046476143653558568,16950374045804965079883689620322243449762257193,291121621422635216531779983057375402374,204715715923878002532706965746575612324,8511596061658230350306883712200438046363797226462658046784331839578868111120676387429368314993069,30830530399282434243902862874024367,32373003811553373743090384714701232,27423036036831769076487460338375090,27098388747080072859314760584731059,26611719850481367339888204340009397,233962301564951795799818077683256170938,233962301564917945434092967101806713275,25962752060549764190503218990455229,249914984625687902164637537175642806718,3248480404210452950499029424576,28559851264043978941098753941576130,281815158975264327168581900465689860547,1125543344016223866223104161066974436410662247804082630,1017796326450663813898155357799849828476367701811501513,26936753373896624423361110571653579,225985959965216787201858560815813761484,27586176753566502289896292148353486,233962301535207383605547890398465104335,44945903644966468406768773568964820125790593194448,481302396759656035900069615432259636991065145855193731532768333443181675878869,34400759434139227817492953160751574,1287211732447025380456542379216689491182803934688582104,1053712734362524211881893230594688601866209169718581723,2384868321396153479194634822201594236049884,4745496987225780777079217940143894435826584286922283046468832699980253,41378641286560870986229167811402208,248575858724876258672314448851007904225,25963197756447100751516811624716771,281811183622982011441178835392545429988,271180037271534788895349201488803273190,1484751216127785373920747068845963134423286490103028201,244591987919674398055266631612733233643,289786876145964189709578563828674337260,13070103765463135331502226614322835946057890073998031690222,329669233399483758267769845741233019375,26611719851690145459447255248673264,19263488864939662887853272717225765622058573580983800124722100440760097544637979558848518502556403450427236589184496753396851148329589240,551688214118941139464822258013258673939863582876167620600429462657627593530479126118396685649854945831135150218942975]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 7304841807872493225436321809029525006070517030664753300636637405778533664162810516084417873384757699304257176480871314449067192694639422224761132467187414792917233899386515828557956952031018791564359709216746158242587534059245877559806714354887510059282121690902296597939426098912997802740832552875105169011530383659492282109630156925673396477822880179133539217822374797650484901457958314863956264414344117542926395196719855051282621080338204327814699895361796168667973616402809295352668116955942672766860849316910690232398017228769880079006036592024041873217101970475595143356944924776018039946248129656557638508497491900570948849418107920319609659928491031309977323995245022292764135271684585279329270442452961530511603348713238929898629958602258604353413232469965357019193770144558400065323047605047870630648082404595563720127912659909762744943756592866967045954467209368196192059747156896618986830836706399651163225243459011041522667852956953311514075550316670394634192638716025137553589913926614698501278896166330704205387198430943864091940670736654213743995106077812392428778099234106162136030351591341310226298587761191016562519063990539015095326317660890560473138184827441685424978854601540211196475744141766250909116664506352352083503557286434270671600347460888735154201886573257096870063518610926772863953772069492491129640585459245943393905877860006786431513599813340234766143325631020114313236792423501052249537372631118362685177558927267608966305849752853234948810682360301029557318621021576544485730829835795359516635596958201687023789218872581874395634056290649477391611987117470128205905348120877258084517120971179364682473910436161832291850536211768750760008755934232476699280986997489012254762344598191002965549857548385714630712824465723298995904607841257250819065502811197067081720991596627833592111076833188189360558372003396065591228116950985667387085691576799890770829342949012500261123829435274966362934824619550106204868452295589303455737779899307936393462858657966229000304087740805953716704523182109861074762958470066131223184579336368391541475883939689502706259184308752374552003784446664355440752516802360162592156413490813628539480048965108609767849077598793184514168964658930095572470077103203077378914724080574584952947353997287968001953973652702661759008669629736188265658892814588888584480159235499377094490046240720003432166221084243003594783961802622500536638351262672910852751394840875770591202119304853040421740821035903490182101409015897864043722420648874909427818761449009086950399851848689320480674185123454885497556489857810292737791866310873617641878125051983878361076559605810474171427417869489376785189070460711389241369354970409276411258361112599212462604143565683146698587275364738951127272063274384659568108790098903217709713469782205428782521226343480189890194456426609408474910930361724632728215251769209988418330021965936006750062309151621275027684019973461187220988364919762906175203883121265265722653031195715267368105486333353021276110775889888000645810217266976422221423314111115725833095549294725701536752203605959784676977330196226854687216512074127243704322749192672101467213719949043874519403892865913871132092496366684469804593699111294934862004783298757314085636543774088368731609225580665625505802462094080487785723013129342255263107256993214909885569025368010962230218195684)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [35040082299189787030798875600555857039010065840513268643220741409999458505630162660013988027462451988685829290898152860686857,32453915510861569230414072198470155,2177964678688214697675607663364643310017036,9809073007024895121681772487235958086085347192658861758989,28559851265248772509883690526349839,289791501060241607873256039778228804113,33103021987555305858152680600640018,1003521582135027773658534229440378000150975149510334002518279010815525872462533432429611680873355879651862,353584464723875827563219691251489118743,220665883688493256400344882080453663256,308697191981919741541966211644806161599473086441815597154786101362503380855137608102304318647597578829843819057799167485577533981,10073995642926072405080245989220768152374416241615236979254510198618104642602663206585365535950778602179009057,265862394982954168886102676221156923938,121319354978374359577964099074269142554329829448228,875470296023690603337077613609163003635685504832145675377007270442,5486522377953713192277177360387315661870832171,329669233399453534236691605304192178732,3773387536591478903402006682158,112906711155229565046484294556570112137234322364979,249914984595977342550242176875223489077,3307912409379988781548408609334,15578673360394639480845338802559544,344688012814893297141891077503313721322220530138919095803704606131889457863236,19472351305841443190890428695484997,3343285174035372734047396688170017973599207377732193032117180973587159,38332820851612187501582278090302591187342762691313199800440286270941293295480778128193835538484976118384514571092,9244551933682148928286625305112833610471177941378172263260,1263243137944692225975401046096652540418913,9516101805683409586280432359892155017334163632425771375215205459428118316183372751420622520205620154963717735011732317249971956634615617383982799738,11585384216543341766510712952986933936136686645098206189419716068241540747353765679719163611412701704690394403421129211936034672854801305,83086567542020482147824921144412085147,114631144850736567553832677921659749983367965001973743052098082702999344812883014516759858223162650265167885157663673713214150724479940139979,7692765909952380611796969861279415233082363410537703541647030807410013434707172476999840633974583047575493289343064707837298021347147035641926228991]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3597025888746376725685016847771832053741827619345529734753788945441128289756419646245372635237137252855746234171014230482108665803812136132801717775710694912836691642293957904538762440832531367384999574342595386090085510852750013985021994098135358348239122227604112738587489030452565942827063609576298571741086493357261089969635534837148936332779741447935849526058749739079992553808841816575452355752730200999320541831270877582342996811501990173157602241188856736653074657033600529407471494092122697143902092134074560442603261223235363221138152864286736881790041864881032859853376712524311624354446342767104666590755111643812797625590606693383664843881110908429542437244333663168468623544522029900586440600815056594070502411033633936600842236365714639776766404999741811400977621330388313394459130628078509290392992403258601193182262909991898614915197259758571109127349167015770543946215557132426650602955295303685540604870945016297667763947847875017159755869876097105985415317264706885867072297836392486162946912937057820510705928135250990761692400218055504716760519959869931589426956470187468026401019334376629543331923881433141392055043562936161429222561608969725403955764589007276228527333660459443076732031078463458608730995770185869582555773357659504714142824983783395887296156768877817093199159905627445667994294102110848487946762091232398623922287467231439258843393570895737257635593797086130663131835897884204262391022518328261476136319404349375526996114943549081044456108421665628883996486527810101480172597781392285931126457166470127163681179481534005460790499782558154311584524407494858753772666034517435840148783671657876718772553042924204529532335021182456782163905802509104409754163666486497394754287410399664454128504723186558422700381262174904540037285329770902202616347462378985341204565401184469557698205808540763168652759189992851283408755732044489120887718269612197808232975086283825788698528673999033669843443598402285032113821314775138039408417276639706617120055191172481042860647366727627188224986448334752658199873853035645357212861889847695800564641614497090893342523753622153092890636985042412567985223369033863411079769949524949251945458375394680182645117134682897160016046035705493375105733876038545779433883252291694183072801339588585465695702479811864005468284706480147075059355770609391016430142067358124536993175625846026305277103219671205977794982163720341530734065738616624685744970209174083997031604974375912228683518948701992067522141338572823916023025515201049920028769426317369429601841359279200674639241641182650167703865828116097382818250629405851994379385771071719040727147872915918567270606033524894185038982010706407694167117085072107870038032828060793273774103640070744444613628851139262806768806534171480798120416886843945801013656224638141126759621922893101378563696121424136368137457345694948708588924501383672142204408178609897238057476296882564238469)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [343615579333458902830439810956124036204,69726994937104223029713972373979397502521829103558411225895336006310758023099899305428621132518497590,24345959509688459558371344578530290175966591839334553618106256428847813796358311648568,1922029796976808777469407530100312333360446,81323424936647335800551877842263814856372651572591158858466587696617080870380376401267693220829104570187544796479,24345959509688459558371344578530290178524398137847811323622914248917458862189698358593,252563705030939839641123597313348869443,29856974723799896870402433857527108,1829457251525435463543124722669812267619249110611271360280831159886102630723083627488824794437,13560215024860265596188939523917749492646130808865761533261,43893491632933786918156010427718993,361890919476787608499747694314763989225570102569439621653754522415911674584411,109371047835212253963285948627353862238792005555372412326616241721575648410759379836738869990108175708,29856905399157844463046439606852958,1731607412549244847016993508084188402937834013698395028549081753798701711479151643826326084961,28559851256788653135966705682488674,233962301564954213651421278145123622243,3268310416200443119517873315173,1023782637470007749238303405431001148991433017665887590,233962301535236399153420252389999156586,265862475865002155865751830288581270891,5516518345920857878089835912559,265862476033365629904483775228179651952,43242859934308968200162970861477234,233962301535236399153438266788508638579,3248500954916242623680628399477,204715715884220399208252957143729347959,150114232941360360459755694630535323092430524538001800868237965846682300848623535531868376999532174713,10348721929557946407712505632402277769360350590,249914984625687902017081598982059957632,30831689114788491792050864470269313,81324305640115875988044933449018194093739432012998410505295600838186409281986461622004907526700370017612250750338,233962301555014422905876326294680804739,289791501119667565757524826864502840709,225985959965216787201858560815813270918,84329412658686418967673666431989961624813489389229103173731523875818803650413784690078982437994508464508342115722,204715716399240931513455381263373737356,5278725039999900685954051054989,3248480405686282557185776164238,26936278010965872715395334322429327,26611551483382321892399853842046355,265859879706664532434231938141869579669,2373971976685786453786828064611498833911191,8141586158628462313562397142892870903499510295450670439833,25962682697221200165817739172126109,281811264772426257750606972362654227871,1039013191120270827103704639890254681492725315120351263844696280947957450102691268818784230869,1243961629911724640835523023266030649274278759215239967936712514927662785437289623247506943756869139634507792195974351536210022460075622453812735]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 34781526728945937895556185594610463746652382872649134547097304283309265331195431277749684451662724010619489470310953367404397509577273491885439675522631598866289871787663479499411643922926078091127973011049173912147240341968013320982135204981312595958908998005829617251100395302216493785393247670631632319475469982979397778924333724528567466375858813103978497276213342138219244717450948815903541295296378418963223219574844553895543292467810608445967274764987206192190848625299826446009296561542236782232424080503101787275338922886316413366129829834680712050564240290944297793453385293162929491013969676130320481143347541619242340085196497962279062312860110513197034163942472835780169204179499804066291168586960731895296062565035757051197869601290974686440965224514293302690918450633941706939763778540633853487493092615312374038267269440631423608138820474550120981295021618186072916787079413594824634618049141015709795532963775591476332822754293762159102770672792176290363062218215255879938632488035762591951634673228591792529890433426537195059825426793815852235007547865499326841703146010551020517316842083670456473608007395007886776462599834905876926301815417632901816469673306782843502815073228657008894943906684265532693399928180037943508052758626647495588205880907660201799836235608573210436092393679264589574340480541822048247859742152814714719482646874912185473341470637854793641086561399685287562084837827560702421792196615448749410618230138778345647134468346358773758960271288431278580841607899230024010663639157303967059023168214135635616540660349669819332755677139123290160858278531184467818075259226024074849785666046888572323488029408499093204652715290460375572267214942025199756559740821656747906353846683874252410833427523760490621085342236097410670950572903027032205451031207990032298558418016714412860208470919262224651075121566403453715354748581965648140878931522135446144936533236740092412642869201099064404909230309096816932657508972229903736262431082495894236639829366970719762815191716007700575716775790407450458776334163612869048321827862573608573837061707637312308504451456485190746682940933011581304571417258892596502945592763559477553820330720096457014118276797427433495896548232891530927497258813920195893418485660780407720094020311875459631160917823457083357608020793691792807576227395308597818250093522291841047188570036087487195324746005295196276996934630074698283333910550401019316563014325950706529788873268384287923145550879738891257640762177611823067643350706225736881251693979314798485766554794107999005149687092266054036740752306152506619018478707075038984060195457902292389167336366131750205761567805523093969919908675098396138085746879668828295382768134150106432139332186720653106938258496906402604073319732053463289175550512100629108383860969770691767942230457238091227630761390556934868540580913293054237000018913403085451708728563787009300396131943492398678424463017611263958106151997401854173783441257470356901254)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [26936109651122743585088175274860108,233962301535236399153384214796618800720,30507200398628219406300124198641233,29856945022911245697644836249050710,3644641772357612848886253526616,993848156205877428237341806108847068824440280237317723,717516321772470684812448038155374327581637020432655798599607492188,233962301535226727746971428355734249055,233962301564951798161055375507745414760,21419521989665897448954030291263082,233962301564954217783582022648610594413,2373967322440372962308658342200544461233776,194748527886597060954438363504550474099199276326514,233962301564951798161055375509894241908,348932166708926524136348511668171513463,2923872924840597328651607569360796778831481,8141586158628819130934744450660123121291832237798641999482,21905774882800077508576728863317627,40242826342709977006577748664557184,212690516020800142246590349681066221186,249914984556359633187377541878862585476,32373003811553373743090387130621573,3169277632975053031883506982535,25962603507745049926866827702443657,29856905399157844463059628914548422,4421602405372923588672865255180349637180554896725846792688532956749691,3169263123504034410500541161448,1039013191120293105321190808907846719967642923367556268949640334271053004879817165229449650157,291121621264171637800615552318292303854,84329559442597842332250413005000632487003509625470708370125105267957141225757871970103462205077491307693371564016,66695873811487286320617426540375675696233709014824008359714801,249914984625687903493091373850136682482,271180036964486971459933571157525798899,16415156161040230005624036133578964738950733813,40641958125747388210002295137492170695315602812178899780232367216374423551]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 391781680848969521687930311189854647831762851286733858842768386346075855278904950412108689422969938942778428253463868966426284022822506562299507204510464306849425060138976128278091507858678269853822895400861482637384875393036130873493409498308254679002974102116241503279266152587623456906045140894944761892185784365691442131659890742527794294879361412203650038186647637758373343849529094981782029818138065198150266760134882608704685776516341103628779514881432256253650832580797932750656003802359262280387046475779131053464630612343553416997095667549649290248840732182155173499375386030445070940815188563045639999066267311563624505626430122752126774408218453297613636528020188584490146775196712369452842421350572166466965682850055974498341656181776813957507627218742007545047544769985918556462727966971379674222861597892425260338846131544283426669752371947786328796200099404626608497416564257559750373128208321933374692603713558945629789682760460938017397306862661371438464395860877672989288039501207228910451269379143863511358181219860975136260920471245801388285224345670584218487101468042071429995370526782884492455385148545560400396562558837458859888256360775779537825072249229976236519620504570906275766601588874382027983389867333728504072631164632707467928273675366681228839234217147188497627005387502953927458312623349805697227487809806872851017354634070005944394865188858950817580106889510020228373663590185359790782699657949541336803039287602454496366477814978959960432648650704756279516075756542971295813389464432474178765866242233851711666129974142316752076809410886471933923745221906248413944001638606185283210298430558353679966849993338121024162947514421599800697392764198331308968984842101663361603121982840482394013443771061062400732090609162551544181360372776384522272671822799685708063359262911568013644606730619223230765084048053301249217437799181135316191884248460743451023838497834814207933579357822323348227592063282086366336645621924122910606410212240127781547946709696108146413682311623419880528755074917596994515822750575145435917696536288755721301297190509496541214472277352451771537184048149769199099553838702862926788038992516638919874531239435152121112763446222198581250567559672596937033321247524427350814844417514633703295195682171240086731016655033318437012876773424124383235109226227795847038927833343036890422604998363322055452475277489052259012077805503387106772343543804001153491659889153501998848983503764671986541532982925097236060814508925396662557921757725821374918651974197096414787352834310959351257771453865217056651013430328609167763851229880261917267643836222084093448389286839682989798981488122085120502999977777222331333269169280135156276390018523940562567235605127156783943897320778921243808955813257290190143098407562361323937538686934857745500486899111907433927607053299083537301844735107115189840260921771960179310599483990258882472933474651529487080690058078151872436196936414146198324040176097990823439267668)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [303082807254490927408365871686605709313,2950424513287344641830265782071061820022928841434825466276046886442548572694765653602348943721922746191079154641031560811425220894743,676071992231829431321462833596428582952283429238878646618440628491941015527172497646639936781761468903094572200501273,1829457251525435463543124722725760226257886569932240037996636152436425005839776736186041114898,122767958524508201696525478692083072210773997818262295191214386680594680462744990547767762009337209207,44866799736122731802963798170706296,122767958524508201696525478692083072210773997818262295191214386680595654058020047085080280274170913204,223313615651037619525784688989867408517879446067203261048525766941395832299010021388722615,281812644075321763057163908501019566520,8238818232178861594908552451553571316827769617796132894600043657514349410457980390750523729558657998598021570,281811183622982011441178769421579329987,4446973215697935447767163118025,164062836902304051009565833880644219291018455425497,1673838933284745763758549662752544388572766694908380726329320312438154080289189407077329849696655921202742471775369922593050015480901831474913791]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14776066466908169933551230272977072698115995447456763421885291986451082689418041174542482400308548794564908592630361946563887726482504353236682016144464777761943245566903499208735406176095553707195309559624614105125361346857760060801961343306625272921669737900338232608004420542239891673535950499026536873830712195507356476851892261228389588624993602090036317519673784677344719912835510521137008902797668709265659846375474998096030477099660802002269304466790934863647883326137299806710458186054506352517493623648672326825011761368200692620700114381635779610405676827015506192247108867152703604703845628013734773017809560489748688919927627757620849250176236691932643096127342687603791317735609531496195392318896063188228973642370788348772654826248519852408864460156878970976831578135270543040126685117638099651240135430730208606226552292884751667528739779670973862503880164595027541365082776324021708702122292977230152259104969251682544481570854394534745698045499267445736271312022023044222489756648147655180364436504269644819170022286806795832426505786460502965449485323975425668675381797654281572858452352244095665200418405619138057716247202782898653849427529053171222188955811026527278525051661297776256603043466651456901366159665747813418412307537443737865684805309336272902605355085757396994773896155068233670063851284018229465455444067017764495437251622962867275515466282986345289959120435416314697149244093227001204091372818562612087516879330021325443734774743113899584419821026722865582558186299956117419665055084919137932610744333079396668154139541821882256179100279510422302499078552059340495996702515549959024189633190587807059535679940351409223475101640093282637581436203403321766147294923243176062936815875742284083541541938494561727318488452692203761263888265976185700727099924679791253812581113452431400279824349511518091100223985202771483156488104040572570778419911977577615596681904760573206825433585177311726986614843928418173150766071505979746574243728738042491118115369770597126419493482096798239964671276276354488430612836212018298843909693465909233511354823105072661574654021406126081242480498434362073550336578080574233532429855120265820358216653205693137298370800157377625985551155537320747071094671793278116380501126069968048166799863863367778736017594333009606346143498970102298586001877166740878072208525035086913312078811727017539841264004362772625185428908439363663754978520481325443755695429739959763647104962979615052369492449179099254865913902958959682629356677741087872450863868013071362200180157889515652771769146476792882826256931718403773843119927460083281952421804263917507348874448205779146500837734978072944671931219396173820053212398587675586694663085353877383866693702435203419608863491217436246401263550709809173396929940230343296723526982113788973410)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1005715116232771188297936721445545190145306033806281304323568129747685657269052512050594178404286021608092,1005715116232771188297936862252345088933998189167750459818335947903659611450728089466728442329999595381457,90197244805680322004902846399727651389604643343458032415941335,1005715116232771188297936721445544527550683628396259798131803174602402945696027888171478901460754961113851,23773182456033116066365503449166288686353064701,3327632183597052388275212089722994850373545160787455030869559862227797537525867322,1005715116232771188297936721445544527550683628396259798131803174607847463566762903586892895179663252497383,1005715116232771188297936721445544527550683628396259798131803174569734507620791557983445608411684197737468,1344065611075481735632132238558064647210036421885076479]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 25820111714689522339014304146043979353981394941925859981535192787445358960320416506723601127926484706514915048458222874427546414879787692353568995019609418836084891709902970306666352661839980035250045088644003321135794431505836680699157326975458292633060579668083144581986518044128298810405096802738471313000081776543512526898122208107700573611096899956093575546261074124967734534268324961374006884789506854662660912376145714990436797382510387311703376750536159093178990985840849360357867447222013871122462331776475463813147528651400521466195032922821842038976427865511793663754497804738289470763776123276486284366198636289909042652257228626906135419500195550330536964367593702195232454553924362306665158242008638318949843013711333071369387819457164473613852255897716001712628632736834523745013114246402377900450112238820749522783052895321332354607771835666719850003496354367228821763921013746713928054832473509646414089599518413720674520425240544728819026259037832352046887140093026545315567231766827250007085262137223744955859539191032353152383487214500910478384067017224734002725994918707073633005859183585393703861969358767139744102122324743382636545258253100846128881136112547470008358642941665452773216082624297625345923782410220355479435277987947220019398320237201559171714779770477815599153303558168841412485260140668742521446943786790475969002610237320548207159571161132088554236023339647392023414581066511669803492578086500594290052549723574963621312616094602853455830231080932638417045463374098478743158856581190257322336203679393555477203445808876795996541670256143286073942360922936879563842798100862442413450254153502079866250632507586140022438521903253810799709116871255212525185552161845123883824706018773632568074751681100066497258127251642979224457996296946663356179636168547539736810536640808460095943053976497098736910517144386046548426400009475106412137197730004815497167095720127273731168495352521569790761838443384294842940975687369617449458460738837397144424317109532996827437196940054098545109826594969882747970422084823246193970389828995999917925412436295499839151801173049801601316479192410008601591190533102617555295921153251024704332019938543839947929516695786856703351398157858417320740348429968285351619877852624412200201790368232181903620521550984415277288998217763567900274303019155626219342539966653600699527942962596604353369021856815999656185513083192519711140435070113569777414997763412088492764110144635544248780492087100999462368891956630889338117367752787239177409726972968403568770665083297196676248636631320188792910093235619816947811861575471976536090324212732303056496200005638089205893617544454720301853567405230468208554146146632497750012386927049436458656131381396283320370478727802709753054171971266149222981612)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [18323802805700177130706304829239360061299817452238806132868334887346382877877946465950157307913271,1595389806252153703421801825166832420255186735115379790,225985959965216787201858580607022572795,34400779243598298606864944455755004,9244683632517825753502181999543761414849175697079398901047,249914984625687902164817711947063207225,1350323518509736711823613249486276686947665,82525878739027538413231290912444981760231951802736725583792657263326120993983369141193463910345311841800862311823,3763488853013401896058120709520,30507200268063640285884836541605265,1829385139413300181873522381366537097256988254461620676377265973578471021527570473885167101342,2221504870350317173363283424782690040948127,26611551472500956390102677898503585,11061866599845210613049181464015914949150156195,4745496987225780777079217940116668523240541618810548701288535402063268,200602340649638467309850074452056441200032125429160,8511596061657258860209059835107295285717646061967189845229699042847325249134352003815408121947562,2971918885460017035934002023746373312317505004098431501514712207423349523015542188,2971918885460017035934002023746373312808148621055458885705575079390208017604027821,1069691426925276478632840242606,7339766774710753541985257955947239001171761830495357499844368063426638609888438276492836114177498493126550959,895967623866058781980622309075590698385224832823919625479366914933579305644325774792021888446563440764336,3763492480380742175149576857009,5278669425574825219746456315314,3169272790188116745079097402803,60127369418430493015943233175301936757162263209947282883357572754643598544692044668146415285335064331827485451700,60127369418430493015943233175301936757161711043261492420973404913043896634628087050236687137348109470289136559541,60127369418430493015943233175301936757162263209947283285190163534006584317117501963174685703637412081345444816310,60127369418430493015943217260776216784426523943186028744049819693421566520290870674484822882665315391165551453623,895967623866058781980622309075590698385224832824091264979943894485715440511366609420587187228248004208056,7339766774710753541985257955962064008090845846738409264442192690919173626100422528950097755838402980166608313,60127369418430493015943232679496425244433890975237107804766235618030743732594279850637929676414395468250865575354,7339766774710753541985257895446340972220933956938123511309035402233705195356882765248591421031340359265920443,895967623866058781980622301664896987196988325715548224423917791876436421910370510895301810721807707252156,60127369418430493483202627457912782068527740716252706746557850196660547613246921052566942989265589572554283132349,60127369418430493015943216763452995204170260668455381098828819942308311810951459814422562057044629090844656379326,1388506263144673708536330715349041385055679,4575717769086439512511479326144,7339766774710753541985257956199206206848869414965882641739985526202670554695654404102906887886609069669197249,36347989618888102773586939058103746,60127369418430493015943232679496425244433890907833947516500671798419698320991688411145874049751832208726785369539,7339766774710753541985257955969474701801966680085631399029637122816365461718431495668361618899225369280357828,28559851264039846546127481236923845,7798466497908767844307422135259623595008115009639250527363897721471978326121254570446443122245896818087011782,28559851264043978941092154455795143,28559851261624356414445013590615496,28559851261624356414445015739442633,45191318283739038639238790670099915,690804753951392322323385886684872962573313539336398653024878327996716960603368377487584879809682402021901956712342989,2341300879505531342716954443364465496204750,35537307283223929161876976973850063,33103031852387927499872723498968528,610794833435407353239550729521458723992340567796309904630500544078483132593257777261900362014026328204735456231925202,492563410275782600153738858754832361773137509131222584163773946048741004834032208286832233827651820403080745575359957,1125543344016485207068989077390007457364146695949002199,4337865405509380054286463341185919443289420969565435030201465717023141446365568792888586438339794546862531453568717792728,45369000937687789314124447897982521298863809895815756300014535132216391408254748831998220017734440058162961126601960817010137,128626952999588363778523494159233509417262179034588,128627042768862818833238919750180588479811298993630,13045344390593517952123391455577222077171422861006807836128,4961176529021897974853795793129118347959532370913521175729147322934755,37682762693105437199947047319922627148373179497291943012058838745043459918869273038020572615325583254022075982669533535544805,5516497791230301218431796684262,669741501215052879916647627000404743661031,7339766774710753541985255952569943893388657444799864329059502187021478613112919260505711082284182722108827112,5120215518397971807012783367657,132937729244489079927405699498282624490,135891462873206273546302544464197792674155453357457384907621778233610927509184669605278983287413941739,154207973622649109478481197839203608044,1604522732972379404910312231926406063919266147078841837,22124517204281469781004442167215627727972869614,150108592584295851054723796273603995442872909582594603379213216347867333129155039608658453925949089263,522136709471645280055880110777433628643194198313436787893808627329963631396706705060916768495532460449651010819958256,8141586158629577470618333397280537968595556061819032413681,3065359284055871379528296362861556567109854061060004357618,13045140875029374798484305082774357634208591039483286791667,1256566527356685258387854327649337305170585552008084000736922353540344654802391960934560089100086571181556,169714663448076634696519892549751347738298138037597040360912198789519809016372262031044034456784432911707521075834022561197020412029331154421,76539056043264832984012532277025845962136916208088199534749183]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2326125801929510428701038376935540950858617908156143669924260681230795498567750720168846994162133929762665478256095013537267954799249127970325073026330794579530418001295734590003515049496167114600954246482350353464097449470272511149260330271362169957135159987235584319258549102049720072368260382185761653662840572303422044049194338066880079766209469703003544872368699777944238209710669182472671293908736898721981196024324137984242208880709792526531256948214446924784731057729199778970331753275229726411007474959068245292698999643379477773470729052969266017589750963792351442010122968405039280066322849679377322842293491850399960328363113938988284421872043592916159378661982607354270120715574821167110067065424604847836551804578290018853017203382464576612839913715397372142830773028744143602285485964884146278050794527238828438429136488734338025812677047810799070629108859592523744315798118593736346900996808030973084608550892286807349694000282163114803201625286277948618459743944379853046649890625709734158866802236605267265131136014853392015338169771483568539102224113965769728629752244663167646290571125473206086938847645224683292264353346377993126437857536256032618805820952347279754205445101356354548953231921779355861668574081368298585929947963979499277587062723764633585813724222418871439251338906235789005716393627032926201709054610066977820488623060909259868180297633596420589350682639772542548778652659429609070483192915652688761699750943889163956834098126016151861356995528166150955076799674900719737792914936392235796250907923799661256791369620325777841920820994825389984347328368867055855146006975343891248956366163178269854968679442004644530960103215595605601977273418425079086959300380132637411009239666134164795791293458449209680835496867866256815942141404855796109718639716198132596889750293020008257694221176669136411583765563065823803720351673939371267920409118288044762362559419544009020347150604013686117215011743011084984586988574807760564707117574327324618547000034156919430811025829506777200694358942359390068613349241455845093566574002267666137755791622972162690740161151114049225125849613747040415912895140268999864399716393746678398533612207675974433875124403879000236153280413410133039090855963001710045460175124341115249038124961894296760141425536689830950809313759091241624518057151218331463233384249897665325443899068840186697955266766853736819693722078111833882621726416225697753216017052466543820177962814464539984094819870189891713515441868192524532769284927794955206140046048862211785465348916267685354839314856279251065970891828482099094036898475430329160966462684981740714118158257830340899602902227795723398213050761949663564434673450549649859937904446696964150653044278349354042182430210210534499442123392922465828702447805773576148931207680826038044428188025061974298351045477718637547326786035976763628389628955780192457286674250771990146908585548083662504230550921251419780390183653379389524870373990818562505535708255143317414160914523790153779001444304064810783030996980686062074187438039355645423635357575070999420578727372996095139084446024455118335719090754768813316146728742006891032315277207805368203765425444701272854570337473247099544448038421)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [70710767046009743987405859045187723403252770264642238137509376,1921986594145951935965295767297415696197125,2009098880077712182611919666799948358329864,60127369418430493483202627457912767243520821632236462489540679320482639978291672707573723942095883679062741329418,3288119874385482509203531802123,139213606577682076026877718164925830325994923632141,28559851305147899529840717818275342,367548823438328301623583342691845580311,111831704900593141892456266609471215550574789599971460315319058601018496563215966894287977855463204377,30830530399283614961624373072930330,13651331164623186266164451968417095361100806883455427704138362854431838280381668316206453540529699,109644454175810129968083764383237071645731669421755516174069767204570385311656924859438129303050004013,233962301564946960096503588171320632905,7504898675062038690821237060408989260909114509715473740753474459862497056966809182673877450001427542558484088,10293792992105965636709822178754081896729128930835281944322848351501169363285104391127783884178792734031095485,1238726763766185241277395932442062688015766263783480366387035863756264898896522134274428240419036563252926,308709173661705415486010425234218100554013336516969900851367877541486473160675973437414911203057332434202489799214839469466298048,249914984625687901721933693802707068629,61480129946108221422466968281663447606989845052660406100628290352289202620991954116998132137620592851940974634717,249914984625687902017081598984475879145,951961242420503894207569461659874592009312099751761073942525529352317678001473597219833983516733111543544,1633829685685189522114880215923156161186726593351079373396774705446630952266478310673749649147,21905774932366479032794878293681916,1595471651815824086181754016966977393485680878293198597,2341300877963919657615828588600906279724810,13384332785133072505869600144330272725880331701178312616133378706802068537820615478521107352921869,233962301564951795799709971500988638990,1307903929471671743788800285133736288027812345683140996214414018543749408788156277102217373456,28559851261624356414425221307574033,121319355060043456867103959883122723962839407634194,38332820851608633118903816162439363549056749273623215574883811470396636121098590486802540932386712077059911427859,4697656369090191160609591374059186978475026459368476167862578539446796820633093564452381672297655504201688852,4679299420362381972522438374945068094444731493958489846311532423269194343585657070664683313424265215054292757,35534330794537129363441256135838887044941167262570617081651990194260811997350239494049579785855636777313336271308910758045462,571203542524704830630180465691536301284880309694623090360354999654939188417394524047722660152563090958103,949721497678326085520799349656005068725654988915596249064993264617169866086585022065531631706743876200216,573444380992454975660350509528708133197085514321949296128255489804665692806691540244194361625528798127897,573444380992454975660350509520566501922586719331229461244832121283732647009888688085170000249972406200090,74556815046992924835375968097351699098237958404386602422722732761894544900670791635630633952740147608974168008475,573444380992454975660350509526898881802752448768455999487494741244458349296290906431077836875405155477276,69726994937097757645285695044766723437244114441903786245733931728749730476682182283247019786531612445,4679299420362849231924179255932868189449670174293959966966455330645181156294314240312557176479436772433045278,69726994937097757645285695044766723445472039159180310434911437001927987767486067665361972440984561439,571203542524761869131369538071410319027264710756381238416635515360185924766557659387904910885651891726112,4679299420362381972522438071380820698415302286738464529366714801711017800961298686456511877328576269028271905,63734730825571100853981467912546785929592976592616615748092643758931751785335445772598350353222308360212730455842,63734730825571100853981471891739820524066036903656237713577566092326898857854546346612596105936548804017841612579,4679299420362381972522438374937656496107846090918604556622656016792304960895300874249251469785383712936011556,571203542524704830630180480516542226450019455018695764753928701993911912640187988724526462665690970171173,28559851261621994870869425868547879,5516479656162055072711165781800,281815159004974888111431009471082800938,16588313339014437688757634822289769613544366864923997181106173435681788392053420356313243722458924,523346227616715787038331858833069560058356055436273714373108550270807974968014404076999629339280660747460923692787507,28559851261625537006045940597925685,26694136973138362909997292354873144,395349592170751165794666695948045685076323006769230236624485686554270120814394,26167211596150080562374796367395491018075362047340022129880567032497353561344276178749,10981347369722048685417231857699535589629966524181468087049794379211784767669874658594357292148542,7798632240113414574159822087934252639556186978422752845303512694534650431402938127451600985705032367537760065,233962301564951795799764034488533231487,6037059560828392943762164392122885068785843341147212970382992586234966216496655642226019333111426576571443072,10981347369722048685417229649086761685849176801130872637231859840888350891927361107124620164704163,736945747171434683031043721887888374865272162710416447613903786129705218511043009732041904601421611902914,63736088585711566864932335784645169981440889140050068130560649276529231430852413481393444463404698428991158200296,49455591922306195295672827624645032946963342343420542727605674069163484605166435732726083515469864758603849771005,103851436469521302428278828513910573972726992591611640529659903]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 30714051723682130192477121737861714620846075863086859383142986179898161165951897113323924309535423934594490864490516425120187685579044189584456157881605687388469948030697330808813362170194054977441383033373839832698633431935585185005461390629268383176334778109108906240892945212017471313146570717511344058415346138831341366137589920723027718543951786172656537087256997760305811360274006383160453568245827644827635394202274668732755284400619900679789077633026259049167553672854731984109896350342361557930395458508507985429685508960266692619943979366895041580289337387080768058210330484469084789570195241547713771481202574623548535975638606098862641442966218577647189412470873602543095537550324102339680857179827212477717306183162937294998389437589663177305880363085329457361778045679632504110852287917052598540053816496400205957740186128918132137512302712101294230507207448072021581841079818128174916619030962613505042914735439579266069612054818169872231557228544776774140566513112935377815708047098797108356482484989416441448765185512736303005899786693323156751230322164684576742430429224902038463844187312746557401732079920420764479387117155682607697298805713449492918812104693840262400468338032166698574534555144248363498178568391725690169281366287475805145660500701676514852526605087881916043168498586513579188145350039593321114579619552707520019076107941275578139716739649587487290674031003908999830213907023985660302899873298551661082187336146450286579307549215676102141351797527646191273601275537923620383783127791436602756057186938568252865508917059325182896670708772477339985547885080928779486216514422977695971017015770529143140971264470580691473872776645796781723345091333830407592396275676129426638081343449628784023333658896546960515989117679343540292667933386757953789523494533201853151873408387109452822558807242869161884474728696601588458496419125243930095463058645954719227416553524369868362649193384242419442206948538271317335798260757491520879596315130373720016059688852310667096759861253458933793787686024819350623738766085706762411384359384668616323169100312358904147592802826834636501781952914579373905414920039849379745830617415165678522748813153401472006350507609751395295552712949618075739270478175099507228858840486500915431259801684316937059978064182874924090427980347523776784791244003670654271710335643978644802208916633483616296677424961114077994827910543451238558076355522831911014380314512289276429819259182566262480464814977055277977724604223919112164735592142955620005152352465197556816682754534135370654543743437156334697132135337951719341209911959720803098338470638594314079699742136803676554933347041710092263693133541474810725702112772193164653249971701752739444745186577444825317651997247179196754368212690453215325547133293281035051108003933581358089600422652856888672900950931555188718111164170297390642642927042592506582790584681637398892586366371239593704645520191584874747885912307465990849510050169398321669120299581218157735012220608939008537392096006681508628557391228710513774507128042050271397923805535440001892695781709509)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1340496505093023521169095416148286338604635839981795976224592265733419509584369664401151731834,69726994937096265189842548195142194206987263771887430000644905845943223244531089199931007528721721467,116206206350159165741223514001563285080669937660855240731668661873313743174677389516556614836333062271,21073691125899001374381678383789322536750347257782897486173567227593148276505011942168799527455760612949271945928051722922115,571203542524704830628966156804478353750113229595287807736252925147414006400832426009952517270698931103879,4679299420362548858747253788719383228599501567357335582827973193172870082642564955224106110741346219901167755,370206873534118051888700684520588322956,1039013191120330158790851083448799552947832096565642978963396836569313952334812815344007653517,523346227616715785671199966265727866683454755618050653888609369700874475894021782332998566506667732893049580578515089,233962301564917944548451068987665459382,4277305753298215377064665840166063533476553968454353416321501092018368225933138883382837800278446905103787329474036607199,4679299420362381972512490756542286673920927576844597843581020851185562398746448404722784051632400580074383664,4679299420362381972531887091396509901076580073596946688211937671435100163882582929013328183051710884497959224,29856905399157844589162622336018745,571203542524704830631333814172318286721026195168679989780250734344670796458024676170521197746866064828734,571203542524704830630180354517559260085167764661503525429431805283983588617281412552238723327525472282988,281811183622982011441178789212788631917,69726994937097757645137470313046674041761868847081036333149354689072190984028780047214787732892133786,38332820851608633118822324277594412432760238709510945534615722814008253398529082520141810576542891533427714140573,69726994937097757645137470313046674041761868847081036333149354689072191102871023818611294123208059384,29938936276057447385418350557276666,104660888369209576531771011535798740074035045385130707851225599]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 490498224713430729597111886588023145617846683889352008656884536158814092710148540072523293904583856630391857895490345679274127270099853406760595045631166738850509417985199270216189065245295990225549490494087139968630161780000681111483576933897596191315910504452492411776951047316174490499153944422724932969809126194102036746078019373653468549296971321262588576373345888758794501295872811556440575581289620339774652501118101879192375044235566277903240298419942987188751471437208347907331955561905298363915663172154135812150561012788711729611991112900379800305519641716514143929177116538621005868209807214784215288866427117983995153097589781322171342296630318306523005763661249123042874380147095327586866915729283390738298916872495507349043159481718319058756578307335060967757247875219412500475867477189750096233516574786308743450689000019790404825956839268726375241086636689398153038903665844175953522933063160996806828198490399181787085471220683658361744568223289036946177160233205137281670727997708195631362091048064160169287588697729988752093204935084290774267451402264276411135358771676649432263980364198029440526508878113000631015860903955588650079924678395926065686551908302099773339775899277110577187676479592749863717165370205747558396728684612823873063639174298410108998297922401153158267391030935809833962095822071432772071565445270745780341560711618966752218823818399079934013403958341816953631303837812560266534687051694286853150346927228300902250330893614489208085515816156873315397397822605808773770409518186034813559955173850241027397885069396891536947108088740198061453305775796088835022954273701055244245491369123462602906445192430084526452240966914539189797208857833427140212780262099045812386726895285193313011156086939771268263015380769547237373878372384524794305859769952820021043512347466624309734028911082571900227203231959686874886606179586653158194863238383109151306586765331061748340071726956572020643158110092483216409189914742430956708830421503178828372263076883020192238892106314941406530499875097761534206203870474243960462659472117152750283829521375518204672158235498977874211268991182655128037499454483674723800152782093348313111472277471793980782896693500268429637512109790921277318017621332062112669904773135551557926209850243336686895901537831311606459625200490040602337282192600556276260544874355249073810539874704582287389423452001030372476802613047160540639422429746042470712963463875227825912821646940222529420561418543862082398365268265155330690662378365282675938441606693470982898716052099840259239863950801644117834714002832108467453281845143779575276168467021166163461396449134203154228461619539186262079847980306851313298784043647079242559526135743770875412956865039145197855414867472262713718420621633327827609187402307758263175758056748937484064807958416123740065972802077716600085277163189291220836656645801582182530708992)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8511596061657441118791195106573080327363509380747196818011395836068382680016856848084948918315533,28559851256788653135949100611316271,1731607412549244847016993090205015062225522828862865088794653920996878556128305787938259085873,100895451276678082452800456420906858557242303509330170826956680616495150193446615968011963053016984115,285804709201802601688288722337874258648,69726994937096264279209092460706515028094445480601966459621893963620761969644774251743685518138288951,100895451276678082452800456420906858557242303509330170826956680616495150391523068801268292645562723327]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 395986719037521131659411811216061351644593070129178132457784450658150455643372463769159003769174434126589871316154222994882828960425522526017957169846344475689341789527973869975577434446752383201911227924252761658249098073440031613955699902933702356276890321124677270348640533399252026625005269364864924241608325485074160172622270800462950924070514845025108329992074039094487510106382739264675403743233058634366166305766706616951073770481418330717985471630208990663545651802517034496374410183078616401565246879852267797858431718730105217068905137622694828696823647210198494093625231891529852853412327059622022482034622257257387137120614428634706292642320516507156347899045869405103090219403376281577251815533623008089327761947124070945887386609267871367997793476199868449563513711394894159842931773816000957985778180141801860100031281298378919142513041218427314907085507311024526503416086394032391895097077775834038861604193168942922237114268956753734197331101498124823195470610468813337107456935543351886475284328110125547633493203261506236815677943089670280979415371581958019468632161536224859232159029942032681248535385662521643152198339052286833156716422949097401424786243091589164211636315176076453873574669287509472695353374482615615846155641325379801384866085775321131521891691793076517260884717662659938518779730449157274386252944458398953480847559418445369394808570538638700671060982094268286799125194514795656003224466960545973152638729932965799713586395269310392069750107419251688893902445075121675719493328760389175202986625916164101597119782722363591240501733898046931961183112907501127497608048176169314853457603326075560807251894951569125454837569095357143685433391606415948333454802661800122201799258905765262540064313956959270736666530926890763933564369557747810193305099301875328182482910452517377867074636234965757092920968222954405706239026215780341616357761988440634124312870008273688175853584841383240773717447269989593260613341069043193995844143765722784514491261584052674680661264408483675753364020923391049607848906068630937989337922506003691038132887834212576833044501516303295887395916175414119579462586542307158226447059788752473589657602821200939990854977793509966325686130479391963743592024808485457624581250738070626175020229954120619494672229143798207521763573631204565271269363157037985121518326060119224419073003066557781909991760122214688374909744490684455537385959800237386872842274660518661776088876363215401579394111894106700735176229027883603774084716518863862263213933922983027231396678582141681058367948234621293044547308580528748692384516727705965985596577897469032935601784645278713068616603250051845683721687636801611729547885434406041760416021602607144324151149709105131070660610122540421615078382188498220)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [12316339267172617486914118215442731757475867127603780618524985426818255638848463863267316633545734,4035079456979211060459428730915509651753455043910585585799330336712060166372445950636202857362950183989551969927113583623,7504898675062038690821237060660956466586222094185998809089305961075863800573368007069107410011060254288227338,7358114763638674134449997227816874480047669883626061977547044874348984214930126737130198331590243863788792844,4679299420362381972512490756542286673920968020056009835532976798751892650403240230426045875997733183801109518,895967623866058781980622309075590698317821672535605003842785201414947218624415465251732975269285829127192,1039013191120293105321190808907846719648865891204491722849075677292228167512911831627458522230,7339766774710753541985257956154742044581739995923231506096292638858123549251810599536489865126700202575637623,60127369418430493015943233175301936757162263209947282079765933022216230001480302259843645268907912195289227832440,32534718329481388133791710879951995,29856974723799454148540271345183915,2572472061266967941199951103801266237717921925403194890813427079771020528139062060188977218016517521210162557118222281998,571203542524704830628966156804478353750113229595287849642986479971418823052535530662387448008253798198543,7339766774710753541985256013278346775442690911032848074558864299666471321964289088704480549150544740604816657,571203542524704830629391145280092557650129771530911546798982621956153654354296238604474984763447723535856,788459876241524186836936905820576696085370928477236930541876238338804229575187004991976443645860638109175,18536339601638314466037214103174138565238634852317347331962226017017930936414039925374637784910270454376413973922577882636788494854794751]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 14657182587945367174780748274262950557539450229366712198774784827222947494920664995917499660033285910065524940483288053980730176869421235488112834448776203752335670485594121105110529816399043425091251539614763314154580782483630326164453256247782039494294283833416418524726478232325776419485082157927010371782696430200616463536818223999625175020421542311276626714780054009748903463679407288417083592611614410762669057288394498397039900944737332299542478544901278488034464873717410991363366404277331051415666438970550292746785972859767466426509198968609217066365188913216362788775435324535451562431184275582195742767814065676498110221461771547332081500043442692168870682879820136241412613792247654576717845834641575740697710819271076816893293708170646744579420743955270320778138765726660988595337646261645285656689354759554766733476537097798469236374267646103088574014201737184793290342824079071655911039850420436110316258043866437463483345091945842584965710293971954407601592796863769119255415553381824729512227831790814154055781857812394734627281112484135983454622282144183730768527010699745286648219701891893258137333617014796686668595207178324503370727941138439215127565034743981949917467953864720023956072247921516951100921010533989196594707889407381538970597856805148990798190112846246552508665167712349795070256485075659025630629126035014798747762880337764874044618367721757227682748522195398633228939523136909083947781853744288108810032598273072547061469203080716136118817669492583351270760402135229220484036917662640896126771684225466237171462603542158373114560296102698524684977022488439145290327140858290274123009068768914705417496169931426925334713414532815265061888988045237395785041551971413917418718651364412746037163837911766344510890237614484982772677210113608147407589863316271507218262836464773828386161639917110579478948543629890635301746921652063540093342788488441495005127614527147257540119564708401730269321506753963701885326690715760102393243898416325032002517229825709207489416902660337629705404069780703626445573673469650414685206231617386212174741401931892237816856242365765156894261349314234913782450757099078730551745083276118492184925237266416220189554106357079116469528905981443367323985264183740286692181195860240654654170267866601178012043885530478948939729224581860663482345036298130938066923941385743581751332660544330164196650759865680848017060496882930529346111478962132649072351747809426811265130877334990716077068450581677151067765000631970682706112161134867517343711417744503966935220554516408330333156776394767172126952172098249978959237205957144397593205092748336887722782933391161366237542763722647281505626345413346191916074378850647923350587036463853988905075743922053321729647411590531276527077335798618020170821456972867983868681542299006779063743862661123811562188122446662914501198514872414965599390)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [17201464199093058415306137727839838,978838179326637537771247673456623136675725716221626178199320365890973338430426134718052255523567841685136,3496198981664596182971603922789,571203542524704830630605313337733638319454435222676246115634126230561241555078621360561799941700978847703,61480129946108220955207570518093482030833879271093048267366585076484881005670397503499948424135521395787633373150,69726994937097757645137470313046674041761868847081036333372373043385843290623549299373111512867647457,571203542524729276555748245572342045014494810567278346896278150061315096463198491534505278354994069876709,35122633421438936030380960167971852547648873382634799250081182845647753824149507098605549260180157559763045694830618815344630,46031479349685146376701304888809946260120033149572663262963839050287378050578957040762481426268713330852086455320115876999160,83477829633680789068297723856393574777398035358598863171587245979447478519945442648324080515032819692831324795977361410462528699074579817547585078538239]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1381993411342821288358904533120917242616406182534223655034235706789939248853489829542175088051967708795277016079122674428042541108934121965695365605658809539306873961105353263874569625389029483965961164886087049575465155443303652427877379907760377493359709125515303740581507956609633686296761831602122935440857535658945592782601041828972966061747240290486002362109767822326092127700088544071099251182811068917766377429151050296527019173953956624244496088499027649856546078199640327566552182075324897982116844524523513104180833427444543771205508380643940753021939294510893176564449447515406858798582801541121527472625890866265572401753530583252099755722920276356210787809720734497899645580563309516897777725354442273481083453917615510798943521889839033428343341377654727007436016180025848117534830741486565858237374307596733798624201598097902060840262908736953742580741363926121500518883528637552738363408427503263912084654648864161369236198870232811219177811966394837332091080895599372549914178291300334545877972140955296478502740750186911593084395325253544753820940625874230751929223470487939937895843793753235242316104323869380479756994006848804247287384631569980116126742983309891128497929161601481313627342199471324971087129456023141142723919332255450954987691955746845377487376692095916525058322966402926268079971784205807674527014059792980166867897341453034820760139637111624238157691938344727074519742126749754978059057102473885423061460571495362404586025343313001224925167543877952981145999129807185761866211074385341817663752312728464652529998930771287016328885877586231824207270538430191864539661116011501086554359217618075905645261474605162226246544087768346119289878092059563406378623060313464164135006112614310473035706112557379996865836212365115812725767008663374317505994804477259234267932925645372682139659461820773593242222065717497188540140604628410764708383155518985869323921587848092263625301312458059431575311028638171136860932292806366587335852925087870459571439268548478437229735596883577105748661893435741023931227411463017090606996315996595673836453341719651350462726675891775058445902024146204664272394868845218804629460078224194242907561559997335519060036021869852264558902449589831057678144595305122659596169479302376858641127614928262464772384720429297388980789103017032383741491778572001821370698743459538159407036051421976652650033929107593372906543376435635279473279883120893235497701352524378634774544009491572098505375299976476542147017445772398560280929921671247622445841710330779371241258798010522587222859878046025900078154998978866177542611488337932126443935983139283837897726934417761182914577685966397347770565406455716455651817515417980438832023792844348978671137684371225257318298901633840749093303006130912537199137297404803560481387753703771498385)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [69726994937097757645137470313046674064800137902156961707443805224069608507403623739906089519759339606,21073691125899001374285358695292777849733251106112352668827105972936516994657698808759985589159831933061355660226394830516312,60127369418430493015943233177183912071512857264013595775285279070355639501322923934808812133865844192801410101338,2418038762871858169280064516856560267687259281538471582453658517155337322421193894250881226979669435028644778363874048272704796209243,656327998529547153012641583992294661853292167462399607007543992359894045978613487912833068757773946510547236260261980,38332820851608633118822324277594412432760570020298832572686145935375504630220950832214750363035502518160779751517,4679299420362381972512490756542286673920968020056009835532976798751892656385496378203898764200127056108957790,38332820851608633118822324277594412432760238709510945534615722814008253398529084548432304259612152034508237025375,38332820851608633118822324277594412432760238709510945534615722814008253398529084386173027430398788642930226737248,38332820851608633118822324277594412432760238709510945534615722814008119572277827877500439180623822166537604804705,4679299420362381972512490756542286673920927576844598064260378735516664400104052150846671295223385276006117474,571203542524704830628966156804478353750113229595287807736252925147412011909781828232851452215534798614627,571203542524704830628966156804478353750113229595287807736252925147414670365773398063859354037909958275172,4679299420362381972512490756542286673920968020056009835532976798751892650403321360064460482679428972806254693,571203542524704830628966156804478353750113229595287807736252925147410018067788150859042096504944378097766,4679299420362381972512490756542286673920968020056009835532976798751892656385253019005261696693860149957341287,571203542524704830628966156804478353750113229595287807736252925147412011909781828232851452215534798614632,571203542524704830628966156804478353750113229595287849641159513612874072440585955399363577892492114243689,4679299420362381972512490756542286673920968020056009835532976798751892655056187272593654722870402468494291050,79516936981811260145398767575656336685505029303416922140754844393499215482319217517572075186877088197973815439468,9853441257835871918710715532374569976015793306696530995384417906931259186695665857481628412348945761793323117,9706657346412507341967622995075236411804813147389761003465212221210496122626002829765147224949897717853827182,9633265390700825053596076726425569629699323067736376007505609378350114590591171315906906631250373695884079215,9486481479277460476852984189126236065488342908429606015586403692629351526521508288190425443851325651944583281,9761701313196269058246282696562486498383930707129799750488794439208363973138390541644067755226289733342703730,4679299420362381972512490756542286673920968020056009835532976798751892652397163353741834292035139563226771571,38332820851608633118822324277594412432760238709510945132905737667513489947427481313822080398381218951019884556404,38332820851608633118822324277594412432760570020298832572686145935375504624776433529416920456620819490236388192373,571203542524704830628966156804478353750116521006186066920541926909710588612911266947588812164048235901046,21073691125899001374285358695292777849733251106112352116660426762282282790507811066526827828845456657337616848745627868311671,69726994937097757645137470313046674041761868847081031217804312151783611720538854658150669765537017976,80118163883001361451738474608434406964513204035937452027288085004869878615939250263517762301876478776477860606073,4679299420362381972512490756542286673920954540082676260213079465244349146570159559631687493913886504303833210,4679299420362381972512490756542286673920968020056009835532976798751892656385496407920505516738947516972773499,4679299420362381972512490756542286673920968020056009835532976798751892651732955023854535827247493239783141500,571203542524704830628966156804478353750113229595287807736252925147412011909781828232113546423789397586045,4679299420362381972512490756542286673920954540082676260213079465244349142581745405531208415067203222416502910,4679299420362381972512490756542286673920927576844597720975383962807631876647768560128024353983929214461653119,79516936981811260145398767575656336685505029303416922140387018516157633105509910501991055358289977988501685252224,433471974672437470105877609297791088231321484398887137384053851513209363024953429243906448066224892470348212009545857,571203542524704830628966156804478353750113229595287849641159513612874071953699180142456684559703675613314,4679299420362381972512490756542286673920968020056009835532976798751892654391654404339611393100194727359262851,80574019676875347954002245582420680540029587108298827874501434176671700921733074512088849067083212547974766899332,571203542524704830628966156804478353750113229595287807736252925147406694754360246051823913980151898157189,571203542524704830628966156804478353750113229595287849641159513612874072197197040155543532805125098811526,3792993530908563368979640676359905743848404556902902625339934602465307863836998961574206018989651638003449146428386029703,360143211697052047755211283885091906603090095580191663620922327852001540469458334827899117155508052841135533619562064432886558856,2572472061266967941196943200108981671110016004164105482990774751255161470527434215798331177401128769089231262123875741833,38332820851608633118822324277594412432760238709510944530230345425876989864591186639016220776121841705136467062922,2572472061266967941196943200108981671110016004164105523435633073948840015047277993351827313652031042738216099757141635211,38332820851608633118822324277594412432760238709510945333748467281634468966675517446637494850730617950963291500684,2867197714893189352237905809973968956513071814502262645978521310908497547071068600204428872909600860744183994894775564206190343860365,360820133009093262320538045160517464147874381975547087588475862376381422127449487531861581691143431307645768869299403770290090126,4679299420362381972512490756542286673920968020056009835532976798751892654391573284604717100701541137547112591,571203542524704830628966156804478353750113229595287822702761334373235603336439029382052995786660982665360,43962794396612798798243566841357323543143831606977368501668933871421665921506099610861736501254309248465896039159760555192465,9486481479277460476852984189126236065488342908429606015595384255796856520485512360866705453132792128822423698,4679299420362381972512490756542286673920927576844597843581020851274759935022700162273511510729275117270053011,4679299420362381972512490756542286673920968020056009835532976798751892652397082224103419537779491184545214612,78915710080621158839059060542878266406496854570896392253853798858336167392497001348506230253822966700717568536725,571203542524704830628966156804478353750113229595287849641159513612874071872569541727850002863914670469271,571203542524704830628966156804478353750113229595287849641159513612874071710310264897898733680591259152536,4679299420362381972512490756542286673920968020056009835532976798751892652397163353741833849313281794197532825,200602162134785855818984475857304608685577465376922,38332820851608633118822324277594412432760238709510945534615722814008253398529084386173027430398788642929958301851,3551002427789685551102436411543523012143913472283449810115108257960992791703951655072374699736849778604033948952878493852,13384332785133072505872315567952192434365251490727654325938579717907245628936032884920745980342434,102285095075,44217831929270890320183774146867365,33138002907672477990405953945727038366316933231897238779625339903575069087749618857327642948205118030435772633377904236015795,1633829685685189522114880229414648629363183149622896522894918311283887151048060149469683396791,285799435537612702230394084892914167992,7358114763638674114078144826651670106416135000719070917143012541274562110300842267389587772831752906696929475,493794722969419926261990588400957352445613844328335248316113506713334579643786024090418609849899641492080754180600015,69726994937097757645137470313046674041761868847081036333372373043385843122263703956561394126586753232,69726994937097757645137470313046674041761868847081036333372373043385843112360183642278351927393759441,364887771021019751708292208609158410450,4679299420362849231924179255903232651610494560527739767990794269228984869593951858453708501072411505815826644,43244315818292582022937685602611413,571203542524704830628966156804478353750113229595287822702761334329676799642887927300105932832826552594647,44997404164303305083321460570770432514618328326669479685763288,1633829685685189514876660173881606335129315695490636418590805635140754836888898605672133308638,199442100303367861586329596246909468055554169314309474036384343976975375838768787861549478,109644454175810130150290500610221434002549968830451585724055172981955866714608470809753732496729682398,1633829685685189517591752121037694537382899460097277104467216069827884387706508713633184756202,898241544534322743157383167190212401817472246070958543448569516829555208406849353111770982619652168987117,8511596061657441118791195106573080329372378119446870270014247329300948493944148050658383865426414,33138981343216048938166893777277525375414482348237511313101519458461659048866530556806865999263447011227492238488444894032383]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1360248761836462283955856331923799201869378550215660748666121516770354487045077089879468852006997126256802561924081589611152323211510167438781371498081273030333052912105159232892742231412509725893091208453777958074308678688273969630094706017952838060236633390328989721801192531843626654622048524388029769107981248074821099151078256438425741751163518778890831749723355886964667602732274102734035448792934514419118010646800793674564381810096471206559028133557929848017559592607345839568027840773874595734528222646542988630797373357119169042526371204118554111860091157686110833022381665056091532322959038245741572136393006614759028782948391683532250191746021735689471359011058167164375873548035185049144059975766436285156397667849185002317366976884467084128991543567581993776081415030019328162375038164461733303774643562334439202495851118320888534783790280018740494636343396281906558498597985287402319778339015721383550945363796136805206610824081670831321484189552600852969933146852185440115190168933928324196513933195473025410156985047130095584296729129810141348289715413396963132769888076135655957678694153743783987741007409186706841565845822907091018768805011691568724613644052635293471363005327466598418186739684384225136564060352222954710841290916779241951723175922588188191246864269309202691195344393957922119040289654976194895283487376446663294612355344447094946940682923928302143366290812235829016449043285810491855455364948954465308341511158451465384053856432281316857052564216600946814242747905249068338845603624080350443552236247215639721017514439646660785218810181906909665296759801552197722981511220096387068893150084661959993949102332326341057733533476155068904743821531606602624451399325466876544490318837971631221509092016816305647558516242479034186496538340567863358943680406664895235822302945360617555488756322909155307218134632004506398606169932538485443099087484203052208259904927631256260486461485555131693040628340712034091177006876445421963220863576859072376121579673167178669825427943924265534342064980226512184045143108159688875249041202978145863695379513037081003811573691311824942489591696359705092318535326648551938632449592798981691627474409315274788191271967234781198648059235186984573613180866924989520243578992724741209919286006619706481026973484705614560550130360017649023770713217620898987513135204695990607650930741881990930390593515508853268869888249092631100945004214443971790048310167464371567631724046276758349909652003600789663172408967366308616234376252171121235283277209891396731292825047277400663661195640180958190376179287116398789947239505900539451010137160071284540194021081751383904658473205175144338585876096794714628600321663322101151097473107494556086891584048674029843197311203112095381477218217760061650278428217050095645282650293545399283533430250354030727886331716062574742328689197850059622907488140405932786667014066889500698423454403986514703098648196041725290042038305694167592613150698143870256169730341597573019446458211767657977192111838989398057326763377451774757516472547990593386286180503936450345121940967305597632327882853709940452543834571368563204)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [77465162623701252773719609223817031895139358487087,13384332785133072528111633375271171142889400491998484585455953733148909498970608046777553674941034,74556815046992924835355596244586602167162060186920367128652261716669845528534696328592182391232476725698879402605,314022468416377922509392480482053426649171875508313665819572001292355611929975021480204862799922120941585665234154099,13384332785133072528111629952004983134769761924359576896051329317398859302458876686165538670490406,109644454175810130150290465329377344018655985716306241406521445137824901388482172296408224383092503542,493794722969419926261990620992041004088161864697000122704947102880392462591132700540905858816955153635552859967828991]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 296216752268043099960609041413952939184399398775851396038055023772926952230800853552923618732490862750118882756230932836315394509048396420442835245277261216289088635461833397418388361147385573132616889896788659595847740552512759919633036035596131608208671828088663091030864740353855229396599801516202217567758425425240925519879885998794655302989104526855876541116159437476141484050865985161853763777987812331092544487473363201341004229020633253113509550417592408489951861682283696769538728134417289384274019118192542256730335953317577058708573772486402108672678908991272948516971422074893293655780750966803219748177878995892123634616410648485522085040312946386936890805776442887488042754772924452954734377197158628300118550897574030928614568485694228784332812788959685059655745348216909138198782536044187455774342281807723529910491686692164299248212585437193668644007153514056077683041670709542249109206912242570018077923533571228954822107393200159924571739828648198903047385452491124434464931561953312858391240382537059096752134403875322647051326652783657794615754562323310570210449641281572437667800441313959383068620797638696921360467346913600563625832970117366257961895329778582234042230833979715752414239043650260852913480601543455178958565342121287496475613319004059502553985046194505986596330230179838107260549171338859551340329712299778606247206898631233435427404407102591820747253544381475501853410167475375694979682380745075288186213219793117710660838846836825432797250104781346132555335186074708805903301992899133386699180177431501800484383217017196425266977585222520583209185088899628633598234726224531559688710321375709020048205561413691193336111569914230784864482242448436297198013792897509782348136952317720216642055603276298540130645994012792132184983726276287177223266960543562702883562821354556434295769849736864725868945055315875189551671649794148185096810750466731278433309862126722490935597838836649413905977388995282898939661582161334828406417539856977867960864219301956575655621915094323665395995907283327047731759224794665432891820270278844834023495155740630199637220707960181877128126294816492728488167661327709988676505673397344937554891370900532878245088048500200089370397742914130965167048956444688784777314872618400210949623155654238676273913679373000711624137504451250264733239221635587290587525664177088068886781020440043002243652896650596398507580399045701181757434862454033470247239140124866400828882787465565524839388242540983921092381218186073856268309066369943001174494816032678542097616243360660215364298443752644778469613518144939142415761855445344326041500858056350663519516010762094618764890093425175142295777067332059230921673310378976663977070209630245475397565058644576023744745541746737717214276211695003199901788526679517430676)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [23594858167529844208449983543747379276386776146,23417132783969506147852407860785591461742392406,3149775534528534712104607056719717939270771317501882792070181928426362584730973272,571203542524761872115552042144145571602514709203813318939460629942222477929888729487299683719464555656281,38332820851610000250857503036824951812782215015466908204157005461153427982006882287806018344387672286069547709534,5619077076268085409093386950054492536739946095480927995190643151119316848289493174295465856282462738002854330839650022495,1229735796255624072885772215474716432240312473211517532960972421777249572995807401531962774131379748222048,66690945111269474924959776771729898538172032310742197421061234,571203542524704830628966156804478353750113229595287807736252925147412011828652189818244770519745793471668,12506217297697477891534857567695967687875069722048519222509,36030122771129815922743126184887495397752029880336258082658624182241411773848202935183126775067684746246347958061868012123375,4679299420362381972529897494908856344789957894294193250923883419047501758068515475720926684985534209950070000,571203542524704830631090980560790622753865156857903884083777388485406405286890668776744225096296151758065,4679299420362381972529897494908856344237791208503730866756041819345591694110897565992778698030672671601177842,4679299420362381972529897494908856344789957894294595083514662782033274183525810503991344987333283727909434611,4679299420362381972513982969188883609050691133040053943170822197015477356894521814128524015236593548016071924,69726994937097757645396848212987136566633930231451019948254100198692039302231268236189919605157901557,69726994937097757645396848212987136566633930059811519371274548062557172261396639670891137920594457846,74559915866081542833452925100327176627448882221328735576191267088322716527933109675798937738254983560425357030647,4679299420362381972529401689397343616417723184119114659586746806192689660303697967235317764316670633330193656,38332820851608633118964920278293351171995985620502482256708051055245123674822339456796523355193480341936951899385,571203542524704830631030479662761671925991599623915348751116195551991873731379424532051078938162291127546,69726994937097757645389437519275948330126821688410463922151490919673438306132742950813413164860945659,4679299420362849231924180105754167710267464199718056451201325435996570312944899896248630615510774936747750652,4679299420362381972513485645967303352787416402392408722171071083760768017483661751867698394550293227120997629,529502791084902423048118562204320264185532928164722349968780608838874123316627419052209876676987730951100609484403966,571203542524704830631091232527996299861449627383045779701240164517351212503018278847517934206872694404351,5538029581334482064333055939188568644519488966690260603213776213905533474134714346172237081004965719217129402795116573952,4679299420362381972529401689397343616417655780958826394022927195147278057712258475179691101753411109249987841,38332820851608633118964920278293351171995985620502483261191454276079609788685918871068559728963735096938333320450,571203542524704830631091002796491252958714747131803069352836778212258235280109844302248946823172305564931,610769428864966040251399930653505968930405704005203574311529205371922584798055044688336332122054316737019900485285124,2040857530550623107425986309369384021557046708542001851061782528027208678115919564508739815961131143902429398861942148600425508615429,38332820851608633118964920278293351176519335070066258634404116816018577355039561110048998997241619914507316999430,571203542524704830629087603265682839649479461364733099217900983325409629767874681651712331780525134034183,37682762693105437199947047320089529657539067677321162251823022441256218166462551838536847967996473322792029886507612951917832,4679299420362849231924180105739342703348380183473799434030449258088935357696554903029583445804881445205947657,571203542524704830631091188063834032732030584731910136008352819970345768659213712430495174298005600843018,4679299420362381972529899376884170695384011960607085178630199131088458388947782138117775215765395183874716939,4679299420362381972529897494908856344789957894293389659284150991678958546326107172950910257833397671692449036,571203542524704830629148311668564893682945694348478598580013628318118481137702880421179198142543630021901,69726994937097757645396848212987069163473641745189882789561029430470152351087099381977960642982819086,172635677703368313648082581102873276498557685840889504115633912040996217978776941365565665546411587192996296009986949002752537871,1252389994361172439335977674201381329810704,2592650814141601987854585405309970595775065484229188487321613712553953580577328951597108229207202302194498000827206612248,8511596061657441118821048196480065025690627039390065967740713626522775354174829509508298772165926,5215248346573618490626064907814689627756562826514249085432727973546271279439449806274442172351061141739628100966632502568,127620573773418313024060653306746516777,4679299420362381972512490756542286673920927576844597843581020851319350533725320558040676553434432536928433451,30173966186365646771129730299000846895893812356490972181861693658064526651973937149228,3349169333112375955132529568671888077947986374665005531238696797921199883748709930325335801678750722578870563065252918607,21073691125899001374339113663197662865485671791821161965052473728663360012352322005013340033938299552003143913529740651246935,2024940593141410858820053386110974447274455838856599448857816650851941873949669150803465090397,281815889340080464324028177186423059806,670513571998710104034163853632656226759287317595272545,612000741558603367726616764435797900633568491206041584536186052544616005539669230760477162404076626401814726691632487,1113222863857305790404694254754892060425040326610745392486915137214200587193835759635274663750633900848566,16588806303710185823809402349619254197940968944461979074157582168819814485066380716910835361396158,9119521700719049087962170095127195949470749932318184427086055870480227356135355268927826205789468701961074115,9119521700719049092032262733233592100534520563453414257836666167570443832974552380892792348298614805408953809,74707121772290449694681111313431774453439631483695894457293044199295256601607493542760061545510009564395145901534,6081639759222909567281880502259413080403971614878417925605,3751669737412036649195373292464242097952003190625120322174263050794809522558110096443434627287159925921998642571768098723984195318617447503651683540363024924079123788314111]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 6473675742446400670917546914967008842590435316992935203829336132211832326551573178258475854919553239965676772032927722145139690408645744746118044498253660555620359696907617174924284076128748863688898307019903537249029550822623892539615076739071347729870029308474167163495724836551807559255668845750874244854848090560106211248789982660048070841457663150632740512304247405738958550923244502882753219694287191006128939081306918477915241533397713903862890220464178085824613715420316867406674556027567790694936310750361206299106385364121122968228368986355753301413744619316571740936087359342155737258753846088170895891437656932259241973052663060763116702129126906584504597364593376922226304064360618480449555752614994464764643336766073473321997420612662711974674464746545443627003842868466735393030382918824558647974439498409867587253084076139235491802487842379223949912896453570891274621760728121704161812192553208691433464807893198423993837472425433822642638723298702225097203201837816302215572607556735391086061817895725176961469373516566898781346852604474667042109708561156327205035359943928150420737156424518757000148502303540100646610196927825866837425580009523256000683626340227497679383207166896594362597032908403972534348628471974773295494015099767942460940845241058392731350329709867053948815383356484320803507418299194993522132710393961459568916629114201282561980144700398925615440232007438572856052766777836808868556114273695656063103430234465754113426045122204240817383222891616335986659851372426040819025607753193286403482023534822741119783107519035803878391580835377489112152917190305961146550163728773169427319426208694570009684700384672941702382523946735313250144905300829057268874644144952844124976458496431040523691116172913984677430402573762668640225155420433362518698666512342712135870749004196244684166640151507330490115451566065501855698831085043042301258974644828967349173647488906459178655194845026531986519247765825508418879465196409301346385790351342826878177452023621446282997688644821200068474036649470586868152699649871561154647153773191642087551108053344663284410583308861734584318551493812837750139383599152511978831313504176836154639202838525279136305092620837861778833359053226735414066950862142939549845345493111745615193217530351668821229201556999219543246065056372871723492024597424244701338774611410446370106806317715256745406877438420469558763167416520950227570380144176141763132940698617184043638926156658409473522999548153789445488903584505880906908461023250274205963052051785678042054385189109314643407464609504671015783518180631872447322471425266413325090772066131431701063645259764342492608964840058023880617411191889975234607558798071695106221039289934468472195166453138768256330305066443850232260762175990327600069824097096369748630478367942431622906650430883614148734998104754174518171387255396026274940521100714543726676771913872156826489937004404141275774471844885057433703588393098230705405571096721062559443251362426778935767477118416470715606454936360502784600074550604019336183036653162687991133971178484763986589)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [670513572756935440783799372440921282776309748688074549,69726994937097757645137470313046674041761868847081036333149354689071541877590774446184440417814165305,2024940593141410846155293167453837400717929220253550556438335456716491626304850797678773254130,69726994937097757645137470313046674041761868847081036333149354690401743448849752775430166953228089331,4516296646315189452987548874742,128983095350493317943826121997978807315475684505593,287712631308642089265247914771164547231435640246760383657786178482909330639960619820849883248375112241831902072323692327096924159]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 186351370281862496449340356168497122489700735816736660817660831266438814002274967907586634443332333806658266057958771817299516397646284961790832440489597330176834649293234080945110930084920334343371378207680535802308564247405524062885648098937573350713419672609155896831946688060219464700293948069306658658402508121640343481794020409917541692307510953235760111647751283408664637232134455575277035980313865274010520630393579887723988972089651755348596750645021248604431967692007339902388437679520802862926063858930936028980538178555039878478910517668585738315340248737537894292745918130927662181297085686896759710660385134707558122546326974153964833787723481849076362933420167556679212858849926459904931667133045843270997535047176669279709036360843827827700212510178986988314986111902794049157518696762095005139357978872458288318480462433326883852052398155279281580235885357385116976329661286138629517426516287746288357401185013168888496008662785911174348133277202032451900434103638099882621788437854110446797487262417952933157712735486044797602518608440938121930601409882262774896586902658290949945358257976880915654438737165162010005412425363000918138491771666868177769514430150619450435096716092067486979003026505431521020367239551868716691510483008956627260196137659969250572820870448710050361167237389279863067474876800747792279648887522898468773467021270511782750694579966862832556946432203412333376434642513413274066047282541616568616914222634672611633471970161352750834204273981930839265489690311102328547010475837972367323678859694522154253958338650031152021598749317820002523518263521183848318233854382620798408143718854240162033090740241828313123347992150176224192944522463775277476601174360040484800514550429518511490274542843245068297255060193324586315047092961674464263205047336645623019214953180244527874736923591718104713735902234744902644501526228943999415015027945363996049790677694765934494364617411813561017607527112119875740693658076700081663709403817667201028481376683145773528267230110024484432470698790198396372796161860612712969418415694371246508316287489091400737026256519663447856292387703749652945415515144039958661080853726741461576299364806695152465712029677604027230052674515335893994474746598566764198240291172766970505717496438479925716420781324334222873160592322503766014505384900452070979724927226953337685434327916795163000357528331614737320143650103863006222858734372229126793461359530933731984544846610520684604693870431732228689758245220222500825317278258997755182618844860657166435775500968288931038137346929977086448891257826636931076774742605840011458459240675282608536524502332653131042943547884457950429404107703716344418146461808656221000451824524539283252105695026325207092225111447299510851969417224908415769690820422113120916802483001284917673)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [116206206350159166226950022610335652865196403343973032928698672348997521375011613367705933518270380415,14185327923603413912762193673946862467503504388100861490745198482374710882926236902456165048367548,63885037550868626180566402132046858726007660597906573961011870981844670857330267533784282841542041899146049337789,38332820851612461275094556524914715135420168672591513597989698831373107515211030596622737201321235865100311706046,4679299420362849268594807480197408851838194244762580000424429860255050312215319890359724318488991812166990271,573444380992454982623604601740143579601134453432129123312195293998068328680660540408880283830710660348352,7780118508980847329253035846462030435215388783029600459022488004273234694979246487276733528885851379613153729,4697656369090191217652071331362988334420822588866110468439542898594681034984826304924831695317226768910367170,4679299420362849268592320681764155909658321648633048603860935748425163936924080174087785074035482200379603395,4679299420362849252296032871095690580190317483227786757992319728971254762498244360819828728592687240134638020,38332820851612461074809101279954951669745312989150958330657606113897339848280211415205171338124304517166635530693,4679299420362849240073817013088768632948185347247823961611333490190605713584168822361756437434210043232893382,367550689291269701597603572995133192647,38332820851610000250857503037189335631608039409280945556174899108180796597949753054384302799804237310764418972104,4679299420362882618945822735457961428606902438138267398080854479278526343892635277708911438577217292867221961,271179956122050645967460099148338706890,157122042436476214427799390807136096295095394286027,1219704935986625189701352665961860036344269,4679299420362849231924180105939435053047102709233673686608453215661733610498853479689458041499868889312508406,44999169772788395095148716619194058219743772767002187923208703]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 43086336585290515221569653259332626076948004738456454315994995490120651123504513675855876687377978151992342163533059411062313613581546275747404169839243564124335685967305900199837843376413502327920282840602643030921941799408485588367683518839634334471263016311557558099820620187196476961900304882155585932708623067714449493650905307108890815577867686268390545703584319205171595498501943797847245702453906886456464384324567494905338164816102310115742483270946057758356369346568512846634594942287816860901864704980100959125216405649604329066971578231804345654401820529188554196702688367079562279730288755130972423428515634070811849206554675463807186624660786870521025917919923544970801833823891032768697353394971983378877567189594202656628268622778990648859049495398824403544328196345934907177748245290238905977312635840364208325837422747020091534944077866445627885827893836042184049810827315018571228859569077168811651623580590040502735702804569941465758192511728470930392059367916850451655055131042273807743649136741682303888114279029779824458545919595737075819897221470308424075992923319941923599601768484592271506752362303093224191996018461861378933871404520609427861485493606064060518453727511560182051114853185912843456733532540091918907001824126627204774842917331897214351292899259038469220841113366987085539366407491623828264779694717223487253422560283257737181896984802896515321880886966379516777715844820918831407919610467476077661511405986754573852283992156473526411149106069941479389392762394567979949128733242200568368095905114015634088199430527667262456287416399769280516567050752700029687323130952826733521011156199103651631998079107867209103404673778589377283522046415226869758425886898712185616599220791762367496208096727302786693831681378713728022420769860741017841395341301053164324736830289782927868093547041580979018616689415879734262304256636695936272871619618466408264693341979340593201847561269272386036438601572058857149911144535187310133449275340952909082524637001863471667833182674273855952469094348659286832728095183764148601844327348698992186904224921086786892100213211870989243637124873919733389078895958876618385254232627228127401670884294969112685921136836879777443742769623683952357963706829379903213291451271503807865495079542422229553368483552729030433782845769239928191990616413331014176306301709887024216900589432614441584284793021047324311118055144277908971317378772086417781622814410877017634304247106988895683363146207430608429244124393895061887084603064516555190687047166469716812207621156632693565703679922782349488995613815352156481442695095106311807626500838458749659390550938893023833558511791125905460153143673955443245510617269675162677788083141471968204546474839437584593786719231178823216901517600625563649037855854582655647535095013786680268621311477023101)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [30830530399284352993549892046993964,2107401603209522657898852925607175453047837193570773010394517937991425176676549157156963843907990610832187366648273380069084493888172,35038538817944442987634955221298154024174557218799018181573117342470927581776027786251660474957692871731712055273820026059437,281811183563557262187635827373723892398,8511596061657441118815620442297065829030147149467783722060091595910394296719301838351142874102453,571203542524704830630119646114677206051701531476915290463599230070268526493862828980124121086400267401968,3712417671724603535100489687363627360437183398676407646388245467107421567948998915231817531604310353568018961475464969009,4337686864567520674248200211894395391167461428974710747008863274402380886332361590634997182595971443733817957718505405235,69726994937097757645189348789073798541272794587628963729688516541213214750119766402013461299303922489,571203542524761874104784257108523102909825051268023011394216441547765909722834693715558534485359223487384,4679299420362582233544687927863689895420138703766601296176895881656127648666713707714969666019831063781686169,4660468099328384254674424335046341047767738606096831660157483876787243423352480663462355362544996649605059888599328209823,949721497678326089997254875230150073214937262083499570351240240277933857619292037900320048937378999548847,8791621399663609849514560166679558279907865690817518078791169537666631991872792822692344239065860211419743140005759651959327192837326889062697647027,3950200102900279236777383995129887369795497383144041237620890378729954063916579766,69726994937097757645137470313046674064801343252815714915714361832908942931023760428388421653279914935,69726994937097757645137470313046674064801343252815714915714361832908942931023760428388421653279914936,571203542524704830631151688963672124620650533883970360808127303154045321383132799838731744657901040548794,4679299420362381972513485645952473822408535740917071703360532226080207839178366208697710785919472173286800316,37684467386427219999020069931700815852215591438526535674314536829725294353971513198674354630469541413890541085210476189694919,69726994937097757645189348789073798541272794587628963729064084773325281188977386846491753500683385802,571203542524704830629391145280092557650106733663640027784897314616616805844503130341929974413491496401883,4679299420362381972515972262134518232269674362172539107613878801339335765836981103254211746248127331862428657,4679299420362381972515972262134518232269674358881128209354694512382229392202303733611810208821903931113323519]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 951958625093745466733901027050195210677592822353024232410266807360492055878282060967653642330421817042977539689180835689039049005848122808203109577713203261177502234880077544230355028658851315131368779242090790010965295250816329280159701506148183822671962581803921092975098046961116079174152984209600834303992800306277701468155642572971284531179500853680494561445487927389426397626834393948888662094863475444768908808620720688504653205373061431716622991376755069673427597799387293887341368202693378914282544819706616892000043334940676430921007037355031822009468729684934175647070292115538747193095006736255162003271348625231146808888850919397079899972014129717775451250933544175556921426154724484108797765829809310447612724562232457766421120284076472054790701175915472052575903597948916852161630958491562184389036270758771531117644315949593980633410852022749199606529917297548982326742993525027969475143553918085310858571838400408890043787039763636744400337818324013836691025787242178943435950462891203216126444600655465641933905258633448813804040147077918503423751786797723932644831484134485135448073248518042732961070857609256059878045518617922538409117713027701024018758737806583251540664734495499560468503040728353659858018369189335758953245916488149096830185486587521109415923692292154758121064069523098999881521676723066394811591675895359280202855914227151759135771813635094802992543264435223596035773390562134391203056913766021275546242448060582578144098364260534911570577708431702740155689449925063542116998729972187192147567928091257510301975734844291050304543495492007045383379366940456686883103801418011229998665692988656768392071223775436950297269817341379320076709160196116955670580160793663661950776180424419161696656650333272273915263540188810884622155923854808874199362323575705284736758301194306893789043390873210998051961885532734012062587980851757395765742389133394360422695982708189660374994197503868800998534447834669889083385569833342580286891650030100043923154239012936283484910177425724842118161600291261794026315214415329303888597362862032702178049469916044019022053183920469200017689280740013581622302193278909609563320820932226801993962013040981090153927180539732991603882717139485015605548913207600997890467012616941759028196168597999905103354728801499593225129129009509852490910523816017991660415700609141632094882362233431829230584953105892588494486560343160509359932596449817065228574246802533912826178670625806409373447090615267741004235506307580141529442705928346416173431021722424862085658043870000966087225861214393349274431964805682136582714767113787759152370234430299102114149292581688411414050276826049416642871210020518750452302219202304613780365165878674776137067862190424443990782658409033454620754111702091026874107059212166051111709718867363010184730697094204615000894099263851341)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [8511596061657441118797527928353735173495214183060176236458018160806189888181850930005922587720864,482184602079651576656630825921912335052504252505580805131483789408811725470881,271179793743931572982700201177596574884,69726994937104720352950390302363255325113615664832351199211086694313213033483677674169609609866755237,69726994937104720717223060481328578186967921453739605551686010190427835441695585729965423535203663014,18824324462786328815595410224692393,571203542524761869131369389846678378068066238681765846712007029966911310368812178007559745714193176837429,11061850263632736768255539176039576789264547129,2572472061267279863741897101473723125145867192343528165077983590415721260009726494577256543436545126114315321312970652987,1414231471746134453277565838674459468744655737605103319931195715593300085800276094121600173654425804300976369734959193468382675582271,1924952130319427766747354003742892067644437828999854256992774510372270087126961109940267257288628532436589026354345422268609869439106301266606901905662308374766389651684736,38332820851612460907922867511873130308134032041221646883278225650339261880164273430217498444100167127279878651300,316485695085644773634523963670795382092172166455880304715446572329789546442238343296208256348209983646238352791944653,238974296841674640561721017824755940882221740411106262875613269101353028048016655723476003072040344540679407468754167019822235120,390703673088513173890946945804434368846053144552609148724827040078017528692870360594194976276157792164041455531819240143391799768589725576188678812887266956634788838911]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 12250954039394477605666639787779377161756779104566913591477429362245627862642902176775211741806026418985091237727334009442686627617307958378476997448068637917168957692589686951652573293448678929756616048434798393833016007680080381446129355508717872191855054411306962651788892730660750001706043715490385502596627451642290731640816592130572157301094854467392355864636785727762842763385465378301828696205604771063977472967512052333232067244543001955522123292714893940838123603149540565962741591989958032107743188310241236880305412872607862813412477152515540557310640693026688964678057172360420847393223121515861828850971001562372147317297359653725928372871269623622362336533806742609138689370439820668923903152790887968558930130179356115610763939484947858208744939604263034961251381041083361551657520083148235174028367681718751366702830791580370843392085530194948020251038222848052070700520071299900766301558725426102661358708282465745560963531998979575651645069448265317701616197750786809506488374107022837911081584261107858030345215627612533283483038730655529795208969657312629437682093617796506557018649207514166892812750039030170206569153395008592141162251713135886410342835170526186035348989173372221955868929584990388485159052444262449501929776297642021170891165709932753292247859572094962015615729598832030941840466192408003121206110206853924122827507562673033039135374115636436735912644338522026700441807317910138510433386554120619726550918380757228665364977133889190721631294685760969431046603151482773703704558173215255602238976046315357537630061375126655414091003711494500393628060073863278525024162357217395596821996513119081140010877780114092075937164594507600023581375277045832207176895547402679807053218318244829968608146599858890334629562153209989725737659260787271155619405709622862954928468330839276323418762737230717365486877995142895932529881057762466883559531154361915714484546113139772591430543068137042536401223844191542142116846122726555701669868264133561662782178953333687697984022472904812851173873550935869616166987154982181507380681391145784450652703768643675121553127873716210286276819349381001193937028734649915665984399916391142548266979759820563749581859460744438321293468329576667267504000132349517100721872037460025730898494754869962094460540690060610633450253019876710133252972004625275452857979428587639216780470082607193569204405858998816901877229958472036706082306122514760964513936275879608867022155888678948039195495602855130897168192308978016725654088266877392945671857530612166806225175514626221882808613641584165433005898055539458250164592542145478028457786263498761427987249469735955036153112980117659300659308588384697031474656447463718903710785060902600006846497170399665463490136670127779443426705648484144319448219872066938618571990240946426261203572930323212016611268)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [571203542524761871618168075060494517830080343311008756173132980608965292485276908745338362590298990821024,8511596061657441118821048196480065025690627039390065967740713626441398127752365751757529942179632,8511596061657441118791195106573080327363509380747196773409905439006928423018820358902042853490568,203420686194646154723532148487883572736157134238936595657119944947806036047759916998868875,7798466497908767844307422135259623595008182412799539111686789832622272467248875709766379977506893756356476846,8511596061657441118791195106573080327363509380747196193579627947160988572046673607346097636884417,2297891169773721772634578993091,689911107585700794609337411763869911460008085942859685712925707181621220063096554679979886468616385839044,3644632099623214617723770683333,34401264526974030852446775298768838,5651751793342060909439692077169622314680386240043906545360287393231884612167906565571509139793089603397861319,285799435537611493009426565084386639818,1073195971638624249208320332846625766590315635265837032811812771405995711677121194011248575765617538381437885660352874700481168602806078203346893,314022468416389122055024664877669944549323336560661585326154983535969935011516675660628046110975373068947053529808848,58860425058551217853592630117376326954706889361457262167926129127101415377,28640000446691407926737212919955411,159517501897453104243448244094044127188,115652978036546043110940516345319964629,15578128661938108499887153810423767,69726994937097757645137470313598840745654086614361185181260638017845966235957262356500559742560747498,11061850263632736768255537552654040708786077675,4679299420362849231924180166447745585402413649705979440764519977801484717536087141684422078967239577134284789,141801875491958602450792739940184552894685492249209435264399661521121641603890739429841272051628176865608258424603744463575515595078585401343]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1030006649345258251653504319942358572690936097997843503307814323925806018540447788162427673879671141033215756021117616309673495598652226902024174461660065428274040750977224729091328177184295505035985716990694852039069166728382521938079717798052788566671787931611320536309238998587078001407139161861904516462617189936647127013727967209455095553099252634468915859075546214531631802565954122770613941273122773622189252707651079242075616915963398354375667318058787115754305320338038556483654723443467532575395170701114160218165074837070023950358057758118008801584788242012831401176466564939323223418436148893654656500162422981407334746474341668149172488884209760890520307377974573778681654423816485634944059320653863015127256466533622953347105073442565405461138597311524046807257352115694775340177139642295556193522526565338168939238188363476120833441148732940838722716250337790362666951474116242532236253017336942173318686906324897634390910267674645130186283143812469380480229069419427825432860625050750727504248528235986010644865734686911512601191196124071205195367447244302769170570049971117773222576751950737993538043714051241944803911418950433207168145791980077203105532143270201702521539403206676018564168872956279733178474590947125387198347660235913673845193126357359884071364140248925304890431922037173282845856818685430787527777277326014907725362929699915281251802684036199349229830652990863612864850860503385391601571716015387938029031569680692016663425140458163417531468674664885937998921790608639871592972816917934650316987356426346436017703642788236353371209707071601320517548582475793142284140120550650422823842855056115102033462127501202239076165203810055997262245222154790533582431623923223205222163220686539767681093605224611141249281471257942078436544729878817608158771198693740861949644661289204971940132333034632985200419548973290734258272610031370901322967019112107866188148824023044214225033941537836664205394023234227449895884366149075548677584001796867594698828648093425179181223012732808817991300598432886530214982329715361093640717272082449510772494482929551022766427114897736919994820076736848412625371611075554149267487431664786219541381988302624097257328793086246032751521584625293847528143536528016069969067161993503741847354311396853020169409591753200514716718482992241681849179159693070732650172972467961001658206388802325144746152139405918846346236314117351859010343991412196178276367324449205855451374151304686829247313038792487670021670112169337136465566709539252457180086317268243854237919817281863430349250833664949289854663324718367837325411749509527676588118807285181182830582544559692737140636558370083440794979781887070140163560205218028649241455336805506779388367291546336138270808440009128791884968895923282824542040263322367017565092982210212450691000039210826460264426963134803890990102587415523536210408524664988997002237093665053348249389949257756722671250871948)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [126832664931676404458153174915508632769636949609923306011850058236614340094111732476264935]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 488 s24 16384 (Replay.Compact.unpack 488 16384 118015187824091767093241935980306745843436087023136571715669403067811947585973979025296456738805816327991553716260139561261009928471293794589051345696919525555546070462210390245372271798974542056125881607603105577628547721464799498128075191870716465783228583344202533109146619617276382565222387490862570869088542004993947911938642440698766941788111029866617030990950108026270322989154499740216778338402798865252672498551105343091199349279899613200061708586838601059312487549265430437650347112668491060772118670178511335831751667801009082384434928580550198293093781358652313785968448653508132949480746431619198486448942356105703279193616650744045066641788445037158644905226002067108952535018355685682234446554405931575999717360127935589805081069210148716906586807461171629593003991576817580193114378785513661759141570932347603663996658136223952394893058443538469302901044731578640719707279734270282500374184936386970991418292241178530559003255689274366352520389320671889534798327500058536997086431586433305396068400480447954953840945539146778518788331593841468163435901082302184019626867334492265767936778778583340998165400748980295529984131957288864199231375689073118523883680622950203734376730737016241838762646216488828785105248690458966650218762941053943662918428650066325315012598415406290412558699120146544463345490712269205201900296126132616568554374734716747818487411709657387608900141842226050317946032364309427011739093246870441115936569915710192887788676226485114449709314684703511075434069654851174351105926453790976139509935517034580689245630443727981417224264063877316400239316093768026346371345513187207171684943087753136637719363490998134301953619847432111598825350961717905495448563950611059598839565276406764394924035185508050560819614915992469072500587673290797632037772497721325495893717632294850535568211841588658713482814654081792804730157731889016167781392648826782697805990591388176205906863148084739522242857362852059347924345309323931862668925669997454782660680640360692545927893828562558207498281232115226291955508578919923561082505355097718583406751766125565620945378531341454711907521670358306825687666140458327408525765076434570849037440210728740140483476928786709264537632023438713427262275179115235183121514700206866689056916398389093889788778823487166972514755357737197442016649331360632788369440041335836450761559597592381031693230596641477648081585126136651605712093692833233790979951112307514554837394305491831928256442951391699821705583888106074982505950344885997519768288260615550580633137839053636036984551060767030742820167024743972151728159117268153764468600060133038951391280862485202051521021305020700011561610524293552908403011074987594193477017349776850749036045108161982084019499492730182759751923337970435291800253859648446097406133343745297067040329)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61966860498547015211501180819026115208943516246053879254038835532393441722376 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))) 16871
  rw [show get s25 16871 = 61966860498547015211501180819026115208943516246053879254038835532393441722376 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61966860498547015211501180819026115208943516246053879254038835532393441722376)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61966860498547015211501180819026115208943516246053879254038835532393441722376 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61966860498547015211501180819026115208943516246053879254038835532393441722376 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=77 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b38,b48,b49,b60,b61,b62,b65,b76,b77,b84,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = true := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b38 b48 b49 b60 b61 b62 b65 b76 b77 b84 b86 b112 b113 b124 b125 b127
