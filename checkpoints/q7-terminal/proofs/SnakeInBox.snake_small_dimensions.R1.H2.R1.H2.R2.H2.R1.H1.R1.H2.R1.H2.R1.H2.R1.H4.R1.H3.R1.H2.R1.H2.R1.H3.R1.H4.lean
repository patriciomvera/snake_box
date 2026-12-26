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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545476112387))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (leaf 39033669476355)))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 40133852209157) (leaf 40133852274697))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 653673446877058986332691415044) (.fork (leaf 4227337) (leaf 4342025))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43433863553039))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 4210959))) (.fork (.fork (leaf 4260111) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))) (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 51129505521691) (leaf 18144022454287)) (.fork (leaf 34636831121435) (leaf 52229017165851))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 53328528793625))) (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 53328528777241)))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 54428308889603))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 727958917284696616160911966214) (leaf 4210983)))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)) (.fork (leaf 4292907) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95111849844781))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4309293)) (.fork (leaf 4358445) (leaf 4374829))) (.fork (.fork (leaf 61026049810447) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (.fork (leaf 4358447) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 63225610018867))) (.fork (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 66528305684533))) (.fork (.fork (leaf 4243765) (leaf 4374837)) (.fork (leaf 35738356228151) (leaf 66528439902263)))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 66524816023607)) (.fork (leaf 66524279136281) (leaf 66524816023605))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 772530197463219540782976663576) (leaf 70926620696633))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 12, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276537) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 35738222026797) (leaf 68723570860077)) (.fork (leaf 35738221977645) (leaf 35738221912093)))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 787387293610796814962434359326))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4211007) (leaf 4358463))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4374849))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 51132995575877) (leaf 4342085))) (.fork (.fork (leaf 4391237) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 47833655336967))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 807196751205662006868798095366) (.fork (leaf 48934106505287) (leaf 4211015))) (.fork (.fork (leaf 48933166948361) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 66527500640329) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4342089) (leaf 4391241))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (leaf 4391243)))) (.fork (.fork (.fork (leaf 51132458688581) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (leaf 4227405))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))) (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 52232104534087) (leaf 43435743043599)))) (.fork (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61028197556239) (leaf 61029271330831))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 53332689952847)) (.fork (leaf 62129856716879) (leaf 4211023))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (.fork (leaf 44535523155985) (leaf 53331750412361)) (.fork (leaf 62128917192783) (leaf 53331750412305)))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 53331750395977)) (.fork (leaf 62127843418185) (leaf 44535388905489))) (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (leaf 62128917192777))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750363153) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4342101)) (.fork (leaf 53332690018391) (leaf 53332287348821)))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 66526426882121) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526963769417))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 67626206978075) (leaf 52232909840411)))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 53332555817037))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605901)) (.fork (leaf 53332555767885) (leaf 68725987057749))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556749) (leaf 68725718491165)) (.fork (leaf 70926889394269) (leaf 53332690001999)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150))) (.fork (.fork (leaf 4325727) (leaf 4342111)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 57731139264581)) (.fork (leaf 881482221023039860632889884708) (leaf 4391269)))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 65428391780451) (leaf 56631493189671))) (.fork (.fork (leaf 66528037642343) (leaf 66527500755017)) (.fork (leaf 66528037642341) (leaf 62129454227529))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 891386950115555052973120356392))) (.fork (.fork (leaf 70926621089897) (leaf 4276585)) (.fork (leaf 67627415068771) (leaf 61030076801099)))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 68726792478765) (leaf 59930564993069))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 906244044492244896076461097006) (leaf 70927023743087))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260207) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (leaf 67627817787491))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415221) (leaf 68727597867109)))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (leaf 66528440377399))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558))) (.fork (.fork (leaf 4211063) (leaf 66528306077785)) (.fork (leaf 66528306077753) (leaf 66528305946681)))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (leaf 69827377979483)))) (.fork (.fork (.fork (leaf 69827377979451) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 137997098901619))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901563) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4358525) (leaf 4391293))) (.fork (.fork (leaf 69827243663455) (leaf 4235779)) (.fork (leaf 70927023841393) (leaf 70927023841377))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023743073) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523)))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4505989) (leaf 4538757))) (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (leaf 91819355463811))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 4505991) (leaf 110510650499207)))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 128106594902153))) (.fork (.fork (leaf 85221748859011) (leaf 95117487743109)) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516071190661) (leaf 117108257235077))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 119311307055253) (leaf 134704470073493))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)))) (.fork (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 4407703) (leaf 4456855))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224359954776731096469012504))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 4424089) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 88521357615247) (leaf 87421577519247))) (.fork (.fork (leaf 105014032031887) (leaf 106113677910169)) (.fork (leaf 106113677893785) (leaf 106113677861009))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 101717107876007) (leaf 4456871)) (.fork (leaf 128105521160359) (leaf 1049843277800734667185862017064))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 130303739125805))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 130303739076653) (leaf 130304812884013)))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 105015105871919)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)) (.fork (leaf 4407727) (leaf 4489647))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 132503030849709))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 4440501))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 100617327796375) (leaf 135801968320663))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 4407735)))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 106115288719529))) (.fork (.fork (leaf 106115288719513) (leaf 101717107875993)) (.fork (leaf 106115288703145) (leaf 106115288703129))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101716973658265) (.fork (leaf 106115288604825) (leaf 106115557187757))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139100905971885) (leaf 140200686117051)))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 140200686117047)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 140200551833775) (leaf 141304358510783)) (.fork (leaf 141300197744829) (leaf 1109271653573446052925511303232))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4571585) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 117111478853765) (leaf 119311307448517))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (.fork (leaf 118210990497927) (leaf 119311441666247)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 132506789224649) (leaf 4424137)) (.fork (leaf 4473289) (leaf 4538825))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 132505178595529) (leaf 132505178595473)))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 1148880900271092483464258256976)) (.fork (leaf 1148876064014398190837610709072) (leaf 4506065))) (.fork (.fork (leaf 119311441764553) (leaf 119311441764505)) (.fork (leaf 119311441666201) (leaf 119311307448473))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 4473305) (leaf 4563499))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425509))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643239)) (.fork (leaf 132506789404841) (leaf 132506789388457))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 132507057873069) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 140203907735787)) (.fork (leaf 140203907735783) (leaf 140203907735759)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773452463)) (.fork (leaf 141304358904047) (leaf 141303419363565))) (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 141303419347153) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4489713)))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4588017) (leaf 134706483716275))) (.fork (.fork (leaf 138005287166179) (leaf 134706483601589)) (.fork (leaf 134705544077493) (leaf 140204310323415))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310192311) (.fork (leaf 4497955) (leaf 140204713140347))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791547)) (.fork (leaf 140204578660475) (leaf 140204578398331)))) (.fork (.fork (.fork (leaf 141304359002363) (leaf 4465183)) (.fork (leaf 140204578824383) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 141304358904001) (leaf 1089541))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [125, 126, 127, 128] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (leaf 1368103)))) (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1777753) (leaf 1794139)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (leaf 2023543))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 137998441078801) (leaf 138000991215671)) (.fork (leaf 1204235) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12885426187) (leaf 13422362635))) (.fork (.fork (leaf 16107044875) (leaf 1204259)) (.fork (leaf 11678146606) (leaf 12080799796))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 1204291))) (.fork (.fork (leaf 13422977096) (leaf 14228283476)) (.fork (leaf 16107331696) (leaf 11678277678)))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12885426211)) (.fork (leaf 13422362659) (leaf 16107044899))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 13087653934))))) :=
  ⟨⟨⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 131953073193006))) (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 131953475846196))) (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496))))) :=
  ⟨⟨⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131954281152576) (.fork (leaf 113263120072776) (leaf 131954818023496))) (.fork (.fork (leaf 131955220676686) (leaf 131955623329876)) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2891787) (leaf 3022859))))) :=
  ⟨⟨⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3350667))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3530891) (leaf 3678219)))) (.fork (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 4071435) (leaf 4071563))) (.fork (.fork (leaf 2236563) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3088531))))) :=
  ⟨⟨⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121299) (.fork (leaf 3350675) (leaf 3481747))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 4071571) (leaf 2236451)))) (.fork (.fork (.fork (leaf 2236579) (leaf 2465827)) (.fork (leaf 2482211) (leaf 2531363))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331))))) :=
  ⟨⟨⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2727971) (.fork (leaf 2891811) (leaf 3022883))) (.fork (.fork (leaf 3088419) (leaf 3121187)) (.fork (leaf 3350691) (leaf 3481635)))) (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3678243) (leaf 3678371))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 21543370798) (leaf 22080241710))))) :=
  ⟨⟨⟨(endpointC h 16 0 37 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩,⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 25301467182))) (.fork (.fork (leaf 25569902638) (leaf 27448950830)) (.fork (leaf 28522692654) (leaf 29327999022)))) (.fork (.fork (.fork (leaf 30133305390) (leaf 18322194484)) (.fork (leaf 21543419956) (leaf 22080290868))) (.fork (.fork (leaf 22348726324) (leaf 23690903604)) (.fork (leaf 24764645428) (leaf 25569951796))))) :=
  ⟨⟨⟨(endpointC h 22 0 47 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27448999988) (.fork (leaf 28522741812) (leaf 28925394996))) (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 31072878644) (leaf 33354580020)))) (.fork (.fork (.fork (leaf 18322210870) (leaf 21543436342)) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (.fork (leaf 25569968182) (leaf 28522758198)) (.fork (leaf 30133370934) (leaf 30670241846))))) :=
  ⟨⟨⟨(endpointC h 25 0 11 1 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩,⟨(endpointC h 25 0 38 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354596406) (.fork (leaf 18322292800) (leaf 21543518272))) (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 23691001920) (leaf 24764743744)))) (.fork (.fork (.fork (leaf 25301614656) (leaf 25570050112)) (.fork (leaf 27449098304) (leaf 28522840128))) (.fork (.fork (leaf 30133452864) (leaf 33354678336)) (.fork (leaf 2236483) (leaf 2236611))))) :=
  ⟨⟨⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩,⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2482243) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (leaf 2891843)))) (.fork (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3121219) (leaf 3350723))) (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3678275) (leaf 3678403))))) :=
  ⟨⟨⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3743939) (.fork (leaf 4071619) (leaf 18322358344))) (.fork (.fork (leaf 20201406536) (leaf 20738277448)) (.fork (leaf 21543583816) (leaf 22080454728)))) (.fork (.fork (.fork (leaf 22348890184) (leaf 23691067464)) (.fork (leaf 24764809288) (leaf 25301680200))) (.fork (.fork (leaf 25570115656) (leaf 28522905672)) (.fork (leaf 30133518408) (leaf 33354743880))))) :=
  ⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 21 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543632974) (.fork (leaf 23691116622) (leaf 24764858446))) (.fork (.fork (leaf 25570164814) (leaf 28522954830)) (.fork (leaf 30133567566) (leaf 18322456660)))) (.fork (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 23691165780) (leaf 24764907604))) (.fork (.fork (leaf 28523003988) (leaf 30133616724)) (.fork (leaf 33354842196) (leaf 18322473046))))) :=
  ⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩,⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 28523020374))) (.fork (.fork (leaf 30133633110) (leaf 33354858582)) (.fork (leaf 18322686064) (leaf 21543911536)))) (.fork (.fork (.fork (leaf 22080782448) (leaf 22349217904)) (.fork (leaf 23691395184) (leaf 25302007920))) (.fork (.fork (leaf 25570443376) (leaf 29328539760)) (.fork (leaf 30133846128) (leaf 33355071600))))) :=
  ⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩,⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (leaf 39033669476355)))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 40133852209157) (leaf 40133852274697)))))) (.fork (.fork (.fork (.fork (leaf 653673446877058986332691415044) (.fork (leaf 4227337) (leaf 4342025))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 4210959))) (.fork (.fork (leaf 4260111) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))) (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 51129505521691) (leaf 18144022454287)) (.fork (leaf 34636831121435) (leaf 52229017165851))))) (.fork (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 53328528793625))) (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 53328528777241)))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 727958917284696616160911966214) (leaf 4210983)))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)) (.fork (leaf 4292907) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95111849844781))))) (.fork (.fork (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4309293)) (.fork (leaf 4358445) (leaf 4374829))) (.fork (.fork (leaf 61026049810447) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (.fork (leaf 4358447) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 63225610018867))) (.fork (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 66528305684533))) (.fork (.fork (leaf 4243765) (leaf 4374837)) (.fork (leaf 35738356228151) (leaf 66528439902263)))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 66524816023607)) (.fork (leaf 66524279136281) (leaf 66524816023605))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 772530197463219540782976663576) (leaf 70926620696633)))))) (.fork (.fork (.fork (.fork (leaf 4276537) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 35738222026797) (leaf 68723570860077)) (.fork (leaf 35738221977645) (leaf 35738221912093)))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 787387293610796814962434359326))))) (.fork (.fork (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4211007) (leaf 4358463))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4374849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 51132995575877) (leaf 4342085))) (.fork (.fork (leaf 4391237) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 807196751205662006868798095366) (.fork (leaf 48934106505287) (leaf 4211015))) (.fork (.fork (leaf 48933166948361) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 66527500640329) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4342089) (leaf 4391241)))))) (.fork (.fork (.fork (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (leaf 4391243)))) (.fork (.fork (.fork (leaf 51132458688581) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))) (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 52232104534087) (leaf 43435743043599)))) (.fork (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61028197556239) (leaf 61029271330831))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 53332689952847)) (.fork (leaf 62129856716879) (leaf 4211023))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (.fork (leaf 44535523155985) (leaf 53331750412361)) (.fork (leaf 62128917192783) (leaf 53331750412305)))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 53331750395977)) (.fork (leaf 62127843418185) (leaf 44535388905489))) (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 53331750363153) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4342101)) (.fork (leaf 53332690018391) (leaf 53332287348821)))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 66526426882121) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526963769417)))))) (.fork (.fork (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 67626206978075) (leaf 52232909840411)))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 53332555817037))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605901)) (.fork (leaf 53332555767885) (leaf 68725987057749))))) (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556749) (leaf 68725718491165)) (.fork (leaf 70926889394269) (leaf 53332690001999)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150))) (.fork (.fork (leaf 4325727) (leaf 4342111)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 57731139264581)) (.fork (leaf 881482221023039860632889884708) (leaf 4391269)))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 65428391780451) (leaf 56631493189671))) (.fork (.fork (leaf 66528037642343) (leaf 66527500755017)) (.fork (leaf 66528037642341) (leaf 62129454227529)))))) (.fork (.fork (.fork (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 891386950115555052973120356392))) (.fork (.fork (leaf 70926621089897) (leaf 4276585)) (.fork (leaf 67627415068771) (leaf 61030076801099)))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 68726792478765) (leaf 59930564993069))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 906244044492244896076461097006) (leaf 70927023743087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260207) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415221) (leaf 68727597867109)))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (leaf 66528440377399)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558))) (.fork (.fork (leaf 4211063) (leaf 66528306077785)) (.fork (leaf 66528306077753) (leaf 66528305946681)))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (leaf 69827377979483)))) (.fork (.fork (.fork (leaf 69827377979451) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 137997098901619))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997098901563) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4358525) (leaf 4391293))) (.fork (.fork (leaf 69827243663455) (leaf 4235779)) (.fork (leaf 70927023841393) (leaf 70927023841377))))) (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023743073) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523)))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4505989) (leaf 4538757))) (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 4505991) (leaf 110510650499207)))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 128106594902153))) (.fork (.fork (leaf 85221748859011) (leaf 95117487743109)) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 119311307055253) (leaf 134704470073493))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)))) (.fork (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 4407703) (leaf 4456855))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224359954776731096469012504)))))) (.fork (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 4424089) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 88521357615247) (leaf 87421577519247))) (.fork (.fork (leaf 105014032031887) (leaf 106113677910169)) (.fork (leaf 106113677893785) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 101717107876007) (leaf 4456871)) (.fork (leaf 128105521160359) (leaf 1049843277800734667185862017064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 130303739076653) (leaf 130304812884013)))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 105015105871919)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)) (.fork (leaf 4407727) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 132503030849709))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 100617327796375) (leaf 135801968320663))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 4407735)))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 106115288719529))) (.fork (.fork (leaf 106115288719513) (leaf 101717107875993)) (.fork (leaf 106115288703145) (leaf 106115288703129)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973658265) (.fork (leaf 106115288604825) (leaf 106115557187757))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139100905971885) (leaf 140200686117051)))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 140200686117047)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 140200551833775) (leaf 141304358510783)) (.fork (leaf 141300197744829) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4571585) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 117111478853765) (leaf 119311307448517)))))) (.fork (.fork (.fork (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (.fork (leaf 118210990497927) (leaf 119311441666247)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 132506789224649) (leaf 4424137)) (.fork (leaf 4473289) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 132505178595529) (leaf 132505178595473)))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 1148880900271092483464258256976)) (.fork (leaf 1148876064014398190837610709072) (leaf 4506065))) (.fork (.fork (leaf 119311441764553) (leaf 119311441764505)) (.fork (leaf 119311441666201) (leaf 119311307448473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 4473305) (leaf 4563499))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425509))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643239)) (.fork (leaf 132506789404841) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 132507057873069) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 140203907735787)) (.fork (leaf 140203907735783) (leaf 140203907735759)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773452463)) (.fork (leaf 141304358904047) (leaf 141303419363565))) (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 141303419347153) (leaf 1228113899115946189564484649072)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4489713)))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4588017) (leaf 134706483716275))) (.fork (.fork (leaf 138005287166179) (leaf 134706483601589)) (.fork (leaf 134705544077493) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310192311) (.fork (leaf 4497955) (leaf 140204713140347))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791547)) (.fork (leaf 140204578660475) (leaf 140204578398331)))) (.fork (.fork (.fork (leaf 141304359002363) (leaf 4465183)) (.fork (leaf 140204578824383) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 141304358904001) (leaf 1089541))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (leaf 1368103)))) (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1777753) (leaf 1794139)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 137998441078801) (leaf 138000991215671)) (.fork (leaf 1204235) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12885426187) (leaf 13422362635))) (.fork (.fork (leaf 16107044875) (leaf 1204259)) (.fork (leaf 11678146606) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 1204291))) (.fork (.fork (leaf 13422977096) (leaf 14228283476)) (.fork (leaf 16107331696) (leaf 11678277678)))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12885426211)) (.fork (leaf 13422362659) (leaf 16107044899))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 13087653934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 131953073193006))) (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 131953475846196))) (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496))))) (.fork (.fork (.fork (leaf 131954281152576) (.fork (leaf 113263120072776) (leaf 131954818023496))) (.fork (.fork (leaf 131955220676686) (leaf 131955623329876)) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2891787) (leaf 3022859)))))) (.fork (.fork (.fork (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3350667))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3530891) (leaf 3678219)))) (.fork (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 4071435) (leaf 4071563))) (.fork (.fork (leaf 2236563) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3088531))))) (.fork (.fork (.fork (leaf 3121299) (.fork (leaf 3350675) (leaf 3481747))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 4071571) (leaf 2236451)))) (.fork (.fork (.fork (leaf 2236579) (leaf 2465827)) (.fork (leaf 2482211) (leaf 2531363))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2727971) (.fork (leaf 2891811) (leaf 3022883))) (.fork (.fork (leaf 3088419) (leaf 3121187)) (.fork (leaf 3350691) (leaf 3481635)))) (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3678243) (leaf 3678371))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 21543370798) (leaf 22080241710))))) (.fork (.fork (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 25301467182))) (.fork (.fork (leaf 25569902638) (leaf 27448950830)) (.fork (leaf 28522692654) (leaf 29327999022)))) (.fork (.fork (.fork (leaf 30133305390) (leaf 18322194484)) (.fork (leaf 21543419956) (leaf 22080290868))) (.fork (.fork (leaf 22348726324) (leaf 23690903604)) (.fork (leaf 24764645428) (leaf 25569951796)))))) (.fork (.fork (.fork (.fork (leaf 27448999988) (.fork (leaf 28522741812) (leaf 28925394996))) (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 31072878644) (leaf 33354580020)))) (.fork (.fork (.fork (leaf 18322210870) (leaf 21543436342)) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (.fork (leaf 25569968182) (leaf 28522758198)) (.fork (leaf 30133370934) (leaf 30670241846))))) (.fork (.fork (.fork (leaf 33354596406) (.fork (leaf 18322292800) (leaf 21543518272))) (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 23691001920) (leaf 24764743744)))) (.fork (.fork (.fork (leaf 25301614656) (leaf 25570050112)) (.fork (leaf 27449098304) (leaf 28522840128))) (.fork (.fork (leaf 30133452864) (leaf 33354678336)) (.fork (leaf 2236483) (leaf 2236611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2482243) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (leaf 2891843)))) (.fork (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3121219) (leaf 3350723))) (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3678275) (leaf 3678403))))) (.fork (.fork (.fork (leaf 3743939) (.fork (leaf 4071619) (leaf 18322358344))) (.fork (.fork (leaf 20201406536) (leaf 20738277448)) (.fork (leaf 21543583816) (leaf 22080454728)))) (.fork (.fork (.fork (leaf 22348890184) (leaf 23691067464)) (.fork (leaf 24764809288) (leaf 25301680200))) (.fork (.fork (leaf 25570115656) (leaf 28522905672)) (.fork (leaf 30133518408) (leaf 33354743880)))))) (.fork (.fork (.fork (.fork (leaf 21543632974) (.fork (leaf 23691116622) (leaf 24764858446))) (.fork (.fork (leaf 25570164814) (leaf 28522954830)) (.fork (leaf 30133567566) (leaf 18322456660)))) (.fork (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 23691165780) (leaf 24764907604))) (.fork (.fork (leaf 28523003988) (leaf 30133616724)) (.fork (leaf 33354842196) (leaf 18322473046))))) (.fork (.fork (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 28523020374))) (.fork (.fork (leaf 30133633110) (leaf 33354858582)) (.fork (leaf 18322686064) (leaf 21543911536)))) (.fork (.fork (.fork (leaf 22080782448) (leaf 22349217904)) (.fork (leaf 23691395184) (leaf 25302007920))) (.fork (.fork (leaf 25570443376) (leaf 29328539760)) (.fork (leaf 30133846128) (leaf 33355071600)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,35421459800942293979139,43893531317140859200334999466348549,62721974620447916003342,29856974738307892275596510602104848,29856945013238511299420266272559126,26611551472501694385986224773140513,204715715923834479875035254791665913899,252573765106094788093570493781053444141,2795589178279578608743152335584827031729545696354209435699,42512821916204311943080085215842357,180786690887057399296261342489443831863,252573765106100831984798803976665862203,3763488851832612090560235606081,19180040270022906191279623248289334568771031107,29856974738307891843248747082846285,22068687851214777970012097658523732,233962301564917945434038904101108486230,204715716399240931661029344854877540445,43567269502090665129625028923592799,252573765581478272060221599536183152738,233962301535226727747133575536386150503,180786691055414826934773596026428461160,180786691055414826935007800800579948650,180786691055417244786286724495748370540,233962301555033768375663631139632320622,3169205089899514502266808701039,281811994949073091083036218040371122288,34400878286054996355003299541553267,140940972149,145237708918,3644650234838908657026756776055,281815159004971260743622292214492958841,3644650234838908665822849798266,271179793743935201530920368754601496700,24989711405599679413259709092335742,42269670743487100654289191162679424,29856974738307892383682901658996865,2951377208353343733151826251906,139865002116,149533528197,146311647369,281811264772426257750606996552715341963,142013272204,3644632100508856551023087980687,285803329829589708031888176537700602001,42918648374063510722972253082226835,3288099320137791868688260272276,3288099321908733349556975440021,30507200271690417960916900147597463,3268289863133344097525284802712,28337441763843861024922,303083537579696611855188474320744878245,212692057929625910616795628322530791593,233962301564951795799709967101868380331,2206991148294064896001969964121238533673771585601999573172,3169281252668872079474821173493,25962752021863400093065534578921722,249914984595977343288003923809345999100,212692057335377215059369014069516308734,3624840776063483376198047174911,225985960004859882678661500509356691712,34401264525765547754731697400451430,26936109646286007343011323707789671,43162096766047774152942870219264360,244597423605431251298635693903765213558,2341300877964058310528334680080217579884919,220668398865760987745790957904384790905,43242750948432238402841872903016827,180786690857339584946068513693184037244,66265298808847388578201,29858083935000943687662457752916379,271179793743935201531046476141237637535,30830530399284353119650688324735392,3149471794041146863022618120609,7449854708278276962315386690132249856672042991879408240026867626016739621163569740823981319875458164391514530,918365071287836822593862609199361244331335687099958910502908252512746548580680679183892464935932369408419,864611197475569521539026896453911763581450174745412205318972630092611275003388412038615141121902541640100,951961242420503892715113833204968067591810412029484802264897123513629526693472398515362489129499497697701,29856945013239396743135804331037094,29856964834787577866453521574302120,29856945013238511299349896722157993,25962722349988821341376621411570092,244597423605431250413191978365706736047,25962752089563983969351706162401716,271179956122054274810828167504234025398,4912455596463784758257670164920,25962682735907564155164629111148986,29856945013238511299404873109770683,297767761025218770251015761027040022974,2221506200552036980309000792616955120718271,180786691213871151963536491380830638528,36348603640774365979220955191316930,244597423605431251003163465779297948100,25962752089563983807211123655053766,281815158995077412869076037362729095623,42594189297145527381072347183256009,35374632025900666463176820036080075,4912455596463820795857493037516,244587769029903480873579303445681705423,329669314529129430118844100839923421649,29856974723800339286011030179058130,1247607548387974041544349526431115735140251554772537275786870766357419684975195933698745192471347358437843,44542568424457712653901311507501525,40242836263157024156124961383420375,212692057454248473050364196373801210329,41945152189828673927506035142103514,220668399459952862018772237913366630876,1807715528375983369304425462184607456072158,30830976061325863755319076650914273,34400779250852148744550678072136163,1229689590450551607859889988186568180915278390794660079507670853549709350005754646135698172525174501511653,30830530399284353119650679734309351,200727545010068635050768679594824765928,2911758290802529200292499755497,26611551472501694331934218119287274,3704068939758483449699226030571,29856974723799453788243500499112428,2572472061267022985169468928927599724420510820034777111272985917375122757561237332253279200060599942997603889422232818160,220668398984575424452448907742681633265,297767842768886324675532517439380132339,29856945022911245589494672979956212,40242836263157024156072184019194359,1205052398286595761545215221112122111930906310745994050970106857436111908091741280192644784074698080227832,26936099741556029352577140663915003,30831689169190596901003087022821884,249914984625692740376979467476850610685,25962752089563983933327306921513471]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 173584172185090000279272299215674969865397554567630020881051948603896871349880389306271902966794496056632999056967781613994595804756344564811387870125450495274016520082161742337472029700029049752616731691450161741665596051770527401756258836931357033102294319449170395643254204628009198124579662856280075987769139890090197937956607009516624659263407752767709704528476260037378693168523288784563532638831161214830261534450279374849080429356076124643634677259491335794084744960361363215880823731466463736153122812370189676352311752822201071674106104897650367330208843825911350567486733125300766189247668921601051114461166180888409421025202886183224026558715121048484862938848778454435448623295515677466879430845175676368290171834209825257912454806441575508034399785055436115779411218031960017895117869527619624150185391598730387944456489328909417786361426890750877859584848309675375916648243622027265145392124486544564201076488513925022932943797346577155137979316316827880563786198072830582307131400604185720009160091663646132703154666776242444130228633367099103368119582310334930479643704747761153805678483501005142537017650349925058335240093780927943835085766777115537648163622284111603289934553278112979623376061970704980373652200280173819542791315653965692677162830697273750844579016223024734453796178541227346563706485987741419387549043098660281856817479256236282542325392845160679648467231885653671393259836371843977155010303885937006772210974123602216749749263569034383782433735797315086026187773062361562176179455636142575276623673937995944705976180460120599875564703665265424733156832594818306820460405049880028102229507123613603550389282526269515349574729086831804649677270142585965606148982531902243418789927953656606819597996276143785674532570570967522695698383580794768066021185550557439836798869320553785277597565913856017664332647414612318302377453048124483560464254647623705498309863494710777219412764312544414012130188432392485078056031998703974897229341732226809924712080836246499545715017963573193639886173552749869386346368075416019725629345253049418457547350714220095963158901677293503240208297637506362796096558985840747265085164444499345563354993879364614480570859513229512717097082471139581078083101695304059440302736094738664554645706085284860794943040006189752364702421555257199945529665983520508414778238470114536770079907387814526007488426320739499295700117651364565577265241576472468227526218687502199110466372909359109115781255568815613843237660797176550035978497736919846754733216645602012472716853143580701403126569630770729934929430537965665586666534240529073842075014606816643019771118855181395768274892877229594859872029808698066135016370939741539112532111049189033378589878742137585808587833651820838010911527872689501096278852739665007161198532088998479396956726249318362913853290727072022797219734295404704845946036281545753055092656010338438797813750859150178239904437484892279255772629658753286370052909622157961338881632626467271078566240975968335790210212444432067705049771412173262228351679451929129800893946576740282726818533328692385609889194553259114685017316049790947825310997753809084854763498737492690955349488087775646780452039483302201286214031996709636574466809373227517080930126907650107142319464095683245398419446539502004746211583984940473544698711750549414158300911841167502708417595766193433041587928899758943630511659501103489465101231179266176525252673151420174431529124498478)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [34401264537855543892709526683783685,42837340469862738669863241236419083,5189572799381311270169442849293,43486615319706200879726026239840783,45434994447018386152554990564086294,138791064087,138790015512,138790801945,138791588378,138791850523,138791981596,138792112669,138793423390,41944676733798531495709248820711967,41944914447302065171209562179834400,139867361825,139865788962,145240330788,145236660774,145236922919,145237971496,145238757929,1211771632513129174175430449942020626690305226816782883228470940741999015036313358572651152579001644585514,1211771632513129174176887547953827444765271247237697999574806824739003283705281763028787416554512901575211,140938875438,140939399727,140940448304,42593713841115384949275560861864497,142011306546,142013207091,142014452276,42918232394773811676058716882440757,42918707850803954107855503203832374,143087669815,143086883384,143085048377,143084786235,143086752316,143086948925,143087014462,143087276607,143087604288,43242988661935772078342186262139457,144159969858,144158790211,144160363078,147384472135,147385389640,147384996425,147386045002,147386569291,148461097549,148458738254,148460048977,1238648569419262824702119757308841958027764972783598677647270809953564517490475289917221682498260929974866,149531955795,1247607548387974041545806624442922553215217575193452392133206650354423953644164338154881456446858615427669,150607008342,150606221911,1256566527356685258386579295553389512252738136761475873926470722761274852459916577480268702444433786901080,43243404621879115461828206064210521,43567923175537542188611362084786778,43162037289307330768059620097659483,8762595218031459531729811590746716,43567685481380364176538565123379805,132931562292566370073920231939003257438,43487744333112172858460556668047967,44217594224227918884573400583508576,44866631331544772338139712624661089,45191149885203199064922868645237346,43893095480028267547037878207058531,44866651141003547727387346268787301,25963197756440607443559670334100070,909406092319125605751389976822784406332036498032154326175154739503996535786568571877927407202563277296232,26936753373896771997326899487871593,30830976061325863755319075576124010,3644646608061341711345616720491,3644646609242095408873055228524,3089975717721452691906410320493,3169281252668908119266956415598,3169281252668872081673844429423,2614616411533125862831633338992,4437086614293784211702045217393,4437010451524426632295009489522,30830500683885788332523516058833524,3763492480381300689683561190006,3644650234838872628229737812599,2674044787859293618926168248952,4516285764802221305012859179642,4516285765982939033117443494523,4516285765982939033116906623612,3941850147122770305940413682302,4674761435005335321266385851007,3466384448673483194015612342912,3248480404358026903089242706561,3248480404358026903088705835650,5051104882929962842485103202947,4516285765982812925730270483076,4516285765982939033117445460613,4516266421989107470946063880838,3565402728330794740662689600136,3288099321908733349558586053257,4575714142308998702820921643658,4575714142308980677426222142091,4912455596463820795851050586764,4595504256057592763350442840717,4595523601084369933857033032334,3169281252668908119269104423570,3149471793893482829642153792150,3248480404358026903089244672663,3248480403177309174984658391704,25962603507745050016945417319617177,3644649025913053013600563106458,26936159182022499016046890506031771,29856974723800339592255804840252060,29856974723799454148540266781774493,36348603640773628055414814773613214,4437085405367964597072870511263,25962722379003041012127721604518560,220668399459958907385740074008964403873,26936277996459205673996728802874019,40242836263157024156124960578114212,28559851261624356414445016544875173,36997502145959059064354061806736038,30507200268063640538086415674380967,244597423605431251003163463579737821865,36348613619248818930118715507741354,26936753373896771997313703469290156,220660853759855111717377115745044271792,353584789282056866021444330250694628018,163707095676245912167820605346989001079831575925432,30830976061325863755319075576910522,29856974740727514964384231824331453,252563705030931376126233574522846286527,1211771632513129174175855564390382215756155587395683974999443006719659984536401569760045276996491760734913,5457542365090772871443360785601693472608020219406729921595211961192538082624842793274571610689621761344019914281101398725,354247131342993247830427383323773178567,2814898823222011153470953464510555282019019,372203474579307724337596985681841820365,3479275619725248328983523385117586881175982799,29856974733472188510733840178254547,2308601204166914234778217746422488242590420,249914984625687902164655582358061945557,26611719851689850257485671195480790,2874788520043643710325391624171279861748439,364893450828653913605018805230894125784,157122042436485520159703673733862617460938336801497,25962752094407951443202838046872282,329669314667782341296265610299314705115,329669314667782341296247582706665689820,10073617124970918771591701320785344675685406731253619210441259191574730625151702645327545636580326770779198174,25962752094399687139712835882324706,3644650234838800511252675728101,26773880095735248403402004212552422,30830530399283615249887734573470439,314022468416384641744319937613232388234925637211276502840940663742080414741361979034824121101147453781021518450496232,281815159004980933183323050757386932972,26936109651121710621469840138179310,8141604095638547892120304075643675190909192072249525736180,3211666673355196804509224523548354820213674742,5620408538847735341439116704470729969573630712,2068999877609126981555367684919829447742201,2945653665003042088581688901435088437089018,297767761025218769217853953518480036603,28559851265248772599960081387229950,26286993318060046824709804441834240,1916619174419807806578237947275339799302913,3288099320875715681430851162882,43486476661956663344217073532375811,1341090720299871455868478214488672755377476238050759429,233962301564951795799709984695933473542,281815159004974888111430989679873495816,233962301564937288689946671139265155849,751327671079381300143742187551609514912241527158018830,36348613619248819002193903611187984,29856974723799896564089489206973202,281815159173344405303593612030386639635,36348613619248819020208301852234517,36348613619248819020188510105637654,3666789717468756055520180534594975302442822852179804280407148453794587,5268825141150053860269454463772,7405832655303098032860191660972618321080153553078332101405,27098388731364037204309181976843038,249914984625692740376979487273428685601,29856905399157254167244872430818082,212690516020829156466243086382749717283,233962301564946960096377471987784618788,25962752021863252519134941309997863,14808299225092788278620647887978696838375117609,1677031148742631301095789977472634523882283,29856974723799896564157659196330797,180786690857339584945564070951157764912,22068687851214777970012093631697713,233962301564917945138872986736766784306,348928272010818129802198241841128772404,40242836263157024156074383580238645,30830530399283615051696364278158135,14117795160804815050362431677698873,150108592584295850568834227073555686146884569188810258337192959142009184275120128585397398272395547451,233962301535226727747097546739365712700,2814859607507293618933214021940750292456253,446096283949101959950209856,353583896776798888393265819896591225666,52093929536524157817670,28559851247114885305742838762869577,291120891097433160043116039172976743242,2814898825899734948486219871193763530478411,26449272401930184010181749831209804,289791500574969112473386983034631885648,446104400660633770826765137,343615741612568149783125404800753406803,36348603640774365979214356245156693,180786690877151461277913056608269046615,3644641772358171363418626855769,36348613544294975266037752501408602,285803329829580036330057194135986017116,36347989618887069809970807240135518,121319087369427989526499044688662689905019254313824,5538237673780988764870108493472596779828471684180814019759349343875649844439934261121820196444992013134824952613086270308,5538237673780988764870108259755311071067545062256966432769221014950679383400593070807293341491231180202653191236191621990,204715715923878005484186006542571311975,36997502125406139395156257620661098,200727545634048443732645679314963469164,3644650234838908665820970750830,36348613544293647100473241506714480,993845963730354090201080174089524756296421469681980273,281815159173355285635898075109173498741,281815159094115033863545688613008446327,281811264772427466086040704641112740729,281815889340088927395115333149443494780,34400957516636542958292661924270975,36348613544293647100473243922862977,163707095801495743951940147488657074507309240292229,371650874001752694914680980494087660265827931043653985626329897101130491604454222882995741488878267544091784530035738062327223175,30830530399283615249872344632398728,30507200263227494501776518104748938,353584464694173729691511836379152716684,3763488853013491957046961410957,353584464743682867896637870471059149710,30507200271690417996945697166496656,3644650234838872628229469377429,289791500624483086086589599843102626711,4437085412451604391172205089688,40242836263157024156127160138371994,252563705030939839788697532302248219547,25962752089563983933305310782460828,40242836263157024156133766066607005,314022468416371195073009120233814488278511653821734847908612614810618737294864661174505008327752468006923285152502688,3288119872614595078127415235493,350936555684355638941192705867319153575,180789044280397931634582743388680098729,29856964829951874786153388748280746,180786690887050145888953636101090939820,348267877318712142683245419468543038382,29856826167367962137818615895331760,2308629782568744379888528384419723834823601,212690515951494842859830994535776785330,38332820851609453471563334892712835267020769001427272532494546517086058135046326112316891420775249606363779797939,354245183993957793293813470082250150837,36997502145959058920225662143009719,180786691055417244786286724494137725880,233962301564917944991317048532981879751,455767690506018993347859402,2703702151933648721566110946251,220660610242190476886619678899851105228,26611551472500956462171267321205709,1756051844265258680048349366122289252864480482617602160817606941359375470386499082134061421521,105262288946663110514090840460802215974750161441340379671892946,116206206350159165741060442553232554983910442911870785180410359361838297317222999285712363459547599828,249914984625687904230979170984479331285,2308629783948037364619671061099467362276310,36348613544294680064089377620136920,271180037271499730046202059476307809241,233962301564917944548451073376585028570,36347989616469513300632327317918685,29857420400348812579478538015904734,22068687851210498055109441380160480,348927703786425697165992489281344607203,249914984625692740376979487264837768164,36348603698803543262561294213354469,233962301564951795799655915099240567782,281815889340101017096033337210219795431,4912455596463820795849171538921,233962301555048275485498986883753481194,2700778631646068291820592621434194481288171,2700778631646068291820592459300206359778286,314022468416371200541803464808706571993710129407677110672640362854716668836052587440372543147997299611858051658781679,36348613544294975410161736666747889,36348613619248819020206103096759282,28559851261621995177147189905331188,289791500822568000662839593871653606389,289788985605692233279457030375621661686,271179956122074826697839982942993781752,329669314529129429971270148265547830266,233962301564954217193286192484198159355,281812643986184034713948628240204829692,281812644075325390720066467934923658239]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1010340073334962995523146852183611166684140722177960783606079234010159180201373388595483563911676622201946593379502617092671402899556879322417818653366368934517193670106809557632554058198428630238060019068889093256505423497743819008024074538876853979517248878209535288575262588652420306767732402012761668188912639611598898357894435284129050489002695362115737473138994461048745126642804459666606758374612977155547557865936319168999450763249980586303980451315018815744515154244902470581873559996293645453046508097998889123751710725105865688407430736010062376430394198662963396639687081025175405394058977046708550117229907589487062815380356280395789340824263692548969727745232703391158258039191285493111580427724689218509266654125489709975710208929472648338615059541562427897026431731723194975584787717453930368288052499626057016125561210106950836857251593826713953196011735046016508989607359416239853200418694995639417890357045143201812563686850046857402582751152995244586491645009701342814224395777634004742749540742438822852288298949972476458017047268917328630397428040909578736572369363267285530362088815347466942383007975370859749631834821029222316510212145858138061540482377990358230824664193451590628380024510100767849442616427264587680762832166563848569063215845648610371718599520275132041775230099707871372531127567949633131954801565335442237392812232881718026838850948966498690469293884006410995980636731210080574710175832400690090164175589197950259008591322702501930184478615492727404803020793050756058929483017588611552531938017360173161604223331473570059194789796696794198440623373492802119263747910032344475364493329348351301969573880956858976048403774832658527855204695841437814544023680061008496883232424998021453727090871431972682509981517288960087936092497758618251909611946806134867062465411367537398117447254791793976194343962864353933344210986896160429387862634266047688900654280749644913919052134537874090962458081194579574380723515188930480918783232100548824248725067273102189255703397771941227309824777635499357658201009898331350293592179948877007412987932861559642311003082884241434211307767400887418408021855146877713676725895827233100500669856152461436911295817291926292534680585528470434794242902926195983170590552128678251877459857864616788008656947183724419646242965879809380044788811114123713165069434861792461020320523520309027766942381495403377750005947056925150368743921013221887032267675237107700178570348084061117197060654002045605454096999384208182527573596261631671764462736969331811643630683412223895804981029716483207463239547387019589115472460492221892411213727204337129572962719166885194009890148177959681855571237838802481804561245738387589446244626901667677952082210343314300399366094034026296239355994006948144216011399873907282233910837349389163097024373303491521649948237633353323293367574227846354204073703455347506087503357863141008776381875873707544078373908178333500891325367022544405162359220702714098121770299885421335940970348697384472991862618780366667958513407546352369082705148417848437580833560798884374355881522205005598755653699021468204583568537306741918865191128404286334624733916829267999427940970008251421385546670596762987138337208082732774532706387606634868687366882203954893662710673228760002466801286287955141256535961130192240161146270292736451660730498489053382479234132298664355131070522578421894207902034914652790844390030996359133430097553571020138071985445641469013096835044724617827691814401443077121391489534264314773541812580149191757775926443283605387666914012737766866701475232780289717304901289091734971687707031651035599704605039721447168868054978978826813804814669440756571200400731226821419270262498393099760038274997217358320364066786795988317424619265088766292333690941652462211534698116241958145824366818709899646575312927325757255196497139263022942450601740801264792495830073615030943071279902598384894667316616757074454449787022576857192267253883117337924989818150060990553062059991734965262338625147599382368032079055730430212558898191095521013301666219039843572028017337396388100306414054780771001125190467875264420716331040668136871223652862285187737193392720311858631244061625367663709519403620998127642966351605317420120793069292785615995419918154682861041561044244568984448372009074706)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [281815158975264327168581900466495165441,3169272790188170816862733472771,25962603507745050016945417319388166,34401264523347253393620483181909000,25962722379007763540757770020623370,2308629783948027463517798767140080752792588,10691910169163352806344408622477431478374183553507003208718,30830530399281401352353118770598928,25962722349988821341376621411341329,33103002145452433817909320525550611,271179956003212031039557772898600752149,5620277838513471104152997434859958932336874518,351586728002387962581041538487933834267,204715716399240931513455381269547979805,180786691055414826935007816193742738462,26936109651121710621469832621757474,22068687892318255800852101250421796,54455112777958980424741,21905774902143333542426947486848039,32291636405231357677767748917236776,3288105366537777359709937374251,3644650234838854561045811729455,3169277634155644652601455580209,4437086614293658086721343984690,3644632100508784434046025897011,3644650234838854558846250685492,29856974723800044120025480812860470,30507200268063640285865039963526199,36348613619248818930112118437975096,5308427139790646515001352918073,5476886125610784634690838172730,5397655544949697129464526443579,5476883707463961467058070393918,5318272621038750063339484910655,28559851265248772599960081120138306,281815159094115033715935707226313069635,281815159173355285193176217340144260164,4516296646167723597784045884485,34400779244806634040597222914266182,36348613544294975211994556972962887,29856964829951874786153388479779912,281815889340101016653311479441190556745,30507200268063640285884827950683210,19983776327666737325172204517606521071232881740,180786690887050145741343654714395563087,22068687872975737888951016173573201,666203901988619735283613377148644222723058714784909379032700873069783511506292046853340111633737435679337429726237778,993848156205877428237179536917616913653569662451258451,163707363317855402327695093332853109212567240610900,904032306555553959089378864863612351303845885512193111,447606166683197760683615782468577704922341420401486074406953391192,1731607412549244847013128017861376714931862861893610925809973255967122894789339041659860653145,55635704398676391728218,26773830569670458164952863059579996,8762981469831269181649889574098013,42512980422099431470921939364713566,3644641772358171295239509677151,38332820851608633118907882276309512752863245470989787447333786594908406326623233809723959060364438744375238956129,44866740315003650334097568948261989,350923899094260177253269396172833100904,43893095500582367861899587016168553,21905774932368840270103697900541034,33103021952493062383989320865027191,29856905399157844589200000361731195,249914984595977341221968587545823057026,233962301564951795799818077685403882628,281815889340101017833975168743192663173,30507200271690417996972081419129993,366248146241177443787237277009622338976701749428240983095249942202479836083569855756274486391024062174813070222881122168120382606,366248146241177443787237277009622338976706225337368671175029340642713157471130759861631662520481026350605108658354234968500180111,94768239760,42270324387910902632477165697504401,106870600178746003567644729227627030779574972110519428736685212,4595504256057592754539315238045,4595523601084369933840924710046,26936753379942138965162995085644959,102285481124,102286267557,233962301564937288689946673336139388075,180786691213895330036846605238414873773,1481004571746467187767210688394810408146094,25962752089563983915312908680467631,30830500683885788332490530710000818,26936278024267008336379222115620019,4516285765540217175348414256309,30830530399284353119661683441013942,3169272794910591327533938545849,180781498273247526571234090485746472122,233962301564946962457776897199837287611,66696020751470984332238641286424865389959195665997090630243517,271179956122074826550266030353585804478,25800473008111698387069222691640513,1287202231928277182200142455520274339261030427176408266,850780496270947030184113091622970377538553910440664842034571482316,4516285765835365080527230211278,30343732754501496582094242084230353,29856974723799896546138862640338130,36997412993724048735553802916238547,4437085405367838472092169278677,29856974723800044570458016686970070,29856905399157844156814854253352152,354247131343001714000621606652441072859,40242826342711010006213884897694940,359576863403677153798818078271645521117,329669233399483758415451884721966322910,29856905399157844138796057965860063,271180036964486970131641859677476361442,40242836263157024156133772509058277,3496097431895658550305350358246,26611551483382469574447648922146023,26611551472501989533882590584607976,12849113144633727326005057152684118721196913062256237155561,40242836263157024138059985339192554,43243523518530599723453031593022699,102284825836,36348603698803543136440712900678894,18056804426210063311072521564793156117172347740349881063702156214087241999462185071568001672778996,2373964665282911193225364101751031268513014,3644646608061215570974169535736,446097317110909466358945019,2308629783948037376709519607059730924836097,120974352219143707451026935364485289219,84326752191332070763002658600488020865788873899698934658721993917226347454016940209271652424838067674444648781067,44715231907040337171729,2991094064390740015298436863252,1229689590450551607860315102634929769981128751373561171278642919527370319505842857323092296942664617661718,281812644075325389539402783025867789595,16713943599744963244903822275417372,1005715116232771190784553111007473356312126546860438664204437411344147733901721490471440481386565726213405,36348603698803543172465110799095070,314022468416384642565540252222791865132728469087411525285378379118181497906803132526744926387238888792581032223282463,4679299420362482113227946153747395899582427562667824910969909907992561302612980059610225605144900504391882018,1829385139413300179154013410909963983451044918030751085505075382186846698197008319094521435427,18824324433768419273541641257096484,1592493111791246718217807606871770631120832562083697957,2308629783948037367038113050142697527186726,134831242885678234715287371766528706132179909973295,45191149905757299415808976963671345,16227651046589607524320657015346483,271180037053621070811828468729099588917,40242826342711010456573848172533048,281815159173355286373839906646709769529,10986197227977548921017016190295895648914233931797322011962,17200741242108935287721056587519294,29938094473203659080596152629400896,47371563053654512604481,3773350051625434138254670107971,26044713632156326664020482336888137,29856945022911246148011396324300106,281815159173340778378560815558554817872,34401353679209778997006357381780819,33103031854804450847416890883315029,136926061724209164176963477847140767063,4437085405367838472087873819992,63885037550868626080409405310418149096611384185577965218761020835098232115377790281746109511325107330203271664990,348932653486757012514218377358037030240,25962682755250377268998695906448737,3773490297352181487535102891363,29938936276057447151195979118974308,388068877769407265973048678,285804709538530755002259443099572311399,115709613419,1829385139413300179154013410905026866662333344789575865840507997536133197177979203556663727472,28640545140307069604022170619483509,170161873429871681122384922230042072440,180786690877116401986188172019386979706,1128507268266659985069424038449889993889724211835475329,281815159173340778526134768148231230850,93181078020086909823375234861109129228505150920073,35421207493800379323787,212690515951475500046591039888205813132,2703769857682865580741826778510,426754503997075399563646351,2047303553647987116970919922762697859143056,28559851261625537006045940329485714,25962722379003040958084526076073363,19473014841702500154664995919533461,2703893177414832305747809310108,25111423198109535113332885581654124277511383157483258131879327,460617562613519507898078627,3268295909090913988742438032804,330047521977629370054972837,1829385139413300179154013410909963983451044918030751085505075382186846698197008319094521435558,3763488853013203693685460866471,4912455596463820780448492328360,3169281252668854067275066938793,28559851261625537006028333647435179,3288099322646693184499247093164,30830530399284352705286530546439597,2069001871613459173593639282677774916883886,28559851261625537006028346532828591,30507200263227051725820569107207600,25962722379003040994113323095037361,676029001627744393986046650641042753870111000918780145064385082191778381373975958603995268331770353260972077754717618,1486422505706640579242003248976725815694771,136925088099223546697522448507526452662,1219691643706588112381437673259745670075831,163707095463903068420109254433208756959603638670776,1053712003611705592291315170503120633263531596153525689,5457542365090772871443360885848316395568586420389799193175422264131284401273897538895550804255977092538632393646424561082,666203901988619735283613377152126092595357575320497777084160855712886174815816094166410022509063520430371011909752252,5278679097571677947133996209598,148883677931155638797698606565929522623,181448059778641439907432735099429426624,82523071487761766843983537501728777086273339256202264423406832593682829144027449263365965562015135817857138529729,366252114281683507061776849917455653005031303794878284020895775033261037638895455911289290513677882847797568734321587346347234754,14604483842678171126063670352778693,5493038749968493889901293092049633083172150811730794091993,426761587546799704031466971,41378651200960041708103350944765405,29937599234316129165530361137042910,220660610093621954070521570096199374303,350926333013140101358080030046031255008,1388512244670724070138023495692136429819364,26611719850481367213785215750378981,35420883234627208648167,285804709508811731431063030512051754472,28396621403532583885443752423953897,680633860837907818989672339316824378447339,140912772126152476445967750501308437997,43243127347495326209808013375739374,23853094228247181346479905446139375,18912295178802991661134153389917943072250140144,271179956122050645967460099145922778610,271179956122053063819099328404272190963,3496198979155406643385023731190,67492398958009234185490861682277020111068970943189017250880170375876691383293955225198291972352616118452754683383,11574627622626413566241890029462239166208865540612387673593,169495393450287224308704798802158294523,11374643307681167020338084883143624603819316735]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1248581774959634399758646629442575677665887736055127276380229584684668926433544903870005667870986944240387568304513125984353680140546623807802938031410848401087121652721956278466073019258122144821400528863830697350073566113906088381959634986930322969880913817658935797173379278308880044455364715746320610881620036294630678583354028578341737610052585304029826372632173669914616708751904576180341428894580951143388825198601315503051935258045293888044401489279321908099195510475494603461582501676022367450434401143722688122405203834704675220697911341939312309607589324722790456442678437481228210298669447947073441652432944592223587460988392126270815094497220390401948010584698705464164938163899880509421631628536267767798679197605895122755145466324130238592185286119950513952853958817356940422592825141085546515924554318283717951390363418986908328747278086932222606897714087952835213046364835539215406826421810040799633444992255240408118539005717869062530459756555249339333465256301125799319172757348440870643948998736072289673520038589700662710855181993594002674234683220632587161603292817625675902807273975011354186506073567370703020802823627711540294874957638876829273804642985806081773644465246044816275236357681725658743796795601741125164771580350008176445305261026375103064025574009526614919277100463106569239733298641467436119467742465733966201309226747427381132172573433177684639403265078016910933237885794981910913620903924925891495772493775705379153416142765793658976037008927365523738702190687460882546916154775458365177475866692633421455489013147634547602050318939136842436673041233087654526697506935091754029072088726220844356580665493086189841304843014067664647787848785668258568634914512959212685346734798521512024508957241187903267424259744527393188699174611152808969715852790455460089725672041133823373103616629969953937483313322723167437896500310293006744391728708512453044047138139248104330156580702236272244254965388930055352409738151969171419497268014455893426327695229857818158969564172452540910807512935848758308807182296698302076277244486979605291951470464535264042060729659581463080338643331522079974527171443986512785177854741757815611359239257309502273755944613196865468581388290455026901201659448607861818180583920318392182944571542604219448426278577381881047697828638465945763371499515386244811381070284366492959064880919698536532077759256664238277891772857945102454250874288351422976191392979965456669978466071965750212746472001907917957420371633389921979243208503003569025433537955051497778157936991237396716330087008675532732812953023889453123634045298522854954217197551024070615207668208340514533463398839575856847755687139804230127603035567865336480364169425244306880900611659431386007916818166063973766274885537255386816625301043562041214225442247764973351045571545601811326373523968816167896732434396950393391109423613911280513948777400559170138766095680706540360214732433927115380415322529755195313427269968352766613220539432556567727046980385178393621420547798730004935222514856832726228655204532216061160556945720583680143663814817380116023703020217533508696775188635743878957420569066470680532882787193868151077109763365049559060900822632377373124156791800520368788018880931543365860720133207091936118538111361481034004298987527915217961336275249190358378523420011695654044200415052536230271044523147256841367111062325334909104785086026700702822372378849649512597791276541171957488772895912066412688693345196965140120989623208594142690847444480833341652231770310383596454970956194316788529418851688626187376453349158557860652029480515166969022699760731318423529639536403661553236279261078404456704406936724343493814803557326696437818005257535666750165022928175623843062290024601008476286262331130332753656444147048625019748747918389030065797300642347143196664724500525710770305746475263902556404461739697671783227010882887527456124113547424642551773462594875207779106500524337487473035418410723898198508146697289112265893660750549131249157983409613537723376377033229717380202607826224301879156829851331279945496029449514)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [249914984625687902164655582360477865472,81849667535685986160247000994390117360796541490692,696981374021346674534600306441713573303814,676054403537718355086683149410816288416855851026599518595337114186842373903090229468152958785224880820786572516496905,26936109643867417779956117622101516,140913745681813451726148126357649233422,680645160573946205408298928809460843681295,8762912169371864912962428359251473,3763488853012987520906568308249,19473014850163799940082901797344795,5013510074848078768257921335311753227922442283063753711684986686318638772075787711851944205617218241736940880608704435745,68694852760389436798170275748258193603434147439958619363471414592535799054178492555992791808394410890289446229543,44542469366282470133262180394636840,1069699889406013868998261839404,9991414494102374362094068463009369012697044541,128626952999588363535025632936630347485101756388929,26936278010966315509361283783071299,154206026194372191734505688885481444939,370205900027974678770231356408006350412,7798466497908767864677782323607800459771273200463021102288390941787659221025751690110843575314965172098012755,134831242798593198850035110392935510854925107664475,220660366912704817580584099726724830813,579284300198148244279009890291325492694439033891186931847733024351,194385427414643349484000051543862620792336174061152,4529338222706783389777290601425060148669510332544892561314678661264387660229644124675822426639575144412264237607478728292,1053711998972627876073664464152440909164230584576644709,249914984625687902164655582357793445478,2911754666534079754208972740199,106066542606493086379902592935316510124457564058732461224695400,28559851264043388645261990043358825,83124298388951867883190400278609485407116585432428330876685143138703814213904239060656245572721502661732047361643,135891462873206273060412962597291052908981610639195018082612910706782675890166702840839795726855804524,2814898825899625960188686343058073974019693,348932491227475346269392866984326141551,28559851265248772635991076624143985,215531302575405601540784089257597281338668368332428914,3466384448673411112218627905139,127896201647346867409199607614884408111261188232820,233962301535236399153582388585734084213,233962301495612646489965377941788432068,233962301535236401514927777199328073413,233962301535226727747097546726480320198,8511596061657441118792100174170745850264352187828942242019684833241449993615018843049599187392221,546329209269126762632302446688593689638892361587204096438724302562,7185372117009398029274453119819309335642628121213823821926423788099300,16950243382032016258489582540312572082906765036,28559851256786291736534893338334959,27098557094836157474870455781857009,19263488864939662887847116153941101431845359242278290401096502647567889614905452799612435912031677159284732227448332461910571195079694073,3763492480381030438511077398268,233962301564951795799818077683256170241,25962752060549764190503218990454531,233962301564951795799691952692352554758,447606166437974528901801482594923707482724822594568421091072644874,4745496987225780777079217940143894435826584286922283046468832699979533,2015935775231380274365944519738116766507774041619349262059597633984274179582695186,43486684641930401233451228752942869,329669233399483758267769845741233018646,180786691055414826935007816193742935835,183035108204397295932291548351029052240400600334694112386536040458458251730563538610132770,22068687892321207279888501615793956,29856964820278696837386727805327142,297767842768886324823052404841415874343,36348613544294089822331009730647849,329669233399453534236691605304192177962,2608810269265688781118967317744457423132746733817864549264316566679858344934610731,3773387536591478903402006681389,26936258217225494326579274665301826,718439137437042185458116044977303752329064170415232841,343615579333458902830439810956124034890,44708025664206230931059237642740496820776892888714495651309399918807850518178679260622709161577204497142156972285294270322507,2814902813746090523622507485805807757530959,252563705030939839641123597313348867920,282480259840117746647797676485285156689,28559851256788653135966705682487122,67492398958009234185490861682277086807312371637317581227767535380111614866805122634163178699921004676415427286867,180786690887019920381739585985157633876,3268310416200443119517873313622,82526172306850385142454045771252738003812184069483935221527867962504375327599504860834386558667624154650898437976,28559851261621995051022207056123738,249914984625687902017081598982059956060,13462078443581872428636162380511486737112387729880360163169,5278725039999900685954051053410,3248480405686282557185776162659,12283359695003922373087546697964693971963392960422878048601974188080539884730073310422714370070379,25962682697221200165817739172124525,281811264772426257750606972362654226287,26936109651122743585088175274858352,233962301535236399153384214796618798964,29856945022911245697644836249048953,3644641772357612848886253524859,993848156205877428237341806108847068824440280237315966,717516321772470684812448038155374327581637020432655798599607490431,233962301564951798161055375507745412993,249914984576170302217004236208143603586,348932166708926524136348511668171511684,338973910638273124153069577985652922245,329669314667782341148691582941773862790,29856905399157844463059628914546567,13732644744761057487684876910507345079902993519765057771401,285804709508811731431063030486280935306,271180036964486971459933571157525796747,2003666992550641086477705107862196843878285,233962301555033768375645616741122742159,21696115886713367581569410883856090192613504910596813965334420,1005715116232771190784552985018442929197020895189229700200842596749182437716395023883001722466404992653205,36997412993724048609446432386324374,40242836246231619959596417774163863,122767958524508201696525478692083072210773997818262295191214386680594680462744990547767762009605642217,13045344393151502629375648052403935103113195273800278677482,27765917353674146421634585789157257542413623260904774476778717738732017099853062464596934794372323206343255013893742279696741441612708547981848589746720123363651091728850589695]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 28234480664352762712656901612454076622059016189483494147665840424500075280379003366969538743269521138201813749411552718513200121134345876940585906458894664954797461882147541249806822969900728097854248637420566848295813071104373676141111108294689482102236200601438446210137382512426152772692554112338726469227483235071147442585119512303212812191072696179186716286855123648572822818993084731273536427503720526927245219506083693135207650183824903278568216730045528487329125770306835973767901924068593654285071320139907739527943885252172851369541509081599388358232226817931289502872493782572478474326592090674774912432691955175836354989053158606766918314199994199501597884288497761663217418280614176754670855772791581515499044601144811856026151013060601922741395963466801450875267391880657271559411439247448542990360371855106696569482750190250820380379218549677947313563456884474834911639832604664504893363247036203424893319703789243604421114677171422607957914573465513507112204728963772744748508130475404054221128927233392787837605614988996540273107105043945079001767935430971265296430286619195918330835167509899330427648826934017566137921284370724267591545077046498088517708039667797005780157132220951124065874337863310049196993341378993827615009918941382066166578063770873240844461630573107704866145518737254667730481923700255198442545794785128756582613394191906009949650121824267237767863665632443813951433728149285249753416597467141695686007495094722344441804260441567151187201895263948952561791266397797136019601780784358161904806927028835231623591305608662625282361013590534098774680249620715007043531850362998038642367081483540810083243798117453694291871070513046301989582857773477953736785249030804401621388392446926338842093371985557979269316879971542496898390941230356836331375744715320284463501740416774608014225261853947053743249883266114441899348537155935663133172113025119905845029721296203520036561857072574155764656229048871707868751192812993590710586714904353594017063019605389792818725227861598592279533671353783372969844467643282843397912724776438906420675957369404382989772155756097506565702717804371740491787897271494296410009186317142739070247973267512598990422840317112710624543592731510094704685808069338781609050738270389450872538110596969762103398712157554215469998742448738406240032774484120323064961042330279476812499104751103369383104957455394960495945901007993407987873973490768133275190616978744247011219903444228411428662203065300239977736780792019686377032317164559234035922080250695352309781719049641194884835813220933114072712577011319559030438431110103419866635600489995120262036252982627291929525659646239350247999898409373078745217102869761960363440081723947573096761735762884599880120943196293893981157271831578890483747029525440914310768193290750401262173220745779533992454277918819355433441547929057109082888195678310014125483549135368237383064606876269736250411163884695257717920485407396006585841025159587245190863434621920359165272117074494300071834095520741499660309911362112969777130095278803524627327204878406422147200238009374258778572716660552115845346599241297560933507016485349647910822870310941551974002679157222910614279687697578660289050701268085850197700647375261846649238694172994605687112885071299240581794629152013293114591229266774)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [877076629774086410166747934271788569830662515753605264844727097447,2009122805207763683062515743160093160609953,552914867304094243655182091912292433594624360503081304534748660672795874434874277037649386959486703437966686724135135,1005715116232771190784553199951177079562503430804896821468703512643741399089828021280030456673586645145839,122767958524508201696525478692083072210773997818262295191214386680595654058020047085080280274439346419,122767958524508201514103842297473509754952198672541929521660011267406470184313412485418942262153418998,2009122807885328968551752281799727373195512,1104537542210353857928270353755960419593585397139544322,181446923735903322568035853023434053892,37105004461636365945277917415131024494030685713196448709209979584254022937074953100815475865644984068745240139747110749837602,122767958524508201696525478692083072210775203168921048398860587746127203224691462632746405498850482499,1005715116232771188297936795556101688239869622378574391801903102677120819177848557265186364387954304063856,1005746011282770170746253837877920696904659845877632856963488051155191165110772631701667519058739263019437,1005715116232771188297936721445544527550660590127204722206428255687431620809343832690672160010025698433527,205814607906005106362559383473059405797763896885942491016066767899489579141298221331575107699287614791812748190261244457311735849926648764927]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 281636879606637507025978951717569534687584916720831196503043938254246141033319061691973845524570480721300347629073996721570756951521148780845236097147519780678259672160087774934469235769230967561276638601888798072079087579866829435902404901167731562121938793144804559832443271779992976078266482571230357076540685073087070263852508498215325167153983085951621415812079736919413290775115799696149177062854589977527103639226110664784044430264811434442784152579427897513887199259945484288424568932520648621046661517517417712320040498277302283038460899427961093751772463915722793955325086786806344206700015529371161217787173267573432683913516578016580305424220519057852038604475535631569743256794068570345996686946940435539241190121539498274832904996558072152409964181309083813025189466599870383129954943600199186894495877044105540802690902906821887469119206857177402161898315220024852376410266938229107943196910945415992060499394409798558350717494912966661088336643377762949351408112095829488278375536703386793897500356135723152745237725930657100212183605006954674897756205270498268226700473969812213946605816795915594579625353407747811942226916699146490603679431435787696052001392566896938654620662632537163941073539775825028928363662349347372163023450721787133166976740907608792377643899582734789044850617011443325723022123505468052976628392742262454923682964716469226847372778478012145382815019648219497857347599897719588356459818763681072879109971717258669352127689170868885042019857257252071275615813786030188039769853057078448081351225377070397502194244695317286949542118489293926938621124583168848703204118868401884938984990612093918507982944947054348127197808206545706320308125014620043101099149595931779927042374082756497544299014591575384761192649747811214626077023342266184484448636940230068404869610652324547591985537316557944614540414131736865595337538148652091184765038514830210491172288611978251575073856153384975635229333336027812653023796733961633588385816078107063501981062142392887430722049346065071989409511415333137958741525592320127531002640333944331561567705481850351268046316367797313037011740183108734259660653840759338074557230751221093405053899072636268867104135732361489361802737496247638984238020532080128220619326076118558722078126582511764483773848130359854785294228002158836950292584258019924109999296047727154327054583436204359285697188422769179895638980593733964261634891309942462579205401401591551320153508330027741413541096860228711411474050899713406821034532428679394560159054769417992448762078060225336434609608140271826791560119432198700158626872884168986611461000187270923622401415189532216111019076163420532024675740011493890122583853153485297953164172210399487928232808406438073260695164425550232813254217641540715748742299112467607347267388)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [14986323062073755089907895348154671900729247780549596580958787436596030296074264550796019510647612,122767958524508202000089771320943634038671676675548370125716948369067845199648560334676298652453018435,4446988934242293590981405940552,83086567452874292209586263389951499082,298440244905082834434874116490714717004,223313615651037619525636402698367537443345963794365674740038522163767142706944986065247064,122767958524508201696525513973700211728440328937747481718705993260844077556697190973436813851257576332,298426289626714576295224224915560897426,8238818232178861594908552451442413625478870655742433617025462560772936086180574862111686479867857579339258834,122767958524508201696525485024904852865620129523064608170632833302919499647179578005607433752105032691,1350323518509736711823613249486276686945269,2444753362836072252052984949387666421226489,36430941492941981242980865641192444,20028454056604410783079683393534004703084092415]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 11264661262309641008134274090484039956483462430001249807987994026580655464151281479418018290844260962284896102553155006028127081728537684632876331579004973475796198184726945128022436646655337030340433208794262134697382486066625013553580620334709089981390182376850299724448027558344167017256995335293816569869863141041626045372792798548580378758540782903545308375148774105459196345853358889397947257250407437975603942289007484694215942791245205130749050221199763030195051169785794749235153477720415303363017739393214345079219804258484234409877191382881558931169903391049789431736840193565451627029694778369051049217937789163967583814476380592843579170232492891249405526695221392612515598380588958630759152569992791051025621631858718245577133407908413142691390874967517253327488147844884840047970156150178979744254262097419283063022670960519384702850781191746757959260334465524174438761367134392729166984960471334075715527093274335299638680792134976353380281785627569091315567530722139210002277845474153101886336972031744192425394231723699146252829290358376036832622788167186895183716863839008348349477184268381326398553992530503663744076979145091836716395312610470241842507840466718089184372776787853883188528436029457927039124393393966273322131253762385184150661288477276688009241450541528747168643581368208197220348442375440940923555990376370804117299800789561573025134070937682746721696866735569889304286482243069772274332261610418635163106383042110940241373264678510639709820199373414834545148253102105456120670409083540060268758345034492234617629581019297893430257214567125885359634987051605632475090873504494609969273166035608486154548287204447391033442337786809005168502227431404065391581475249057791470705897414495717529157778486278051508574473673477941166823302060505471422945572234034800132363617796686939724336728764399047851442771607182150418984770924126738110076874357637402329101312396748665293050437739914321016895610422377436346738648719313029749069531591448090680464712446547890204540418216737629776190985362528902918540382295463544422996452480981818247729259270608066139423541333489748013949032663752558807458421470008989680729820168435504923977818071567264032587097092417139699392549046620644691217992133507093093452786294716211186396635935921841392711487630010014709040508974858340424964786086272944021671768141123030715308185648601740033003252073004948900196868201173244775276008368418424170619635569586793620973953111240476232046810737235693377287592075534058958805114915847316879239379848192192795228022281382742527138617911791472681453225875015899826263104239750584443956153094416276695159309075420933842861311680727802369198669723610324748881396862319739220975477406475126267236755742050512926240981280160604850085961578801510330295508026060369264296492354994398886670533307283004401878588733284997)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3763488853013401896058120707147,4745496987225780777079217940116668523240541618810548701288535402060960,1829385139413300181873522381366537097256988254461620676377265973578471021527570473885435534718,1782773906576925186282236255615,1069691426925276478632840240512,3169272790188116745079097400705,1388506263144673708536330715349041385053570,8385602143602226171651644988801039976716271806945032875564975790067244658526179424543985246975528124501040515,204715716399246984997026656185748168068,28559851261624356414445013590613381,296348689945574140288227841186072373810432578909478280,3479275619725248328994404160306048305324989833,128626952999588363778523494159233509417262179032458,1676260545301552901382340618968583327043327390255226251,66690577303360200516638482261790904947753847081882024176360844,5308433183386240469683058154893,5516497791230301218431796682126,74707121772290449861555119385000366388593415243562606834165698387292618449942386634142523158473594228973060070799,233962301555048275485535035486210891152,1921986594145951935965295767297415696194965,1486422505706709907511571975740275187359128,180790667041614325861236815499106721178,2009122807885329002403593818493799624711581,30830530399283614961624373072928172,26043574681372147396584235627781550,87771946927980011756505361627535655890490478300225195004470925276736308123922809900443855998110768625,87771946927980010906565468388162551517157730308387937175680385777467029618163942579462897038662934015]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 882451937163764129488976070084886512667681335471650865324435790364098812048813408804669993030999191554608664456501922474603411584350030834444195347371886274479370040351333677673407576629322824559996788558148022215376585817586194748795977010207845547510589717697207497367718372165393152820702642946667494997852451755902529173722251754610220192746073626812151865895337489335939421230267325342303753764054074987457887516509535093441470707824286181801775551789885010588855421650713760347778973231313979340782843560968942885784519476175222455606710491501811340469969703477516195489209051081325763378895317566002988073125951255537026376470127477340161605927685964917114320999426981745592421778218701606887559815413973525701991721415015620999812298957059719791672201451817646288193392636699803697835528200741365834095350032859939352884167835803430142112071528511838341939458215042231267738044967837844297312965485598857479023931276373793338098978974679071615079254212065720564807206698746712422756336027872300323812417128111771185205578874683863489473948556590209757871419768673401883110468693091140285152324638915358536109491673650168599661378319564025869245394518775742841647881368698994073985143552708236671089053242009094959136618273600819498684063195550956674651452769785837466791779725968057228601291898400560299863486782049415746905010142934204269053941219362000595231027045753815432140394028997980760852965721812907217124557600271183735525667428008655954395868159968595414992555557811377400277981533625502587074948515443761263183480284571962574320172328297777545012783424600127791139795664599463145292343163455522692370509769188246876534259341996328682653753619689591446688989157037118824053423396625468192905035161065358845210614553850746447173546097352573301103362958878062324403302306018459107270523389783663522489365615720825814513893447396400875677100389963326492899087917826900745111323320781476982718479596772768235266047203436315474172807968579435777036822614362480914392310565466643806718736161029169631773532748303611341102066221546968858435653194509570518148766255561909166792155216465667684143390221014615658619065728733411332231197202533332831949022196384586677919736116452779554263971607457282606366137916339952163304778055820487420561680511699593474103846040939792356684357530192703311556227299073195425948712065758416608677542051431591189670918940633646317975712316872713540173720470828164118285745732935508999470869004262624062381012285056030488908469578022853141370093218374504394033022811837949974243281893603838640371126600923863243989542471842788873311087567023624876535604858648907107484989491887676701901424776583428055144775190654408671484156499629523500800940975545205652238248920245467868144873902609762936047640436780217009276075871037819485422547882672726488626918366337302672865601937631159175734170457125837142535392263084058871041550602523004324457105568)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [63734730825571101020867692727839106390922663370668391865615608192638856789954756618167897527328955594327424343691,26936278010966315509361283783237260,680997240199127475451428453616906836455624606122260147032373339291170490351783559020645117657419184192688218351705772,571203542524761869131369538073219349511779976136516166701495246158896512339652050280779823254023283252957,249914984625687901721933693802707066590,1307903929471671743788800285133736288027812345683140996214414018543749408788156277102485806870,121319355060043456867103959883122723962839407632151,38483200975586845987713772536171442924617627612807871251514566810006981861821330394779909072849474695690545372952,38332820851608633118903816162439363549056749273623215574883811470396636121098590486802540932386712077060179861273,4697656369090191160609591374059186978475026459368476167862578539446796820633093564452381672297655504470122266,4679299420362381972522438071380821603040999453271241276015035182085297904633053886773418435590951331118030619,4679299420362381972522438374945068094444731493958489846311532423269194343585657070664683313424265215322726172,63734730825571101020867692727353365052787487946074660312759488022293860466468489931091107013016103083066760732445,35534330794537129363441256135838887044941167262570617081651990194260811997350239494049579785855636777313336271308911026478878,4697656369090191160609591374044365591273559804154432440149822388259339759351828878498251343157024376395767583,4697656369090191160609591374036954897672799509195972917708222455953162887572445625954452242663118323679600416,573444380992454975660350509528708133197085514321949296128255489804665692806691540244194361625529066561313,4697656369090191160609591373992483498068754998542285307311011261529072480091642997030401637810097047226916642,573444380992454975660350509520566501922586719331229461244832121283732647009888688085170000249972674633507,571203542524761869131369538073220232989247068203998128793959042514836703583419621558130731238101287542564,74556815046992924835375968097351699106379810588703197586800936001218931183100593369739729032006121366283347926821,74556815046992924835375968097351699098237958404386602422722732761894544900670791635630633952740147608974436441894,4679299420362849231924179255932876331301854490889124045169694655031463586096048349407636442453194081612963623,573444380992454975660350509526898881802752448768455999487494741244458349296290906431077836875405423910696,69726994937097757645285695044766723437244114441903786245733931728749730476682182283247019786800045865,69726994937097757645285695044766723445472039159180310434911437001927987767486067665361972441252994858,571203542524761869131369538071410319027264710756381238416635515360185924766557659387904910885652160159531,63734730825571100853981467912546785929592976592616615748092643758931751785335445772598350353222308360212998889260,573444380992454975660350509523280379014084672156912084999931089154861104924984656068979153795294790000429,4697656369090191160609591374014715579202319703127097264469061213371992769475394470377769897038876778071957294,5516479656162055072711165779759,1480973334645177345138397129039038009024305,9119521700719049055365615159301802537670094634223951029561242113274526797652718939559174261906397567553478451,233962301564937288689874595938543902516,28559851261625537006045940597923640,244588255926579837881933205541118058303,1916619174176656606045991485160230864560031,1340496505093023521169095416148286338604635839981795976224592265733419509584369664401420165036,63885037550868626080409419732852787493862669315037695786588673824507471626570573225505780641021278875462555246512,233962301564917944548451068987665457074,29856905399157844589162622336016307,402582038136814802204467126,14766832277792041682907273526419413,1350323518509736711821989863950196208476118,8511596061657441118791195106573080327363509380747196818011395836068382680016856848084949186748377,195846616803424530073866037025320843347672884649946,28559851256788653135949100611313654,2009193922394261207295017991806457228107771,100895451276678082452800456420906858557242303509330170826956680616495150193446615968011963053285416957,63887129230566209014388730425333054531059371967109200864793550396983175933506645514600782047288750185000424546303]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1965529259515552328053372580579337838280125950949176318265674227276688196292059655227733462884836247724357230528916053759944051674901176616604794200246138711121288901681207748133247580121379575813761698948585494675010218900321552840655413389978725092088618033840462170902502466810794404010038926702296734083285483570967785822568691022350734209205686780660616414617050603142814661398844729919471686530603789078180667482640828365550849952700447989517248606798667331041368243894754298064564113489526523133219626391897334498917112686492614223605702044984646003910636453329609834009767872692317477772606705502834188865421802366176619665731025905116948230403377311714319519757620654862897402344941748615451589513279502565160215513736085326011480800263406775060917730997517192128665786107490435224067782612251628483536634195828008099877518794175270384686112416541060584877317651178963971048066361860783808262302759935706889880718380379445503164753772157445497688352881475979188825350241151294039593425179025510087665288950693648151542174931006220853035941241766803605281718228974430074556489037200796624724218600803617164940559653279177137956324074684091830710910002688633717388305705001970376417523211733427092262556497619405484117342114582221863568202005723108715124775037628966364419377044703482543477729099446816323831856095793355881248683938224472593843413847564205439321212555400688942650155805009935036518673820283585076050054530099849412879058659167987012709255510096680878708227222761930859746702626280359900054860581655654339539091931652718344848618769379602614484574651306380605543817111354983246619505371632375349922447627080849241319154120262372148354005084997335922603698807298047138182134051853398371323986137077510847909043947360410554004699547599721143100567720453262756724888022128584038801035801125396548022977275096096051134619434833914949915456543024682087766246661871014764416679743479567027109903602185504098956083053309875319065566884308954945393439158788951100071397002970527381196953252039692683991743685737770895500673351103173345723984129412951231287834997088073518300879007895830074958918763534387678547747071789609989892829131047868798318504984558529554427771719045991141993437477747687058877907319733790796569245149686859785868448773437527201435928881258866862659181746949406990349781998589529458298361309541914098088743494619106579009394865200311879139004291687581494201380975665674418696685580946247763378503894464537092127590110063346180047337660782455367703675104063744587644270912110900809827893115474286906731952414535229794257272953910400159047698458481642239184611046300963429026030084545873593708962559935749790306387789706721420622390732381800936027657894753744735822868086675060614242856184444033823742933406230414217178716860340064060667315266118098319889663809821691120532710516462774460070355407215710103233771964682756012946783236191730342686767382085505268469363036428693898110173358995248859978678240117191581573728078235652967111468055180962233348172396475152116615087518)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [12316339267172617486914118215442731757475867127603780618524985426818255638848463863267316901978225,670512476541635137553519058059565440353916723797270651,1922010520655514317940745961476522332233856,7780118508980847292586388272441297165645915389250774999765823765023424049620312004602188181868541781364285569,571203542524704830628966156804478353750113229595287849642986479971418823052535530662387448008254066630792,233962301555048275485426942496471556234,38332820851608633118822324277594412432760238709510945534615722814008253398529084548432304259612152036707260276875,38332820851608633118822324277594412432760570020298832572686145935375504630220286218216857905099050614630908010636,12677320975595756838250452062520821435335341197010835447949,13167719548672172201551886543178286977617208918884095205518,13069639834056755314616952333440667189865609615064344666256,12677320975595087766877215494490188038859212399785342509201,13045119905403882434581589974096893369972757577085759889554,27719745569810391539593529889515440426554546342980159722676670802528673939,69726994937097757645137470313046674041761868847081031217804312151783611720538854658150669765805449364,106865622265068604770326028160655945977053671812473210825449622,571203542524704830628966156804478353750118166510743388126584081878893146369064441755749948431111477633175,13069639834056755314616954605179500865270624457591084916888,571203542524704830628966156804478353750113229595287807736252925147412011909781828232113546423789666017433,4679299420362381972512490756542286673920927576844597720975383962807631876647768560128024353983929214730084506,106263020498463444399571111079459889795498482497052755252846747,8511596061657441118791195106573080327363509380747196193579627948215753105645622347228955711479965,571203542524704830628966156804478353750113229595287807736252925147411347295783935774915000312004926873759,58860425086527406896620188600001446746828391524323485269870850721238327457,2332241094666432454277666289645014546957788750002450610690315966849186,2332241094666432454277665932805864792375411331884538152698604322660515,571203542524704830628966156804478353750113229595287807736252925147410018067788150859042096504944646529188,156514050760708333088509455864165730822005443902872797539787356557159459561637,38332820851608633118822324277594412432760238709510945333748467281634468966675517446637494850730617953162314752166,2332241094666432457272648207734930584406100798857315227543463289528487,105459551476341988279226811329857428699846744192913267094560937,3551002427789685551102436411543523012143913472283449810115108257960992791703951655072374699736849778604033951151901745322,121677728046266898034069565629977289836226024677547,882025195824726834446818467207484153355204643598298611069919273132,696981374021346674534600306441713573470382,301259462915985630413947086482536258932086763824619743285754242515388302729401,69726994937097757645137470313046674041761868847081036333372373043385843122263703956561394126855184571,4679299420362849231924179255903232651610494560527739767990794269228984869593951858453708501072411506084257982,670519418763615438805814678913705759526611637686608063,44997404164303305083321460570770432514618328326669479685759168,134473851578719253198229512413651670271303238033601,5003424393175777399904502903134522552600400490945183911614987077741896980489782715426112459179294049797385137841145749700,77465162623701252773719609223817031895139358482630,36997412993724048609442018233655495,245259765973462607062687603306033225928,23594858167529844208449983543747379276386771173,23417132783969506147852407860785591461742387529,38332820851608633118822324277594412432760238709510945534615722813642877989196356790590889367330785078395837456714,24503042575488942205291808585523639,96247543486514182113508889188281913155866818468682094399730324039462245253356680710599514036705010122,69726994937097757645382052155526113842492060091100461375634686595128519247744975603096062971093295569,69726994937097757645382026825564692690457616706683420408356357795696922025907846285560379516123193813,571203542524761869131369634403190896086691896160570373170707318087715715417383407056173210949783776240089,300354837178375881806153363464339078710555587844977104298261037060816470385116,23071920386980632073213976348773991996435954308715764675274328843284589032885750702562,38332820851608633118822324277594412444521035367288404617454370969698420949331817374694823987313417856296580915683,38332820851608633118822324277594412444521035367288404617454370969698420949331817374645295505261998117852838732260,4679299420362381972512490756542286675356571700108447829279098018762014274047233892018271441953650374556623333,38332820851608633118822324277594412444521035367288404617454370969698420949331817374694823987313417860695701168614,38332820851608633118822324277594412432760238709510944530230354407170060504020113357349046239605086992958868267495,571203542524704830628966156804478353925362756360894510410046144852057118144262547387938318291681935466984,24957435293893151578376000094977112560818253788722059329532198509617455370761016771102149194646066500589504847308100221379049,4679299420362381972512490756542286675356571700108447829279098018717412785644420366838855319718548230685958634,571203542524704830628966156804478353925362756360894510415161489894605703701107206078679625012788842308075,38332820851608633118822324277594412444521035367288404617454370969698421085446093776793414524083837452602447077868,571203542524704830628966156804478353925362756360894510410046144862965427853980269646038992429805182493165,4679299420362381972512490756542286675356571700108447829279098018717412785644420366832810395472569903580553710,571203542524704830628966156804478353925362756360894510410046144852057118144262553432862564270007161823727,571203542524704830628966156804478353925362756360894510410046144862965427853980269646777024324541589070320,172635677703364619258145658431838436197980712506819132556031467545801812105176413781746348943020637018762068272514442098209038833,38332820851608633118822324277594412444521035367288404617454370969698420949331817374694823987313417856296312480242,571203542524704830628966156804478353925362756360894510415161489894605703701107200033755379034462810644979,571203542524704830628966156804478353925362756360894510410046144852057118144262553432862564270008772436468,38332820851608633118903807706790714462970099955202156019266229919122113440620806708806140309843488214804135518709,3349169333112375955132529568671888077948082716397459380600775581848073176668726134829743156026682771409918525664462479862,53062953329446802666451658133421244409145341072513607116960778364322580938819479864030996986344262355934513308151,4679299420362381972512490756542286675356733469661879860661874478340321964071320281750423646279839276689629688,70273941129715915511585455094350066426996258594483839586145621444546262874634126363064869110906200574,19105719087002939667329819383408651996114197321097901571414460916710875647]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 236308482040713932662993752820950164076450786367230451022868066540594927901668613832223282367147038515334508601741239112689654210465175944475357402560667891083550474845721208084542475959093107216473232457261276033432475257663481441071547913284636192998588169841031558590885046656156854027216496900130193317735085894025676293864575243747561999196526442153183755839821899877031896171653809415308738785312274778741424814395760446688731190988885883773151624742558170638420427172205729618911381301015350641506543217490912224545712293146650125941367475908415515209346641079408344103598656752328857951272160281449538919153011653743263669473023783507020279975483293812752019784191278024048830659814674379714329041579076433614650283926240680982121100256928004387912534426429583176445036439541757156057942901656899447353218193220790543940579219631820788283405880400486879772663992594341758423391905248054516200181588025929308767152355792676623747090252956478578760484747326024942922532231702558061502957956117751601047370654755684451104947904578449332838175935882018541330800727713068375121320470171197222318905687776796171268587439671244081947816333401529399392652243276321867864227323153553432534848630435743781072094306356579329065894282019008915372904323269275370082847379102162808913072682061000539187121664554192160170393282958297813253021748284988334586282579117585437767319255821481096875074969532356894976812073034673383245856109953679737795752782628991757646576996309640700165248728936241803875203885965270868782222233537184813173844001494943674646436028670746537339592735646107767686285394281348480561737089734971383870332799112321895633418276514296080434124602652104992993396823242896785098672202866194665377274368509196918694045349664522821353210759963787842535891421203650297619639964376167616700036819080476985482089270324879233837302616780932878325238765291088540128428258264050997366365855001419920486192967611881262629633325982283819470492941256128340734866813512683915098714994176540201070273106814590918639302825608295870928291899462852754936032722009492028393693735384216497944726640845845834387720956689426870558277443965754000219986166688164183762979163908531227107845318105881506900569087020522769296711671673731601196856592327948828768487395576909606571708643479422811862825196011479258158774797036526512154076288680508843886469977717435742438868167812211734257115990299073142737394615634751697531691031694033958042948879704664178949034498389334297892221698802848523918376935154523564643411636330338154784379842086544789143506623773918758519053853425081298801789522116611484357305463712946918934305194742831841631358531825421059525916688577066003019123328293005116340013875454561797423781754011672953259926068418927827553006506085498305660174891988642716670998694353962367938391333318011302611217581686175066949342541846313291773096969270157830112939455484444446428814546549666174791989477371083556797228825401464241747458794648572336960955870094030081974150811656551680305524959463002675109638037130452441394675339835317242458389692191815748212367793274613551916284463530097420658000464500490243637523611173021167086220407543721314900545880370253504666572110540011860394628)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [343798406881408202351069108507305532715807493588150703838915923586129340768779,4679299420362381972512490756542286673920968020056009835532976798751892655056187282497175037153444667955716620,8511596061657441118821048196480065025690627039390065967740713626522775354174829509508299040596505,127620573773418313024060653306746511898,38332820851608633118822324277594412444521035367288404617454370968602116315372051941056928077030024404662583665180,3288119874385482498208415916590,9991414494102374362094068463009369012696556391,2024940593141410846155293167453837400717929220253550556438335456716491626304850797679041684347,69726994937097757645137470313046674041761868847081036333149354690401743448849752775430166953496519548,140914395382511031741242093691549918077,4679299420362381972512988322716064940392077538365738087738400487543444056256098715390974750873543897434399614,128983095350493317943826121997978807315475684500353,571203542524704830628966156804478353925362756360894510410046144852056453530264660974926112366477021651842,4679299420362381972512490756542286675356571700108447829279098018762014287339919577287665718664533117883229060,9991414494101725126907881071909871288051671958,116206206350159166773347890576972697333788707947322257332184665967613631830236348052567676453566653429,7798466497908767832080730671496587452530947733612374988379758043097538413511223308061234149190900339435480059,81323736852459110450277452934591102299736666620842829193657988651844614745164335170416427033898057858038724928511]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 109476590677182332460928981188482826368808959090354294931227706987903397706250573942993758535673416245772578304867515313046577110881462453793652415911699523792912308464546754553274446215368518149003715163914851780949133431791087629327146676212464239967771481022674471612915763115687065510670505768914105812585224876155476165467540479800168427808251547191419896749825810075787784062704242206379484628800031511554692684619761437018914828575106209831983339001694769965808627179513249545810732959683570727973514083909734683346127944348516925356224682859989794148333212469498977334146982129454120671245399737426849079525764350676033002539110538362154835095961249905429181085829357355769047774699512023144017806321454745065935854558971229539776850913458304261314345319240316014795305598383260836758018201757905694152899697993598296753342666425131834622205189498799184959900019788952683747667806350217280306836973600712761898694168377773280731402854559277853813306916517363702898974356556683227818373956058953282206452337323812693064674980684244355088440699641847383552993580296823175801619444715016612974231338206509818014564855131869057400925805752250358035462855963292801212575623342854287508752561741466520423464298785092998613771379312703308375081109203178687148173134302275395891982349246886439118081924184493096711437483673390691439180670723480626256733180333928030107545200752082110271821481008999423149951785974646209569697368100976527208866022510737988334400494355002726854426154364947199145489418035216286107340415639567860976102261133120759711125426283449985638556991652897066674108000168246728739142881413572832428479417615478925836706449495951824836340956717339609601038581145779118568438501919255860854613082688256240868686425542878869853355053241407547117276607727969808216281114418506484576864271071137171310325013726363727485933874413474324180637874819248163062865744255407538126571789411350185813387264737114538812282648106453539096405276209599128965815088893303665152489591251480738591428521471863816120999160010228228964298939195372289582152775714347321155595500473413351682299585362459108480087364357794450701371917575340241318069241669306610274324578993298703058719727242427346576796976832778477654494348551439828076078461791597572085985735252105534799673939421817285236261982584796367130852762928560246895138432293327019831172062846525685423446493020233183772120359797064604371059719960897117909861414890584415426909869955752151743536809501806681652576931932332849000513574167810298453296318807983108373758855743102323798417945224182938272756032329837869589263409016738918757958715356380655188739404907961529845045737223341770440116904607756582942261955599882030581213806264048111320082734684503480626301567245539737411265617454035308607412074471945337454979731737617610672560259199878725579586561475951223041073891197511826760862843228201776942230262654323237)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [523346227616715784850413471046973671448666046373870239095920458873490142261927719324638650063865732221560068384072712,14185327923603413912762193673946862467503504388100861490745198482374710882926236902456165316797533,38483200975586846455017995038778543109832078366546517118112915606170407030281075067641890981501612134119239689310,573444380992454982623604601740143579601134453432129123312195293998068328680660540408880283830710928778335,4679299420362849252296032870984509366143756157491611068691400900487889862462940428068027280023657237604050016,571203542524761869131369641839216777308854341493287553818296773275495926203893361944393316284029198247010,571203542524704830628966156809906329085586203086091232044965660244750880890243148225001082761959853630565,8511596061657441118815620442297065829030147149467783722060091595910394296719301838351143142532309,27720433158709253148232927062749915628763364750556847066200831133042713838,238297375529633425996394254308491548541925009982576150889211294152210564866277107081264217634164047384235864161652253578787661040,3712417671724603535100489687363627360437183398676407646388245467107421567948998915231817531604310353568018961475733398775,38332820851608633118822324277594412444521035367288404617797655963374468519638777473435228589383466768302237394218,8511596061657441118797527928353735173495214183060176236458018160806189888181850930005922856150499,69726994937104720352950390302363255325113615664832351199211086694313213033483677674169609610135184868,4697656369090191217648092563116745464849482544727222764284642677562016739398046138343865660068041305704474085,36664408835250962134540201116423833523478142087828872242170985168100238822,4697656369090191160609591373992481688817360657248806753440885494684239165271665684388992234421348529149683175,38332820851608633118822324277594412444521035367288404617454370968602116315372051941056928078063060098185018058216,220661989465836056652273226418439169514,571203542524761869131369538071410319027264710756381238416635515360185924766557659387904910885652160161260,36664408835246141271316682100489440266669260133600459044176109982460257773,69726994937104720352950364971518356697759179737879732761415697079326620667453733902492055391304787439,5602264902144719247871726858857154765679190628987263570599891304521283713845744815028622214817786628762721551984301793692581264577509787574437417800611250939383,95651932081929681171496699542274162189594499816694791642694338280513255485186829361284386540641053299892301926521296824665525388859882448383]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 31776577952173666623537178261401328713978541679525585531099432533614334129619725135858024981875683636614206480270276839107636716634845620297502138439543889855131271407177216216919906182973656082150057551252370789236189952288724463616754155605472413995889913370678322948638851965593489442073516670990136699735494228110116333073024481523584346821253679005022815575479107459056646337694978402758476752863526905053430424262246998794952223053164749335722216852209789608401080800802554528999012515471636847094429928487617722859906372805826681413871310633900669676765564700419836697744648550233700576089547845339423846207083272073868613812470304235206779964428626744332243133374560110545307523459727112532639157341776971568617334642497194369913616642160854915586049887810964378117976684690484087363664681523666731839838470132818778418216430349506064252626010135134375732046388793877936895740227630310853230336299770766568496259781438373472330777596242581288946138948167160923001302802539727783186059620248172930332649211510497327081183906529147981985389043561298270977204472928607940900342751768611998701172781175944034326437248881638068857168764533914381248985925531242842822952564271797572658399772432997405872906943355132232649991775285106076946799808700822114120048051582053476877096835677066365320231403910631687060869537895058197312954487804321472675086338252659665491661552927322391585964418454169941089135403589207103442805737261246931951528018363204653977387886583962611313803430314208558567989893976789983702183566930979898489180608473723255911987041626010488631863410355967456389677413340103122300280827736837984343459080707626831587425072320000005474887135046951657556960642501915949822850942061525161339842939888582695805652005845360657380784760149014124634811647734243481249416516409302259847632818615474935063200383752414499172138157467635913965251143642550696591749968040317289899972206739238157505822899657031437625407165231181294109783610465097076196682619115657300169002296311737064128142974817080045927625410936393654048691013266127320675881754857685722207252745165337902044374716494953714446698746847691705834552987761702528583754655520167669012273348199021048181342744697846510302416733022065638908898319066338072102752192627008640260133936458764230528219584419341450867305292342529255441207599135667570135962588113369228040536283488294569814331460506032387592249719301017389415123755713159423023359887344545111492199823931789296319434758052785398962733917743472485670312167875962834794765786988588575932144070837972638779110845522268521050884990899950932446204988955325777096007939881862593302849694088739903732597482218698965976605704737159359235668094073515352810698132031529749373572189788382739870117618744931631836024290431327845435076401029514329630311570985581516559893758976815824902522492546324680335502419867591679726965666207264453598134008316557)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [571203542524704830629026894862800896043954777632536387663378965764580573273449550218624757426959125947935,4679299420362381972512490756542286675356571700108447829279098018762014276041481613121926756263844952892614270,8511596061657441118791195106573080328568860039500404464136236787550216339863567961729886004029192,8511596061657441118791195106573080327363509380747196773409905439006928423018820358902043121919807,111831704900593142378204991918089702036151312418984259605107941516818861027395320009125739843777832772,2308629783948007654058727977589976358725448,8511596061657441118791195106573080327363509380747196193579627947160988572046673607346097905313660,55319334145256929622597838749939610964613905529326314425293288634827831408986294384725287013065164689207418005387,8511596061657441118791195106573080327363509380747196818071286863497096016875674448884577547167628,3307929332865723845060753663886,4489115818083072161880500730770553567023034188913375705096797041043343,4489115818083072161882327295579551856136779938128518180080991508473744,28640000446691407926737212919949202,159517501897453104243448244094044120979,115652978036546043110940516345319958420,15578128661938108499887153810417558,139215747694237733052513783622572686072097215195098,8511596061657441118791195106640483489459727369917136862946855226787837642646016518937601533650929,38332820851607812566138118262781563964075612220422699568641164973089316462663567270142533630861447416187084449779,8511596061657441118791195106573080327363509380747196773409905439007057168782906038450632630839287,8511596061657441118791195106573080330175798083759394739748978943061572213595730826792322975508475,38332820851612461074809101277890821491308178934849021200620006532790652183424868594932859572040297065266148386815]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 50818618939572209142169814014931293028616483553490520417658213372914807279406472294465799429602896705008633677895402266134983279558116415038064562108947826748768033479578785372243453637309453151307477802591246265560963380412760195418219550064051859499966393220924840611047673945697802237691292570618206184531923458102098857539269375960385820087811606643609696743476805498554650947621140313104282517522811845671794551157449137765590604199689966493599253609717488015536889243057115268995919420648191472633243741062234576616542695552577901482459649573969893249878151827175371120314098518874449738957835104559301331725947501057568293549514457065922366752129356416118379816730447405666413634851212273954557347053889351317917165516431890912269284611947962812459273105729240656572720631602918095113387099322153153585865181689802638384952592004331386827850933631689761150693382419480989368719411594021025548141641733201125012554685018254302445930501973241688062546764145280479219819517710432368094079206194930424683152289264599751301959586638057037423555337949202254457177642259603902320928226570204128491721314090653980304972654301838683596421731756738019996993998061743104438721100412773469374496112542980519355016025464763170223138958989951866986390904818187770743518713010657714495607267827767944463675763246103049299260915428531147060531032637743399984544124137719467613913120404531549323947473486844036142490772128981976006368199040584779870371215300868519990722945366493999132009464724785414045214924987228118054814304951455296333969512092234422060576493505660172523365054855936184704796481106147853695716970833914184783345807155353622648799446481346115860678758715848518879700928940442445617760458008091245124341281776498331030723157270066660778372032321284715371477897908658462017432525654713903115061661373161331187273426279216279004269031888026709651779014608297028397668355385954568254852540386275073170253259463406465887645545550390317872937635609602628081401086279789232655635982194976372732840174277472920680462861276442085303071636965509210557609816404709619501177510171801022309092357555633704717731559733474194233219443193983181397407650246766538433801783267843610224430133443057642129810338716013191816011889698594018576005190456986215525630661212998258604215895543555560326090094065219470739746752902470035191122784835076927952593162719577021187205786960396131611766966878297740678358433942289402439446938225075082026332546143963512086056028831360915626869831062238408484109633788984374169333589399305608036750645208748277016609054694859334580304977900040017134771162847362782495714954811273099179930025141660426498273288944255796270195474525165754052589024960042447171871857286199545828147555814582773918845631739468762837262921576601668782131589503096772863046898702554251519954860056882738585795784148826896978780666156703444828671262368791072331841604844295057753423187063408539470996165353925756661797340870144)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [126832664931676404458153174915508632769636949609923306011850058236614340094111732744694241]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 482 s12 10240 (Replay.Compact.unpack 482 10240 447002832994581705405528716108273549535300021417182284280864602427958207990349696051668717907995176773160361870560770472599176599946280325614224326695838584747464726861337078059456883325927925366795093770337777624489882181652922689203753557299298251097568218719552230905840435118915653515630113139276396036538462564769202492994734839494950324967775454477730881490372173722299257604780553428684048128452838442726388554214711329741979299475933624764454807662956705599874067423871370242922974451656595788682210162381377569256441477466986293289364047229791343859359084943844761568870465150138693491732928077810826328457968633936234117522311183021950099469370617737627225135650795017690608153613319140665481871242333145412409510785735273675130308396831656634174643968627256418574011543892547046293624758904607478234713324806339774639434860945650410336544927555851393579311935570489966690030589961204739483444512382828536711398464269603212535192278991368364325349978712387159500156614488514777631466316424622667422577820173707106166142692089498152250464540611758288715877979935578241237629265191347099273068473637422617689135719506364425091546762232505209174001587812932319704725784037294248800202489398775205794853433446185427176222206001018370077185212124894665600604102858646742300515034235338130370215962571997260764746816601458508251197272534329210075303437912948129377743486403799372811551342622051234251398513562611454799731754441913495082764910973541014207158476429508252273805085675769448914048661546828367444613181298675234774054927972743272936055137458112976905155185405323334762643382745167144408146199622899425023326439526979460926370484726473887104467540564142165763676236922097962823802898560895268170295447204426988526777829706245426733732674276818585100684615040824585498450868353081977770254668206861709363445280263286118238256827267314031050130983272066547054286309583507414863835858952204821094995646821077320442035265363984935967260989688277525451434721082787507127480519616981154730649316472733369171017302320209567885649482806758651781660929825783189237441145426917933475052422550501373230675884831580188109945369727217039592679817016018749014248538372208462572910468344630139542973383331902031170939406133990443085263834764642857428684601271228301555649637583211533354314288490465327452437419509058590883338300193746811334177944227567524614559328728925966040663681750208042678266136675613982984230526491745495471345066796953377643609615762011885413683598264054940560035714179236694965870397282045255339845934338058205032496234700798881070408391213008108600146538271160589176821467195095023565972451957129259486026928709105862892661793282874572145855286913579118536964285977719134793548811093696158936644007695335414937619812773309272936849372)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61966860498547015211501180819026115208943516246053879254038835532393441787912 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))) 10721
  rw [show get s13 10721 = 61966860498547015211501180819026115208943516246053879254038835532393441787912 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61966860498547015211501180819026115208943516246053879254038835532393441787912)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61966860498547015211501180819026115208943516246053879254038835532393441787912 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61966860498547015211501180819026115208943516246053879254038835532393441787912 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=77 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b38,b48,b49,b60,b61,b62,b65,b76,b77,b84,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have b8 : total t p u 8 = true := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
