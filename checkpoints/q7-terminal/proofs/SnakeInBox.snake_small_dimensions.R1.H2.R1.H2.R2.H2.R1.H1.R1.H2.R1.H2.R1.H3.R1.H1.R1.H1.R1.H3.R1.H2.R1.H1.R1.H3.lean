import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4243715)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 21441080778755) (.fork (leaf 12645390409731) (leaf 21442020302851))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40134925950981) (leaf 40134926082057)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 668530540958528860065840054278))) (.fork (leaf 4260111) (.fork (leaf 14844816416771) (leaf 14844950634499))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28039358603267) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 64327134912533)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 47830433718279))) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 4260119) (leaf 693292364427837485998026162184))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 4260121)))) (.fork (.fork (leaf 4325657) (.fork (leaf 698225385127853240133640929290) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 17044242358287) (leaf 34636696870935))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 25841275035655) (leaf 56628003282983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92915779313703) (leaf 92915779313701)) (.fork (leaf 92915779379241) (.fork (leaf 92915779313673) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978543932467369525284))) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4309289) (leaf 95110776053797))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 52, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 52, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [24, 52, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 742816011366238556284191539212) (leaf 742816011366238556284191588388)) (.fork (leaf 742816009595297080363077369868) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060085868192602603558) (.fork (leaf 4260143) (leaf 4309295))) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 4325683) (leaf 4358451))) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 762625468075538427215415115796) (.fork (leaf 4276533) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 32439015923739) (.fork (leaf 35738222026797) (leaf 68723839311931)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 69823350956079) (leaf 69823350956063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106107234672701) (leaf 106107234672689)) (.fork (leaf 106107234672673) (.fork (leaf 106107234656313) (leaf 106107234656289)))) (.fork (.fork (leaf 106107234623521) (.fork (leaf 106111529656353) (leaf 792320313167227029817276104736))) (.fork (leaf 4292929) (.fork (leaf 54430456635395) (leaf 54430590853123))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46734143692805) (leaf 48933972287557)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (leaf 4309321) (.fork (leaf 831958574674898568059919368208) (leaf 4309329))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46734814781461) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863303177095435342177665044) (leaf 66528305946709)))) (.fork (.fork (leaf 68727329235029) (.fork (leaf 47834326425623) (leaf 846815668756377456688769843222))) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 48934106603593) (leaf 66526426882133))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 68725718556701) (.fork (leaf 69825364418591) (leaf 4366867))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 886434585716887172541300916262) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4334095) (leaf 64329148555315)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 69827109511255) (leaf 931005867666333555936184696888))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4301323) (leaf 4325753))) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))) (.fork (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997233119347))) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4268551)) (.fork (leaf 69827243728991) (.fork (leaf 945862961526514563876414799934) (leaf 4325759)))) (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023808577) (leaf 70926889590849))) (.fork (leaf 74225961426947) (.fork (leaf 89619258433539) (leaf 107211444477955))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))) (.fork (leaf 77524764762243) (.fork (leaf 90718904295555) (leaf 81923079708803))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 970605443289509498214958530568) (leaf 4424073)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 95117487743109))) (.fork (leaf 95118293082253) (.fork (leaf 980510172677204124230803816460) (leaf 4424077))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 66, 78, 86, 102, 6] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4505997) (.fork (leaf 4538765) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 4407695))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489615) (leaf 4505999)) (.fork (leaf 88520417976457) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 1000319630567095617528907464724) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 118209782145159) (leaf 1005271995260933923337441165334))) (.fork (leaf 135804115935383) (.fork (leaf 4407703) (leaf 4522391))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 87421711769627) (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410))) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4571547) (.fork (leaf 86322065875085) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 87421577519247))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 94] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 94, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 123708011454623) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 1039938548413040041170150916132) (.fork (leaf 1039938548117874121592288608292) (leaf 4424101)))) (.fork (.fork (leaf 4506021) (.fork (leaf 4555173) (leaf 100617059377319))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 90, 114] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 86, 90, 66, 114, 18] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 86, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 1044890912811712427400822308902)) (.fork (leaf 4407719) (.fork (leaf 4555175) (leaf 128104447402025)))) (.fork (.fork (leaf 128104447385737) (.fork (leaf 128104447385641) (leaf 101716168089641))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277505555235159850156072))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 116, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 116, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049843277800734667185996464264) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 103915459813421))) (.fork (leaf 1059748007188411278802929418284) (.fork (leaf 131403384938639) (leaf 1064700371882249584611597336622))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 94, 70, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 102816619602099) (leaf 1074605100974796305447552958514))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [96, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 105015642841239) (leaf 135802505322663))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 136902151184567))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553))) (.fork (leaf 103916399648923) (.fork (leaf 138001260109979) (leaf 106115557187765)))) (.fork (.fork (leaf 139101174472891) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 139101174472877) (leaf 139101174472861))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 89, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 78] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 78, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691421761) (leaf 106115691323457)))) (.fork (.fork (leaf 106115691192385) (.fork (leaf 141300197695553) (leaf 106114751668289))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 4424129) (leaf 4489665))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 128, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 80, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 1119166712108040132263515553860) (leaf 4473285))) (.fork (leaf 4506053) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441666247) (leaf 4506055)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 1129071441495734758279361364104))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506057) (leaf 122609439662223)) (.fork (leaf 131405532684431) (.fork (leaf 131406606491791) (leaf 132507191877839)))) (.fork (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 132506252353743))) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 123710025179351) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 136904298930377) (leaf 1168690358493065901385463300184))) (.fork (leaf 4587993) (.fork (leaf 122610379350171) (leaf 139103322218715))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103322218653) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4522461) (.fork (leaf 4587997) (leaf 123710025195727))) (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4538847)))) (.fork (.fork (leaf 4587999) (.fork (leaf 123710025212121) (leaf 1188499817268446144018875940960))) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 4424161))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 133606166782051) (leaf 1193447346517305449837751713954))) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 128108474425541))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 82] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131407546245347) (leaf 138004750229731)) (.fork (leaf 132507057873069) (.fork (leaf 139104396091621) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 1218209169728260570747894071404) (leaf 4489709))) (.fork (leaf 4555245) (.fork (leaf 132507192090831) (leaf 132507192058063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 118 [117, 114, 126, 102, 86, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 4489711)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228113899115955198964373258352) (leaf 4424177))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))) (.fork (.fork (leaf 135806129692899) (.fork (leaf 135805995344051) (leaf 138005018599603))) (.fork (leaf 139104933028083) (.fork (leaf 136905641320629) (leaf 139104664576181))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104933028021) (leaf 139104664461493)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 136905775538359) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 1242968575382764907675556429942) (leaf 4522487))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641238745) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4473337))) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4588025))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163835)))) (.fork (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 139105067180253))) (.fork (leaf 139104664527069) (.fork (leaf 139104127525053) (leaf 1257824460501553204927940493436))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 118, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [118, 110, 94] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4432411) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1089541))) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1433647) (.fork (leaf 1466419) (leaf 1482805))) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1613893))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 22 (by decide)),⟨(Wedge.Fifth.gone h fit 24 (by decide)),(Wedge.Fifth.gone h fit 25 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1630279) (leaf 1712209)) (.fork (leaf 1761367) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455))) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 42 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 110512260587561) (.fork (leaf 138000051691561) (leaf 138002199175241))) (.fork (leaf 9664815120) (.fork (leaf 11677319179) (leaf 13690830859))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 19 35 (by decide)),⟨(uniqueC h sub rfl (by decide) 19 60 (by decide)),(uniqueC h sub rfl (by decide) 35 60 (by decide))⟩⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691347020) (leaf 15033524320)) (.fork (leaf 83572547584016) (.fork (leaf 112159850332176) (leaf 10200743955)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176))))) :=
  ⟨⟨⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 1 47 0 (by decide))⟩,⟨(jointC h 7 0 11 0 (by decide)),⟨(jointC h 7 0 37 0 (by decide)),(jointC h 8 0 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 37 0 (by decide)),⟨(jointC h 8 1 37 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩,⟨(jointC h 11 0 19 0 (by decide)),⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087473688) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 117657945423896) (leaf 136349643374616)))) (.fork (.fork (leaf 138548666662936) (.fork (leaf 11274616867) (leaf 12080930868))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362632278))))) :=
  ⟨⟨⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 37 0 (by decide))⟩,⟨(jointC h 11 0 38 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 61 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨(jointC h 16 0 37 0 (by decide)),⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 112161460944936) (.fork (leaf 136350717116456) (leaf 112161729380396)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 13087703092))) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 117659824472116))))) :=
  ⟨⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 19 0 37 0 (by decide)),⟨(jointC h 19 0 59 0 (by decide)),(jointC h 21 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138550545711156) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14362894422) (leaf 16644595832))) (.fork (leaf 16913031292) (.fork (leaf 112163608428616) (leaf 113263388508236))))) :=
  ⟨⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 35 0 37 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117661435084876) (.fork (leaf 123158993305676) (leaf 136353133035596))) (.fork (leaf 138552156323916) (.fork (leaf 138553498501216) (leaf 2301963)))) (.fork (.fork (leaf 2482187) (.fork (leaf 3088395) (leaf 3285131))) (.fork (leaf 3481739) (.fork (leaf 3580043) (leaf 3596427))))) :=
  ⟨⟨⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 47 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩⟩,⟨(jointC h 37 0 61 0 (by decide)),⟨(jointC h 47 0 61 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099)))) (.fork (.fork (leaf 33891155984) (.fork (leaf 2301971) (leaf 2482195))) (.fork (leaf 2531347) (.fork (leaf 3088403) (leaf 3285139))))) :=
  ⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 8 0 11 0 (by decide)),(endpointC h 8 0 22 0 (by decide))⟩⟩,⟨(endpointC h 8 0 25 0 (by decide)),⟨(endpointC h 8 0 59 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678355) (leaf 20335231000)) (.fork (leaf 25301286936) (.fork (leaf 25703940120) (leaf 26911899672)))) (.fork (.fork (leaf 28522512408) (.fork (leaf 33354350616) (leaf 2301987))) (.fork (leaf 2302115) (.fork (leaf 2433059) (leaf 2465827))))) :=
  ⟨⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 59 0 (by decide)),⟨(endpointC h 11 0 62 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 19 1 (by decide)),⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩,⟨(endpointC h 16 1 11 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2465955) (leaf 2482211)) (.fork (leaf 2629667) (.fork (leaf 2793635) (leaf 3088419)))) (.fork (.fork (leaf 3088547) (.fork (leaf 3285155) (leaf 3481763))) (.fork (leaf 3580067) (.fork (leaf 3596451) (leaf 3678371))))) :=
  ⟨⟨⟨(endpointC h 16 1 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 41 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 59 0 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3743907) (.fork (leaf 3940515) (leaf 4071587))) (.fork (leaf 4137123) (.fork (leaf 26912030760) (leaf 32280739880)))) (.fork (.fork (leaf 33354481704) (.fork (leaf 26912145462) (leaf 28522758198))) (.fork (leaf 2302019) (.fork (leaf 2302147) (leaf 2482243))))) :=
  ⟨⟨⟨(endpointC h 16 1 35 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩,⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 1 11 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695235) (leaf 3088451)) (.fork (leaf 3088579) (.fork (leaf 3137731) (leaf 3285187)))) (.fork (.fork (leaf 3481795) (.fork (leaf 3580099) (leaf 3596483))) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3940547))))) :=
  ⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 1 59 0 (by decide)),⟨(endpointC h 32 1 62 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 26 1 (by decide))⟩⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 25301680200) (.fork (leaf 18859262028) (leaf 19933003852)))) (.fork (.fork (leaf 20201439308) (.fork (leaf 20335657036) (leaf 20738310220))) (.fork (leaf 21543616588) (.fork (leaf 22080487500) (leaf 22885793868))))) :=
  ⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 35 0 59 0 (by decide)),⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 21 0 (by decide)),⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩⟩,⟨(endpointC h 37 0 31 0 (by decide)),⟨(endpointC h 37 0 35 0 (by decide)),(endpointC h 37 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23020011596) (leaf 24093753420)) (.fork (leaf 25301712972) (.fork (leaf 25570148428) (leaf 25704366156)))) (.fork (.fork (leaf 26912325708) (.fork (leaf 28522938444) (leaf 28791373900))) (.fork (leaf 28925591628) (.fork (leaf 29328244812) (leaf 29462462540))))) :=
  ⟨⟨⟨(endpointC h 37 0 42 0 (by decide)),(endpointC h 37 0 50 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),⟨(endpointC h 37 0 61 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 7 1 (by decide)),⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 21 1 (by decide))⟩⟩,⟨(endpointC h 37 0 22 1 (by decide)),⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133551180) (.fork (leaf 32281034828) (leaf 33354776652))) (.fork (leaf 33891647564) (.fork (leaf 34160083020) (leaf 25301729358)))) (.fork (.fork (leaf 25704382542) (.fork (leaf 20335738966) (leaf 20738392150))) (.fork (leaf 26912407638) (.fork (leaf 28523020374) (leaf 25302106236))))) :=
  ⟨⟨⟨(endpointC h 37 0 31 1 (by decide)),⟨(endpointC h 37 0 47 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩,⟨(endpointC h 37 0 59 1 (by decide)),⟨(endpointC h 37 0 61 1 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 62 0 (by decide)),⟨(endpointC h 42 0 22 0 (by decide)),(endpointC h 42 0 25 0 (by decide))⟩⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4243715)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 21441080778755) (.fork (leaf 12645390409731) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40134925950981) (leaf 40134926082057)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 668530540958528860065840054278))) (.fork (leaf 4260111) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 64327134912533)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 47830433718279))) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 4260119) (leaf 693292364427837485998026162184))))) (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 4260121)))) (.fork (.fork (leaf 4325657) (.fork (leaf 698225385127853240133640929290) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 17044242358287) (leaf 34636696870935))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 92915779313703) (leaf 92915779313701)) (.fork (leaf 92915779379241) (.fork (leaf 92915779313673) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978543932467369525284))) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4309289) (leaf 95110776053797)))))) (.fork (.fork (.fork (.fork (leaf 742816011366238556284191539212) (leaf 742816011366238556284191588388)) (.fork (leaf 742816009595297080363077369868) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060085868192602603558) (.fork (leaf 4260143) (leaf 4309295))) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 4325683) (leaf 4358451))) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 762625468075538427215415115796) (.fork (leaf 4276533) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 32439015923739) (.fork (leaf 35738222026797) (leaf 68723839311931)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 106107234672701) (leaf 106107234672689)) (.fork (leaf 106107234672673) (.fork (leaf 106107234656313) (leaf 106107234656289)))) (.fork (.fork (leaf 106107234623521) (.fork (leaf 106111529656353) (leaf 792320313167227029817276104736))) (.fork (leaf 4292929) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 48933972287557)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (leaf 4309321) (.fork (leaf 831958574674898568059919368208) (leaf 4309329))))) (.fork (.fork (.fork (leaf 46734814781461) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863303177095435342177665044) (leaf 66528305946709)))) (.fork (.fork (leaf 68727329235029) (.fork (leaf 47834326425623) (leaf 846815668756377456688769843222))) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 48934106603593) (leaf 66526426882133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 68725718556701) (.fork (leaf 69825364418591) (leaf 4366867))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 886434585716887172541300916262) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 64329148555315)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 69827109511255) (leaf 931005867666333555936184696888))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4301323) (leaf 4325753))) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))) (.fork (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997233119347))) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4268551)) (.fork (leaf 69827243728991) (.fork (leaf 945862961526514563876414799934) (leaf 4325759)))) (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023808577) (leaf 70926889590849))) (.fork (leaf 74225961426947) (.fork (leaf 89619258433539) (leaf 107211444477955))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))) (.fork (leaf 77524764762243) (.fork (leaf 90718904295555) (leaf 81923079708803)))))) (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 970605443289509498214958530568) (leaf 4424073)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 95117487743109))) (.fork (leaf 95118293082253) (.fork (leaf 980510172677204124230803816460) (leaf 4424077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4505997) (.fork (leaf 4538765) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4505999)) (.fork (leaf 88520417976457) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 1000319630567095617528907464724) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 118209782145159) (leaf 1005271995260933923337441165334))) (.fork (leaf 135804115935383) (.fork (leaf 4407703) (leaf 4522391))))) (.fork (.fork (.fork (leaf 87421711769627) (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410))) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4571547) (.fork (leaf 86322065875085) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 87421577519247)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 123708011454623) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 1039938548413040041170150916132) (.fork (leaf 1039938548117874121592288608292) (leaf 4424101)))) (.fork (.fork (leaf 4506021) (.fork (leaf 4555173) (leaf 100617059377319))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903)))))) (.fork (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 1044890912811712427400822308902)) (.fork (leaf 4407719) (.fork (leaf 4555175) (leaf 128104447402025)))) (.fork (.fork (leaf 128104447385737) (.fork (leaf 128104447385641) (leaf 101716168089641))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049843277800734667185996464264) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 103915459813421))) (.fork (leaf 1059748007188411278802929418284) (.fork (leaf 131403384938639) (leaf 1064700371882249584611597336622))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 102816619602099) (leaf 1074605100974796305447552958514))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 105015642841239) (leaf 135802505322663)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553))) (.fork (leaf 103916399648923) (.fork (leaf 138001260109979) (leaf 106115557187765)))) (.fork (.fork (leaf 139101174472891) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 139101174472877) (leaf 139101174472861)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691421761) (leaf 106115691323457)))) (.fork (.fork (leaf 106115691192385) (.fork (leaf 141300197695553) (leaf 106114751668289))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 4424129) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 1119166712108040132263515553860) (leaf 4473285))) (.fork (leaf 4506053) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)))))) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4506055)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 1129071441495734758279361364104))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 122609439662223)) (.fork (leaf 131405532684431) (.fork (leaf 131406606491791) (leaf 132507191877839)))) (.fork (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 132506252353743))) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 123710025179351) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 136904298930377) (leaf 1168690358493065901385463300184))) (.fork (leaf 4587993) (.fork (leaf 122610379350171) (leaf 139103322218715))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4522461) (.fork (leaf 4587997) (leaf 123710025195727))) (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375)))))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4538847)))) (.fork (.fork (leaf 4587999) (.fork (leaf 123710025212121) (leaf 1188499817268446144018875940960))) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 133606166782051) (leaf 1193447346517305449837751713954))) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 128108474425541))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 131407546245347) (leaf 138004750229731)) (.fork (leaf 132507057873069) (.fork (leaf 139104396091621) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 1218209169728260570747894071404) (leaf 4489709))) (.fork (leaf 4555245) (.fork (leaf 132507192090831) (leaf 132507192058063)))))) (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 4489711)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228113899115955198964373258352) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))) (.fork (.fork (leaf 135806129692899) (.fork (leaf 135805995344051) (leaf 138005018599603))) (.fork (leaf 139104933028083) (.fork (leaf 136905641320629) (leaf 139104664576181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 139104664461493)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 136905775538359) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 1242968575382764907675556429942) (leaf 4522487))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4473337))) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4588025)))))) (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163835)))) (.fork (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 139105067180253))) (.fork (leaf 139104664527069) (.fork (leaf 139104127525053) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4432411) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1089541))) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1433647) (.fork (leaf 1466419) (leaf 1482805))) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1613893))))) (.fork (.fork (.fork (leaf 1630279) (leaf 1712209)) (.fork (leaf 1761367) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455))) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 110512260587561) (.fork (leaf 138000051691561) (leaf 138002199175241))) (.fork (leaf 9664815120) (.fork (leaf 11677319179) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 15033524320)) (.fork (leaf 83572547584016) (.fork (leaf 112159850332176) (leaf 10200743955)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 117657945423896) (leaf 136349643374616)))) (.fork (.fork (leaf 138548666662936) (.fork (leaf 11274616867) (leaf 12080930868))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362632278))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 112161460944936) (.fork (leaf 136350717116456) (leaf 112161729380396)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 13087703092))) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 117659824472116)))))) (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14362894422) (leaf 16644595832))) (.fork (leaf 16913031292) (.fork (leaf 112163608428616) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 117661435084876) (.fork (leaf 123158993305676) (leaf 136353133035596))) (.fork (leaf 138552156323916) (.fork (leaf 138553498501216) (leaf 2301963)))) (.fork (.fork (leaf 2482187) (.fork (leaf 3088395) (leaf 3285131))) (.fork (leaf 3481739) (.fork (leaf 3580043) (leaf 3596427)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099)))) (.fork (.fork (leaf 33891155984) (.fork (leaf 2301971) (leaf 2482195))) (.fork (leaf 2531347) (.fork (leaf 3088403) (leaf 3285139))))) (.fork (.fork (.fork (leaf 3678355) (leaf 20335231000)) (.fork (leaf 25301286936) (.fork (leaf 25703940120) (leaf 26911899672)))) (.fork (.fork (leaf 28522512408) (.fork (leaf 33354350616) (leaf 2301987))) (.fork (leaf 2302115) (.fork (leaf 2433059) (leaf 2465827)))))) (.fork (.fork (.fork (.fork (leaf 2465955) (leaf 2482211)) (.fork (leaf 2629667) (.fork (leaf 2793635) (leaf 3088419)))) (.fork (.fork (leaf 3088547) (.fork (leaf 3285155) (leaf 3481763))) (.fork (leaf 3580067) (.fork (leaf 3596451) (leaf 3678371))))) (.fork (.fork (.fork (leaf 3743907) (.fork (leaf 3940515) (leaf 4071587))) (.fork (leaf 4137123) (.fork (leaf 26912030760) (leaf 32280739880)))) (.fork (.fork (leaf 33354481704) (.fork (leaf 26912145462) (leaf 28522758198))) (.fork (leaf 2302019) (.fork (leaf 2302147) (leaf 2482243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2695235) (leaf 3088451)) (.fork (leaf 3088579) (.fork (leaf 3137731) (leaf 3285187)))) (.fork (.fork (leaf 3481795) (.fork (leaf 3580099) (leaf 3596483))) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3940547))))) (.fork (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 25301680200) (.fork (leaf 18859262028) (leaf 19933003852)))) (.fork (.fork (leaf 20201439308) (.fork (leaf 20335657036) (leaf 20738310220))) (.fork (leaf 21543616588) (.fork (leaf 22080487500) (leaf 22885793868)))))) (.fork (.fork (.fork (.fork (leaf 23020011596) (leaf 24093753420)) (.fork (leaf 25301712972) (.fork (leaf 25570148428) (leaf 25704366156)))) (.fork (.fork (leaf 26912325708) (.fork (leaf 28522938444) (leaf 28791373900))) (.fork (leaf 28925591628) (.fork (leaf 29328244812) (leaf 29462462540))))) (.fork (.fork (.fork (leaf 30133551180) (.fork (leaf 32281034828) (leaf 33354776652))) (.fork (leaf 33891647564) (.fork (leaf 34160083020) (leaf 25301729358)))) (.fork (.fork (leaf 25704382542) (.fork (leaf 20335738966) (leaf 20738392150))) (.fork (leaf 26912407638) (.fork (leaf 28523020374) (leaf 25302106236)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159173344405303521547842500169728,42512821916204311943080085215842316,1785934792839017557938628384321845416169486,43242988661935772078342186262138899,32886730854116157514563312765433374896712696565782,41657524977320113908159717963498964063937754140698,329669314529127008725412001644814012444,281816538684217463692261211692680351774,36997412993723310739679069849522208,2482854356379633716879521322909747768463395,265863855316467392913848121517423464485,45110475893359959425771834543509553,43812540278438790198256112732475446,1633483645677465335101701452041166331973688,4318229862674610502618921439303,42918232394773811676058716882440268,265863855316467392913848121516618158160,265862475864986437616253342092771201106,40242836246227191659959081829175396,32778473712451618886549591495676005,145237971046,147386044519,186107578935543724132006104037534732393,265862475865004573717246924568182394989,196739374185465904240987789000708427892,146311647352,196739374185455022727911539234283032698,148457951355,329669314529127012709926804134576001150,40729594278142440278533253914792066,303082807254493345407579024947864146051,281815159004980933183250920594776264837,359572725227535130704853184414478635143,148459786376,367548093202244625942276026776160702602,26612502229794678671862617197514892,147387617422,148461097103,265862476112593792714022118791179669648,303081509170366727872543827391292903570,265863855316467392914352535669999931539,24016036887874255726649669692133524,45516262685145530513867681840500887,32453905637567794908869738300444824,265862475864986437616289366491743654042,265862476112593790500142602972738097307,30505982130226771147785024806064285,364226159126784361067936842403805532324,366884615118354192813744456524366221478,45434994447018386152554990564085929,42269195287456958222492404841287850,145236660395,145237446828,145236922541,145237840046,145239806127,359573861141537155512773517692824326320,43893531317140859200334999466348721,146310336690,146313744563,146310598836,146312958133,362231181219104962450660798535039324342,140938743991,42593713841115384949275560861864120,42594189297145527381072347183255737,142012092602,142012289211,142013141180,142013403325,147385389246,147384996031,147385913536,147384340673,147385323714,364889637210674794196468412655600013507,44542568424457712653901311507501252,148457885893,148459720902,148457820359,148458606792,148458737865,148459655370,44867086978116139380684467528077515,149534249164,149531562189,149531693262,370206549193814457688083640896721391823,372865005185384289433891255017282080976,372866141099386314241811588295627772113,42513198258443458378993460449382610,10385237520852339916978208663146707,135591640916524621905897586804971802836,152877771130250299422107061120662704341,44461577385755643651822424773628118,44786095939414070378605580794204375,45110614493072497105388736814780632,20771099043283620086169228716380377,20771118853951321331077884498940123,170157735818314955804325291916330930396,2248360270018182584582919164126,2363087593648088539325315660521130061861087,32940752796321755963935145828159712,35212659970503675551736064748425441,36672854840491327065958419338989794,34076795542902018729905407094001891,3327718239459457803828832243940,4991683760158820860556136419557,4991683760158820886948710453478,4991683760158784831759117455592,4734189810298395324043813130474,3763492480381300689683561189611,4318229862674610502622679535852,4318162162238362223233834029293,3783299521305050712456902414575,40891804018024022215632043527377136,2990996125904086208419263090930,2990996125904086208418188562675,34888101789465364865018655418028276,4892646137688395506226247962870,3387146613719590219267166638327,3387117599499919468166973690104,3050424501049698372594478747900,2674044785497858175912212893949,3030615042274309120559030014207,4952064843050818288247934423299,4714380351523042100809141457156,4872836678913042282991576289541,3723878398533908730527935631622,4674761433972263605541853204744,3723878398533872701730916667658,5031297842006212819711761977611,2990996125904086208419262304526,34725991123470780792301148217676048,40242687682544654353612947718672657,186104251976636278052704415003095798034,30506001937267399695828636403503379,24016036887874255690620872673104148,3723878398533908730527130325269,265865153450103148359149781719745827094,421290148351801258304130814917180045767991633639262719987810734359,281815159173344405303593612030386639129,32129357338286624995003155664179482,281815159173344405303521543444454740253,199398154735203475227950520508493467935,27586176753566502289896292148351266,3724019843887875353464639590691,35374939035030409237403622839521573,30506011840787713996911622384947495,2156197240704890740872139947503020084171049,2983740695566686850409275156321851815629099,16876708003264511321536722106847534,724429103592760930811696495538710682568077868924277039,3836087548218650282393803440915119821295817009,18824324472458768444223765541556532,13630809339458528983141885960884535,264535763185106448378442290108093796666,40323450844755611168330912673173822,15659525655501925509137795014299970,372869223916712185379254196086609285444,3138748439698822351143627207897035612669799578315847209288,281148273476225094203528567857938305353,34238985495088146722386423364817226,32291804823107943934244923040174413,7224068506856296782,285803329997961643813541717330058842450,36835133924361464179372770690437459,40891873363220617767842298336121173,24016036887874255834744861137047896,37078265308171343900499352467411290,34076706411218009645000869032333659,3836087548219055970208420950206956899867398492,35375028172757866882937933631492446,12332576616512441276819301631889761,44715231907040337170794,55635704398676391727470,35537218124944732582975341588058480,416363076323669867241432851052499955641387662377330029354109243764,36601366995458328400247,30505982130226771093697846395572600,581523426735184633529766266,1311150396241043567644697851137967753958573645307253116,24989077542822864908519854834487677,30506011848043777960028201499234687,263868309531021187855779076074293825920,3005542029675477027045394723999870508994947,265862476033328148629048984453708779909,2613538739339776394350457057030856751714695,218009618266481635195227166917913645448,5934523216631897545209417691522471569640767526808588784010,3763633925145079588652616389003,380176407275923842260080016913644009504578146004177296,30992779767755925355850484384502163,319035490404372015228848794768568750484,319035490404374432932769940856003105174,30506011840787713942842038577435033,30830530399283615249887734573732250,30830530399284353119650682955796891,922001469096855256270232323756314598738918781214921117,4179574539400897930092743856542,709452363958215801033538591137361085743497923059388832,40891873363220765341790485939491233,32453915510862602247805088911626659,329669314529118549048597859022709199268,1197406839241792231201749461414995972369844070332764582,1393956766030548562753812837915250739646888,329669071140214186298528804108712284585,281815159173355286669023840620934074794,11240909647793338245559957897831933917141209515,329669314529129430118718006656287379884,319035490404374433523083748017005662637,112549274669588176191760116055512861683741614477743,6154882267792998118155890910144099388672193548376363831732,329668097535028354859142040314178965942,32453915510862602248077768600818103,30506011840789780032247877854728634,184166245466987527707668448957139101836551691112891,319035490404374433523065733618496180668,40891804032532165086690102686552509,48615614190648138289057484052124578641651315883635753097761214,44173980789636099808146605824831021436793938770371688535207907963611648448,24502240267035117713557343269491137,24502408681282565147809607997395394,3114405128404368115794575498863618333190184312272526315971,32453905607342287965035601620111813,319035490681676628510171963126449181127,5934523216631897545209418259677528479744615452311449637320,35375028240459041073037861139911113,11240778963411919546183562900745155654927651275,2177966009133472012568690941952080027849164,265865153628345960063431576791345009101,265865153628366514163547994210236142032,50824933244312268166190009345195786302457593373257646274384338,16876708003264511321536723452793301,4209242778346888858242749174232,610537646405935733722714586,766322315625570535218623287526742529255565781394395611,35617931778022797402307016784220637,50825423756639865341094786897528080383617032819811070985507294,30506011840787713942824443169247713,281815159173344406336665323354186846690,186104251986539797038443574929431728615,2853011780385303424781479387309118018884072,1197407569992621785689112292567490223501408153194992106,40242836246231324739646833957540332,30506001937267399695828636403012077,30505982130226771093715440998060527,281815159094116243527199037386030060017,30506011848043778176200975827374579,30921872737681517827215728850833937265437358264468248197789184503629058548,4199315081582879372452476129783,30505982130228837183121280275845625,329669314647975300667699495114605335035,319035490642062547843209503895595258364,4318229862674610502618917278205,682522369859520052772965355412429276765094554460623358,4318229862674610502622675374591]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 411871126328466219514894080210716310129744030103959536161146170870262160077309833067444997618022894767786299816298950399605024869268100308782892504647615204018837448135876963597096462757952048490422594112020212529115502238344992178075320894237064799183923123339720082375289772643990351210786817580182426774365931310765066219089741332942254715909616732269547215167242343016137255413434425439911379773209615887359546390643316195131756571132174234019723376852323699485810939454210207900603689716052777887987050282268536620154488250321523315647563194122544079952451638848429557999683938467255089007240247126997923675153823154269559573553451133591706088488030728857095322049332737276768422281160146385348653381649152819662926847842123294909092878870523119734377978835686653360081584368230379534785828159379775721993194989330631355646910451796493670901181655878265452477916362901362541533110679823127438296048725161680409943021490444821108453082111930870219230860556086604232184426076009796190634013149405353637456596813973386079256665329576281484521058547941115416795884479302153867223394973062840196312638764011406614601118459456837753724812078569729918024916758274392867584351732958627118485123663358503673240820991993542094985713692663064527681664648321438087123910316029213154009749534949963642809547545486071228695699429780996397314902229392800568907773612882943904613970286828860309166504200334224923636718598170958301404194727371175181852884491854105020340257921010565895271248566044655875648104666871884779824417993876128860196284535264782710843288030202546101238307395918203447612179570020583300731924613458249731189934796492756039246144312045326070707594390438043683871913605788429911095628764620288570575628241885561556011494991654947222301457784085834353592689411345512118837443615701335987085800395545256995297137114494529457989796028511721286842181788261884476570602898706319304074966764738414357102503151373698107829332799351258971821473878070693744054680075400041471120625889422209943377920434534626353260698046371381052093988303238964033256178348855970038570069335977611356946040536918453637024872887004849285421358487910393719938279904029927008160459137731683961597006447200014683524398719650368921724101407933189107229237705770080619012853377237653872030280649752741207407165499014907358039484049226747517189905816816673663480746323949150202271520459919657770481039575526629410433451914813211549097798595994335600494904665276695636772343859912246659831768735086355896531972329105369633139955467646229610823105572718291845066346951541193402350657074513747057677357147146716222924330022978100671596881833677374488196694478602244574032112588285475189342222588890338448675184683861239029435065732508711953132589029246734739343773521775044548743685504074906765462098091977481495732337979753395225344753270679863645039260304905574697137133442093753689226997779338902665272078947144673536694207423173996177351857050216872256108433959415788400470404005838938175443006585847614791952866737317394701929241584212614799503144789806846285461919706570659308775335307033138991153937504866600043528902590860684534990913092250455453707814094276511126382000745235051436779488690252028902379087021113732499431687203662837270594770742358173047575865359727869274657640534733391208533256413686682093384371332347554044178036190572535290569654194155444759357278300962847305882725062987679291523364856911259320511756672945239484838094891677786446269594162428566142337567203346119578272131603315600875730469652326112254852100615259430145700605775830685818697235800985344999427840342418921293835968077769436853993251278523667567481044672691133682634147567800824725270370050291466277604140693242895696922536947556649096379840478769617222275644920700341711470826454645742701594950240953669536010604137821504393635671256800909934353630788066137281646482658157620576708646395798534272417348392515920319104491923761909761725072191418269084891104030703433539671956249727560133812990657847236974143160451789565481205582799363272659585597736529791438564216917173415008647132474250675382500280139329250111465999973701848030137607286501816533262419208460460449264675153405668747948758518909478700261076181598217158147489594581987713353562)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4318240752009160271838340321793,30506011840789484884316310222443016,265862476172014912385840847372339909129,369545018587740310148280724233217184270,34401264537855543892709526683783695,13634565030145551397769148578247424406867583151521727517202,13634565029048934547926103913333139289837226478723923448339,2177945402286038239729172541724987471958549,48615614184661827582550107028390301158801922105016512068063766,5458375943586419223,513823580836765399746220569,288462840872914569473220123048299336218,288462110706168838898546643660379132446,4159765080920656583240406110751,2060145019929749903983484867104,2297891170954439494140212548129,4991675295168948024369145942563,21905774882800077508576728058008101,263207670984483733016618645935427260967,3723874771756197643273661878824,38944732301690909958125396318753321,32454242386275208689749951162651178,38944613459448024149449728915935787,40891804032532165248837301326058029,40242806535669791162333526314455599,40242806535669791144319127804973616,16551614984974038169249188423078449,281815159173355286816489695824438399538,281815159173355286816561764410370298419,93545204544137028224929600528166740591274952626741,922001469096855259593302313218604280998436431915782710,600866239849018700325065272,552509207064433533336818233,530748542311370208192107066,38944692687610538143571344817656380,10571789265257168571770549331311640063634707005,460771810079832627041093502857336901650322994166656150652374323774,30506001942105611731507565880414783,2613538737392645261733671389052576612749888,319035490404370806155329021205692813889,4734152332860045432391905284675,30505982130228837129034101865353796,281815159173355286816489700222483829317,196744648216124740953546574380654662214,11240893310916656051051421973447144351342858824,14026033775765084450025698800643098859397270514439601785657345818021171787,1311156243273427170388779330397614541892891046219289167,3723877189607530627757351014995,265865153390682024259572017104729674324,319034922496905529357724393042636444250,348268039597815355338288729511734612571,36835223056044292726752563427381852,38944692687609505252004010407236190,41216391921714895419089750548451936,2945619765632192201302304208273492752601697,3005542030243552869090725601490931718427235,24016680692862766306410236666450533,318367793272204763452755498824133644902,3186960172705746399505594987839035761440821763639812653269727488933638665740489323,1524593286639974212273813408719248619115118,3774710146315540665437838279179016467800960941675705250333378832601711,319034273459790960130052846059988718193,225985959915699185630443360807448384117,3723877189607836876930057802359,159321341987863611306838054359840561631924456624760,3114405128404368115794575498863585692045426717101557879418,366887698529894910471126209883959988859,34888131516952745072457126110597758,33270079888439399029076109852097947655013037216483572227050624185254978706548074091137,32129525736819955217630110358278786,329669314529122173022133580511510532739,1484784831334575252935489834608898158160976259340309126,41468604950067456086671,751328401830199965595201289394025873053751355124290214,319035490404372014933574755810274185895,138255371325052250088146331120909685417,135595210937568620200851767947107078829,11770763109538093678408134901956680582491259438317898830553,1197407569992621795658484658882890735245172730359190235,225985960549610324347817262875914572511,87584989722538481366932112056698429869931892022153883202884394,175401249777137180528676739636844201035943677793069,24442994350166940118467405732414704167120409391,42919242638477612525739710871671609,2052716168505033313294209350565311702733723,32291963299983678378700678363190173,80757065222924180399762466229918877841366584792029,3005542032352755052410141538932844292084708,41657212701525202591721781948902087806762776368103,24989127060425174139433012809208809,562241828791623173270827431376093617176532936647271510029975957642052662957899268401504084075158259733482,55636695267561569358828,6154882267793533346930356730734165264364099976067742274541,13630809339458529109255876914549744,21410109346025308223787325103555374360900408305,18913215334226889645167663849805060888574825459,715447078745310640360316786876495925047438363286967284,40891873363220617767747731477664758,8337757574734810307769760559126353882592430039262159967223,40891873363220765539964258143147000,101243374644417911974773002724885033430912794861239999359161338,319034922496897067024669129619146806267,1568460177171815787977549467101376294105667460831450108,2613538738528480007786390882670376945456125,829430722539922469194208327230760610751239308658583664681648329726,23371872504916405923204927478868459401393804287]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1266979413931394281752356642920506991569721419780111490599798800528757927279024720954289710384997823726369984964979998785818348032659864341888822742710180163985649641048573890948239539283484002361080858972656653482927215076258068008893881387577790851972543949761358792671649324446246646084545619800986768374448106032249240114534190392745940941230197444257381245340130972836020052504561053134874169134039557233932021518093629735345135355129863682195496097387909017111045948221758468542263694760545842793726394963784562414960023236118680716271098759432646706547497657574073636965762721082070841553164349663601755917548081319784465874821755288894635440611280022192765213293102733362120290484314346206707955233273016759121635735233289795827720511538396232466097298321107260249268585148359162599470636949291316711878200744932618200684580537890369391951828238815537519881076694435468005583178088365230199671236151690015396731943655793605907286708813231567582014888367857336847589839493450396348628708697310636312888195223102324448726481825435856028586554280710336932838891453956918834795674090370852156219562658538852013585363351135694301711968333902900490266396078228083243568120179314307682449804297782849314659554887389103810319860847208409345951114159936628700999665257770645780266002099159010304471578669416566392066218970242243673855389351261330466401282016445624504810635907812838105067447303152248181859383319452154089345836629849102787905606311734620871033225102946860204442213091552053695540904249967356326378543057673131044408475697122635944782947576738805874751338542020573094368489018749075686398667812713485591025229671129307181094813818720171127451071318687241738612194437037720340600744868764620235357218068397808583749887316471035395512539615536482073237608673644225885799808700730180301364958433666599144518125790708564671855483099783650040871882861810107039937495019846497115337951382698381246579343271770070334491333550111258466908353201086965351483469414426698999473173185388345958693021028143880137277682722793799499517691815568136771966180589459331431659683438347510206820387202297465082005147673046476331853718628721819520208834856742032308351171420299139221894530785125668043996804539872558233708918512357388755808517414203429205134123760284645197429737909538113355854122350901698396889063938973114767280936908876321747202110616994616036236969124788709287052167413589224668760795207980483842680949212501597626523127915295781092607657385080945981001119150624675600974185643850944872762952030626640610407546078207620839943223613936062360538537473237959537140527751176203086184972007500238628397267056282253173904136929947350038203215974487985401262868859724770144091368611137085380000343962833877284819704349097543291648233108987380599016658740989310068045527730414880440085018969656841525367274162051655731511537259338303963451222079722097534813599130318403015537200868661565513032380304771216560563074810080231122172832371817926824493560986044790224874262184657446224255390480987343603174107364946378868308064968056450619773204236586912811012007723743268467321497351922989336781652276903747077844795452583390489793723584932854500908372705304819029365019524005106989873585327646833743747990741714718439868715274437306232549895544721587165850927250086959084185862239177684319016850466076326037041722867836182125835903738139569903165246822)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [751328401830199965595201289394024101842014922589967360,1430401403391332734613875781813301116377740360669939401880054002702305082451530767,299843710674893033395229712,329668097554835395487708124712564954130,291384330431916218463425562,186104251986539798367041493800747013149,2700649030780575159185739261618413877203999,5062059176377816099,528330690672140949842695204,1663917155695621229155599881254,284475319283485937386025818922207810600,38944692687610242995666165464831017,27586176747521873191834133874250795,250575704163212074376734539846481187886,9858040188345236865205379178384832275390272559,3836087548218650282398639882063341286376707121,724429103592755471006892383875319042990155605419103282,1436860731144786825977555520103561075094091675292144693,1197407569992621796988929599237979603446725781605585980,4583730715158440493316091018458665685884116620185818693387919961527361,1393956765705792323400541550573524201444422,1393964738801988583927386921689704653263951,24502408681282565147809609071137875,2047274315256538569139502157103658942108756,19554471383336483625744289860424792,30506001942105611731507565879399513,4922296246730850216960745411678,13535766957147666138346200593368029540630758183645114405983,269850646907464198079097890542700598370,40242806535670676606049064372933733,366887698529894910471126192287478486129,1524593286639974212273813696956225598690419,3971558296559678165838218007671,329668746621658106478532082114384893049,38944613459447729001544549563110522,38944692687609505233989608139658373,22717804196366733160730519141127303,184171330020559239807726231673891012181185145607306,263204912576752243929462472476971603087,40242766921588386438197733840393363,265862475864992484459050771678291825815,1633523528116561655348899809785601260393629,40242766921589124307960688664908966,38620203839676760889828486517527720,2177954044864248402634360007842561178211497,38944692687608324534282503429559467,3723877189607530601369071555758,5031294213900444263132569703599,329669314529125799799592424398497780917,329669314529127008577585845268928533686,265862476112614344452955567487149675703,1664287923442523240705803540253514760372867783187764409,896880336061797125848732224464746961582222269924903367147205956794,1663911104720699050871014659259,319034273459794587054833357395172791485,3723877189608053049712171586750,2461082268451173156166891621352388945876159,329669071140206932301159511926477690050,24502567158165973744047002595038403,40242836246227191659959081292305605,319034273459798213832436400037683008715,38620203839676760889828486517527759,4199315081582879434025127351514,319035490681676628952875806493747713243,4892628003063159413461057770716,40729534855809119949399612855391453,38782334373159740248821775026066654,246686957666779786166200967925545543966362956305018670928910125947537419342015534587188498,5001524409245114554554289362196,40972854390794690867549784100050199,2308641084901218421843232910767461900752159,85177525011676075432213097588370979497542100747097872339047721,1862109527748924754202885353513034940323114,1350376026829138598922902209275950530827575,412553494449969594825588140942959544810270103099207137313941285738668101834052,225985959678008653015776373927928534341,32454242386275208690022663064130886,265863855375888514799546365916219970888,218009618266480426269407552288738940233,18905226268231447441449983456580944,18905226270649299080679241805993297,5392483026582716063783377170459519215010022446392522754733348930196818,16552110153732064648387934969632083,1393956766030310873430566640343185587836249,303082807343625028236126404740601091418,303083537510371967588973613920991581531,265863855375888514799546379110627939677,4199315081582879372452476196192,281815159004980933183250986568698205538,265862475864986438501787129623377089892,16552110153732064648383536923055464,697741543533055502965225088621899252898278052175648646767813334377,2047306216728437410749738406804378434180458,101031632342183960543217971448179856747,16551684322915012263957477455467884,135591641401849105543679065257999504750,14117814964212909890704627625727347,81488440571368148414692766622126941045692421248372,249907196170496579608911725620235081077,1269200183503250593391638009969446623585588173194597750,329669314529129430118718044039682725239,1614428571591620742099022648696,16552110153732064486260550360372603,135594886379373073599756141236546934141,135594886369469554466226869143028897150,1530045116562918704804931792947703772714367,1393956763758641370435054260725323399566720,281815159203054966246316626827982148993,265862476112614344157807662307259979139,265862476033364420388494451030402536836,83315718976992193942012372483326961274719492773253,22123716860154958759191934788739077271368242566,1511896418351091318314171758016473041869271005270721193810605020127426197047055752,3774710146315589810068736955544010536614795739880239445165424081212809,16999783208378520703279905560536700461862456262413422032790595754460572542714056381835,301052637647556710525244812,246649352307295927054046605,334985658515652789990655880938265449870,246646695687888150401324431,301058983723876615261459856,246649352307269538774979985,291120890988487182145334891689044284818,291120890988494436585696295002150999444,301058984228279773526955413,301058984012106991413171606,298634785972259072738268567,246648466791518396911130008,246649352415395512250471833,246649352415333939599316378,246649352415369123971405211,2983740695566686850405290641550132003935645,10740991944896539833358210970473206277718611821736341738910,47489407251860691824480058616560982915132264311965934689168103146875524511,4061289048881762576791517315929925250722241047815403032864109792279951405657822624,24442994350166940118467405731910263608815850913,2744207168237595039774717757238579381867938,5904945816341846342784415039613323600598625558184424151744989060404643,334985983202588056933704638830210651556,24799822592937876549693790091677976993925371301,24130577011749014291279106609459520259019707814,2308629784191594663888235375440651137324455,276544989545958275068089806392025385814454995198462610541802411490407253514693645963892136,1148880900271105940378479596971,697742547918387996322702498274698042623676643699613841892423505329,11672683393461264357123757321851749611164104890640765556158,3675935692758930265552288918200469263087586774487190273870027899272854250746025411,110285931953222798487556255281201645161951522524954010390631876,829430719352310789182371126581732448386919219598153608761551295951,1487690295920419716705034289122954643340505025708824019,449643145917441625300875498195732704326148734263700606054710613708222886942173,181601927160290922138707557569537931938065868527072,22123651519957929183547382454796878193807070689,3676116640207652054118670300661053183078836492639400060090066257188504798574679528,60128341971589251261761293573569154298621430659938641550208174894319520139536815083755716948224106376695505851889,30921872737681316910863468852253821625629433737287658340260124350969124339,85177525011676075432120529484183260178059241040747653059057140,5392410629203106227025132351412853244506764805523973105471852584113657,1311150396241043567644292084090351879531982264400025083,142243947263026729829415703542148896253,12751201039044093908955712639055367822805086601679470695934,367552068653599629039567500167434311167]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1154095685571425171609211673648534364092248675544148348630466080830724022440448351327246207073434816321162019924021115405212585648418735271228742369113282768586912962532407985384110061132891686460578453325894644722866772714769553383330470576970102236407140764945711562359556579924959409740348672458591907729635259145867868777125455940591334400052186934486133129911661984649637739391847067558587190909190784782232839395652487987158094913245140008863654985781398736780869123748711924574101487689408900165259131345167354879083103345224468550731375725485754831621301149693183430532085572407829438367029727677496873030311671310920423366863557896523120579141066439657371405605058162832762372104314288874861595982324999046767374397452563982736803171925014569222143823345777341008780953031219025042400465540508418258195233061123604972662843598298512742041295603648672845737764140630630224575066060857969131751823147668727364846684594406493865973885529609204343243845477241598184023550247400982424980403858565548107986799113913686320401732734418740101735317425942620052024374060816418235300294049050669973257382528033605169614359983852735239319476914238162182404594340007163620840062205047011453074946566267417135631961030723703379530094313756735010463626887126231454464381404110284518382993395459594767962940080527401058697249628519212114125771293926483104710435613656056782785118356516996412784998339872377131042901618839257497256472989018722425086250223248729229819204485983761347877173846490525171265380579285208926994963812591010895708459264119157328949987188729807001996502174870215073974386947643529088198209711153592144733481843492347827383936230503204961223223044233454145229924197762899825246113919316176546940226561112302084907051793995753142815230449980738612903840538448842065631912339497748661659884693827784454123981962463923034859474267523493646040532000402471274378086345797920003004135866662305775530688736396883094366203389473824413712229895311901245294674971988945887195449556031809910287657046229417045109839975304337348891454423649798832676099925238982211936957884529828611482538976832508720801821580815290490875474166032256028813400142650547220897515521575395926394036634861561785410656591948696535672427507517495282644891762504156482598606215224221954777188727831668942236545588082707183863524388305570520925568105325109929894157807526585010010804008327809328867284845962037394248184980150670227412261432683447495510594899775259267944753312906572903097149519046032838315048316307039647626168296585001458095217667579862928766660850634723206281989748611232768570614055758753366458557488118647061130539309821282876365660187172720207799200776668873905800939950783601802650741661986887602054962358003236433172722805681818519668973831931662490387622991033310979437049371813802400902479646943399437531452654970035557610495821238298003949495349434395098673244477288803039517360052481297234441704502236068527936739066943111771382629324196571610575897841670879086632446988582635245335813513988528903014800516106635189608788952907120468055604271325657654781158600710768646725256191370670917294034267188345116781342782402863725970414130979345221455866774510856705413441584116526215574868438586541008296687540041155542493905813460182603601761986558575681032244972640129249859287758280040280484074067708968133903453146191263021880542907607493566760860827124583405830918929844196633985184203984569042881995955114772134001794958669934451795106543835809898202607688779861038089667294672326391451015685049094523135485804485314484481052538559328136203249463373099529458074117926517444012575690795429524384356401780388527603541392493018255009203061429200502525003123043641565835683752246189795842384353731598670720776346994070062016692297061221516549280705916572848713937477648410925581330425571177874817991778212423815653918571943360285038421926936408239059930633759643684790)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3451289529842348508097327121461651901950931071649973941583827937138177,8544974922721505748350910183676011706203070216920964029967615757348860573393408999454426690950671,5468596675876027365898087452311179417010390932373548766736,2495986956859019018728628852244,2495986961581385501598274065943,109370981044868704311407376364320906340401675193112038557920899950166210157848141892537896507399050783,20446689344920370923777937675949605,13351173937878713374019244669270535097154491013235731233834292937932093851665734787586973189117499,51428221631771613610147587638443671762092541851736484590851677,2384862338977746424506629577653032928876434,72151834043555659389535481575566359584492639912403539141913678949242034556779191184112050771099127149753027106804,416357853603365565185701410302845226420935481577438876452945336311,2582560206617244086951610086815748662250749517610166059319550804252952008505012486133815005223153687520903575668766808063]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 674196980507782472803453923655869671182773479304103898210006516607076773690391027037275625327582316488132917784368629266822243635664158413536669412097208725160458554432553502383722328212152146707903616847740025298833011608018260366997302096517654905520577242905720890279487206254575560561219792032138297065088641263737979078129687023755178715559486634612228609064025030556756390049161483181652776484793590784862952456427330659594891411696874187821004517688296971338734691145506221723227768345576931320902129858098062888700763193491313021864620574382602186971549954543708264686937432768038546148456769969506353681104183073566265832669649131280872473572616840408706423228721412915277407199212131912014117535137227522421139141140272950039027685176080335066522398483794471573920914024266318037649494073555743705334374643760540235034228258772984271793165926983702114435413134906057173054184877080293290553178411555102962955843840956360795096086419082779100573423390552509555915893518245398121784809433406631416156750359768222605860143888303630033322598442073059035961946804176157357250661210642187564166178222801348053314672294398223787175144845703594875833648238104179963723566790195272717260323265339075226447103731543291234992936950935173412432410263208922799237290626724813992282508591953580755953667039797556492861872982605227404411071431980921418430383471357632566391118138444525817885983949317516298823645094163311467000981009920248119691524944363668844295791464959963895983255861143770821723907948704929770667658484149919057825444418341742555935657275230117266429528680517883789645747263927243864988984970995563074060289236414140223874906017375609737745264042056867922069200756663931146319882217907816136275122981248228830418813628074278737725519322289753926721434610812784023780101694846438248230836903382208906100249312874147807656836146668335907440242998856863048010081432159513818488540211651726147474454660729746043252192983058071520827066375134778130873342371555122683042773375952306251073033786561654756792770325688513183083697195972752903236494911516251198724766341359196813073014446880017329469564876231402809118551040932035844148544274490169096473652537304647780676595166211269552487421790413546824008229648784675526071361751030975820108122576657302417761286671284466577732523860075443785870403702327297469000983082652617896400308603642200080028890934888351291133776009448151417866313146527186937041142381495930248220087616593114544818108037592473439042313809171397042608957789151999119625403047081435635668810700308900570229215818489046787511656953387074510687805081058054338801129256269955594893834308121959320014409976815248745351312901343453561399214826808522796441512672964701255150895091982046844662879834922160807477707723823622286315962432881065971485560370166182735929774984734249187262476490510638923608305913858287313585809384491151765566178085077)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [135595860172772943840518794141381990732,8807596929144977952824155344291283850407786607621716775428976218285941882186345502112469252424198929290205521,257435478056224131449083136084995930835145365708183890,8807596927230666313321297750446368492544151365045496508336171226297450858789518616084650850962822684574063095,46362078106267471733764333029262327999641795738989787722912179176798561073191363489144575121703955389050993873558993549924863]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 233599367544101806527119796698653080025339998553260127119447877482652629140725463562892375466618136661064482521075120157103414415105730533437274433187729976116653019753658800492158387946952451033018105486482268365232175736944568019651533405443956086358812965071698793482898159896544006121118666988546424194912784974098468152663305999019087742162450288752520128080970603007105099739495275864075303071368570986275164753632830267681628806846169444520928737189950998313814053288483081951779370486540984798598207986013406581952295949801748927110706461275105553651438338898948608737908007946424078054015940572249030576277070151972682214488550699630736473939581983715699107909321458424861715994844763023205176833525391402493494216972067918586950817144486503780121212957346609837277042355755000833402820801423076372660622146774299984640427364755779348083877785306876970336641662009922100075609409440369234417475038762136225256327551286109877269099247124236682361162552679739868933776740249002243517330160091842670818691600697095413832306633277643868677699567383726349887822409584967300773959866172671352836248272571870123792710161065588998068867218029856222835489764760836850027812834263158721888614934330182013766595575456748051314993724880938234359425605074605895056488953821251933351048435021133675933479297548247798656822147345696092654905340020899434969941645776727561582617693934507016944908171043208873298678640856317375136350095291915970856869056994705711217316562352327214869018128946639750947923278955734753197104950348932780322247961164489313205121573078652850148724418161562539689492008604466155393953776796572108550520797547177339339116265098003069555003167362800514348011609393693267350255939900362433103437222282502366473467422262274139086011575750629534096667961641194485012999429489108100104385059060059883736055294959025064729959494587166488951627549094383944398915916002084730200985744148572626798191767324599095401382205892239173512754723062479093501127060037830164925341546581772990687299757276984110410110824685379768124842951343011971652366026522655799585401771199650247572316637769131741114018243873896876989167680168526909412650752098072411831090992094919467849224755201623912369147823684186064779118134592434140868514410923285604703240852295114802507969662321374599914448083493433491761520342217090846340347149490112165936223073636079732799169994312471856794003278056753708625845926778069499138286956953293359603469270327300626438803592016102296861698313613118729960651932327806325284804074009390279598820233058616560353762310928761231556118225004269018690405251101779254174900010581320949749379135553937506765342018015679918204195075365329281069227308665376861960373106087693949202682147089480929433188715458232161133425851915062202517950842954426967918665709292634126174389512)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [20446689382399580431318832434420259,265865153628366513721258765711646923309,6204215483924792804800683526468481382046050687113861208639,32454083908189515840640709906930241,1393964738801988583926944199803325772405321,142243947253115953451115486177566399062,4842299739487478001083215797859015106605695351952463187293624239251882116426924582350241782938272567352330096738673203799,25513206811893698815533209995205753295074433836579854380800600,168166895730201270461858151907256048222,68633035741168916972136426122490979403029191293627653893382848710047357754384987568334463526766746211,68633035741168916972136426122490979403029191293627653893472068031706414356103656667278534038614284900,68633035741168916972136426122490979403029191293627653893561271012500536848669799540369127484638206565,68633035741168916972136426122490979403029191072927342459720439951307099615293811777583222827459385958,68633035741168916972136426122490979403029191072909381700099352279756453418984899199350990687726312039,8378056120748158810075247329405637134158836800892258508334691937780751230467164170246475225340522,68633035741168916972136426122490979403029191072927343190471258616758558717136228135724732655425657452,35535793397006087177571054230721698712329936629607303650222026479631167443347008238592752584228950290474250428176813170727538,6238878477321786167349268576824471925069926385671797718011314338082693109783368856021703848303290109999028851,40980034533732656394435827931009806334154288585136208909507188,68633035741168916972136441503005429800912656162735802481213283180109095577019633349842276453139454583,56519934596930984039982571476348706521246520025981098211503598915229895289316074583160264821375002659207751244412,184557668255748451942647919679745244368807495679149427221708243352090210048637,562241828791655767835741788065505079107728054813207463558571507169551793664514126972956540098887299472000,22529901960912151379178763592224319397363468680028489880278109344717970049,4605885061461244050110395999331783023402093143674018721358949123332252243792077081755487485341021834905229958,28272909934908882784699033393849054641804495935775501869522350148798847623,68633035741168916972136426122490979403029191293627651700996539241840960094869785458330573699209599630,20743062246508192770764290252619973827403437059619030143600640152787129051408734173003670116820428277874439516211029731285694,8378088720287216156928376193920138385911828826120746442350924476854165079869897223502637968759718,2750661649166873850688026205366549367204208622535169010680343948117003357224313332303977787473935489214352704294000121196613711535103]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1604172271719114929643731951212444958601538864184855081882444879639393500258355758395702246319453758877529870015804776460614886932034264223754731643304405572915902759044427462566021555772030259028657544250939291885659952489070387100273008737360703823892015972665825810395879502523682937415073349543278355789184505223381220099752967724622134651423432025743478507235987802693762897166619226178210440905027251825214079271284548975697293780447722145805401747027694730875670906115829039902560410993120962082790465348948096844398969026309581508568251779645802229219314514274036860447151412417452693869353264407153457015351171241824829267292724758170996709666252145150109078867836881763554021619014080902317979698099807215505182214133709535487481010750207740625234063669552353587875206755496278621631173542920586291717773276459952459288338334894192983482402612219947380710114471964958732675885918571499852769407567069059481652122748188634300537266965956367063762948121540853550895789768331918620356249284102279068894032009712260837264751756390081131915548647464779557236112774483709069028028083237663836519605623554123223552259595063446203653814402746548905140813128889612010988511555990202376494788997684428801890222347385323632709368113500883069899481790379217197549989905464028150409533604711974577532966514045617991673332968716969500361555903694105038451265186397915053342494955565782368487722280669381821392556324113920083296355808122251855633270933697377404646483411367788938439841606345063478844644957978178113775457360950096291107814559366696064589217471338746097491399174190566493097407121582361816529458134032814136702611347147366200625941801573608341520940716002166398323281274928520460985027585299946737519375015829237431988960922712095417189210428700561281250606913840063677409166323033305240831760902199514763258075061791299280299835902657547050265711849579391079186858557173288927774911835490738267660375604947178338437111423136631300951993270253234644210616331457727394419084368350951794226405984758920906613309596124986777651746529020532249869648698856114288386230643519198484433925633040012993818063796402647342500834545828832723332550443899982645388715753568096021975347227010528339368706856172422390230073684888177724798375011344601244764961778619126672286851153850514306748806884194323597894576641573556802086584166760344829576987894027010411365902654363000465991277386046326493915494722770406771305434537181992405216856015349037643897999534775523348151763164259302912979739418580090880712298367694495480735729967140153666071440266278479998953080259745080270506091392764995289500893195688807619266809507491581723204828430213159611198007680054748050326290155866178494773854061338158026001071137821186347165429417197584463975337154717751926135267882181348090791479299139058047884821038317229890888279163275617780223045604414561916844204401259078111469921204151258580296735317407340210570155095956717650412398934680801990155640803209149257785971759340876613189630760247994804055851220535487180458971209)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [124842764746370297820497264406169014188033890737477816765202719179353977631704715557444782]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 175 s6 7168 (Replay.Compact.unpack 175 7168 436663302107914111899439327552944703926881921635296265970297806777506835229848226046122369288855472320099956068077913015498366878244912568305688853849897249345302246732237126128209184350008025165436897290748776489866408051830535842527637827907687315859790107973340849375023235206035044197613909212864235821066601198097602845689173912751123692805764835311879950660183771764029284392480546216322968443480611382455691874069044830956987840638118539255185246223157222741991453554947060375608533673232836648394591768655248573045902022048045158296883085285695660563581545443403312509765826128309953541344104046089937070062274597501095449147147150640719205502949220786597103502979613445850302838156283913771546210793022118636614023621461623208837124807507969380314042071038486714081370451083714009566494641887818485523138824018371952875335087571105136031863092784919128948684756139973760409315701106188857541490357257713516810093)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3622036698481868954643074672696874649239126776251383997619580108197127585800 := by
  have h := step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))) 7342
  rw [show get s7 7342 = 3622036698481868954643074672696874649239126776251383997619580108197127585800 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3622036698481868954643074672696874649239126776251383997619580108197127585800)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b27 : f 27 = false)
    (b32 : f 32 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b42 : f 42 = true)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b96 : f 96 = true)
    (b102 : f 102 = false)
    (b106 : f 106 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 252 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3622036698481868954643074672696874649239126776251383997619580108197127585800 < 2^252 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 252, (3622036698481868954643074672696874649239126776251383997619580108197127585800 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=54 ∨ z.val=65 ∨ z.val=76 ∨ z.val=78 ∨ z.val=85 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=193 ∨ z.val=204 ∨ z.val=212 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b38,b39,b42,b48,b49,b56,b61,b63,b65,b76,b77,b96,b102,b106,b113,b120,b125] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have incl : ([0, 12, 48, 31, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,31] : List Nat) := (show ([0, 12, 48, 31, 60]:List Nat) ⊆ [0,12,48,60,31] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 31, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 31, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 31, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 31, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 31]:List Nat) ⊆ [0, 12, 48, 31, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = false := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b32 : total t p u 32 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 0) (portPin (p:=p) (d:=u) (t:=t) hp 31 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b42 : total t p u 42 = true := by
    have eq : total t p u 42 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b102 : total t p u 102 = false := by
    have eq : total t p u 102 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b106 : total t p u 106 = false := by
    have eq : total t p u 106 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b38 b39 b42 b48 b49 b56 b61 b63 b65 b76 b77 b96 b102 b106 b113 b120 b125
