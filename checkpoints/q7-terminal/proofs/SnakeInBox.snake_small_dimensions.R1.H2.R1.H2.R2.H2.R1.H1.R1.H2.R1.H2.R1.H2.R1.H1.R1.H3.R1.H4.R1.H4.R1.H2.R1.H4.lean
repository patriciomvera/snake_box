import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4276485))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 12644987756547) (leaf 21441483431939))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 13745036271623)))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40134926016521))) (.fork (.fork (leaf 40134926082057) (leaf 18143619719177)) (.fork (leaf 31338833059849) (leaf 14844279480323)))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 20, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 43433863667727) (leaf 668530540958528860065840054278))) (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4309263) (leaf 79716807745551)))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 4342037) (leaf 17044108140551))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023))) (.fork (.fork (leaf 4325655) (leaf 18143619751945)) (.fork (leaf 31338296188949) (leaf 48930482233365)))) (.fork (.fork (.fork (leaf 48932092846101) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (.fork (leaf 4276505) (leaf 4342041)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374809) (leaf 85218258296859)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 33537319477275)) (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 4243741) (leaf 18144022454287)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 18144022437905)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 30] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 35736342700049))) (.fork (.fork (leaf 53330676293657) (leaf 713101823203226734181224775696)) (.fork (leaf 713101823203226734181224775704) (leaf 4227361)))) (.fork (.fork (.fork (leaf 4325665) (leaf 4342049)) (.fork (leaf 4374817) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 56627600613383) (leaf 57727112241189)) (.fork (leaf 57728185999399) (leaf 57727112241161)))) (.fork (.fork (.fork (leaf 57727112224777) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4358441) (leaf 4374825))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95111849811981) (leaf 742796666782183246296282071052)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 34637770743847)) (.fork (leaf 34637770711055) (leaf 61027123585063))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 757673105447744466510940487698) (leaf 4325683)))) (.fork (.fork (.fork (leaf 4358451) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4243765)) (.fork (leaf 100609542250535) (.fork (leaf 31339772813353) (leaf 35737953542185)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 31339638497305)) (.fork (leaf 35737953443865) (leaf 66524279021593))) (.fork (.fork (leaf 32439015923739) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 68723570860077)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 69823350956091) (.fork (leaf 69823350956087) (leaf 69823350956079)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216705583)) (.fork (leaf 70927023349823) (leaf 35738356260897))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 46734412161093) (leaf 42336097181701)) (.fork (leaf 46734143692805) (leaf 55531042086981)))) (.fork (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877))) (.fork (.fork (leaf 4227397) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 43435608825863)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070))) (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 4260167) (leaf 4391239)))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 4227401) (leaf 4260169)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923))) (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (leaf 4211019)))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (leaf 4391243))) (.fork (.fork (leaf 51132727140421) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 4391245) (leaf 827006209981051255051862458382)))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879))) (.fork (.fork (leaf 4211023) (leaf 44535523156041)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 62127843434569)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523123217) (leaf 62127843434513)) (.fork (leaf 62127843418185) (leaf 44535388905489))) (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 50033618231379) (leaf 63227757764691)))) (.fork (.fork (.fork (leaf 51132995624981) (leaf 117105840791635)) (.fork (leaf 51133264076821) (leaf 64327135043605))) (.fork (.fork (leaf 117105840791621) (leaf 841863304062557166928214507540)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 48934106603545) (leaf 48934106505241))) (.fork (.fork (leaf 48933972287513) (leaf 851768033450251791294456725528)) (.fork (leaf 851768033450251791294591041560) (leaf 851768033450251791294591041608)))) (.fork (.fork (.fork (leaf 4276569) (leaf 4342105)) (.fork (leaf 51133398212635) (leaf 67626072629275))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 53332555767885) (.fork (leaf 68725718556749) (leaf 51132995575837)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 69825498701911) (leaf 69825364451407))) (.fork (.fork (leaf 69825364418639) (leaf 69825364418591)) (.fork (leaf 4366867) (leaf 124801751228515)))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328209031237)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 57731273482279) (leaf 56631493189671))) (.fork (.fork (leaf 62129454243881) (leaf 62129454227497)) (.fork (leaf 66527500738601) (leaf 66528037642281)))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 70926621089897)) (.fork (leaf 61030076801099) (leaf 67627146567755))) (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 70926084202601) (leaf 70926084153425))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (leaf 4292977))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 67627817787491)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64329148555315) (leaf 67627683438675)) (.fork (leaf 67627683438643) (leaf 64329148440629))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 921101138278652443468940214356)) (.fork (leaf 4243829) (leaf 4301323))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (leaf 68727732002875))) (.fork (.fork (leaf 137997098901611) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 137997233119347)))) (.fork (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4325757) (leaf 70927023824959))) (.fork (.fork (leaf 70927023595583) (leaf 69826975227967)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 109411004637315) (.fork (leaf 110510650499207) (leaf 110510650499205)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912455172233) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 95117487743109))) (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423))) (.fork (.fork (leaf 4456847) (leaf 4505999)) (.fork (leaf 88520417943569) (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (leaf 4424081)))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136348821) (leaf 117110136283269)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (leaf 4473237))) (.fork (.fork (leaf 4522389) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4522397) (leaf 105014166282395)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 123705863954577)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (.fork (leaf 124805644050563) (leaf 124806583574659)) (.fork (leaf 99517413499013) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 95119232573485) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1064700371882249584611865968782) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766673)) (.fork (leaf 102816619602099) (leaf 101717107974323)))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (.fork (leaf 4440501) (leaf 4473269)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555189) (leaf 4571573)) (.fork (leaf 135802505322675) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)))) (.fork (.fork (.fork (leaf 136905775063223) (leaf 106115288719541)) (.fork (leaf 136901614297269) (leaf 136902151184567))) (.fork (.fork (leaf 136902151184565) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 106115557187757))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139100906021037) (leaf 106115557138605)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405495)))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 105015911309487) (leaf 105015642808479))) (.fork (.fork (leaf 106115691323553) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860)) (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 118211393167559)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 114912455614661) (leaf 1129071441495734758279226654792)))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129207314800843) (leaf 1134023806189555049689116655690)) (.fork (leaf 4489675) (leaf 4587979))) (.fork (.fork (leaf 122609439662223) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)) (.fork (leaf 123709085573321) (leaf 114912858284177))) (.fork (.fork (leaf 123709085573265) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [103, 109, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)) (.fork (leaf 4440533) (leaf 4473301))) (.fork (.fork (leaf 135804653068487) (leaf 1163737994057491022556762914902)) (.fork (leaf 136905775325399) (leaf 123709622509781)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136904298930391) (leaf 136903762043081))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 141303956119769)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122610379350171) (leaf 138003542139035)) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 139103053766869)))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 139103322218653)) (.fork (leaf 141304224555229) (leaf 123710025195735))) (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 123710025212121)) (.fork (leaf 123710025212065) (leaf 123709890961617))) (.fork (.fork (leaf 123709890896033) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588001) (leaf 129208120270947)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (leaf 135805324288227))) (.fork (.fork (leaf 135805190037703) (leaf 1203352075904991068102371623014)) (.fork (leaf 4456935) (leaf 4506087))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 138004481728715) (leaf 139104127639725)) (.fork (leaf 139104396091565) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 1223161534459014882702117945454) (leaf 1223161534459014884901141201006))) (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 4407791)) (.fork (leaf 4489711) (.fork (leaf 4506095) (leaf 4530727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005287166179)) (.fork (leaf 139104933028083) (leaf 136905641320629))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205941)))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 136905775538359) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 141303956300021)) (.fork (leaf 136905775554745) (.fork (leaf 141303956299961) (leaf 136905775456441)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4432411) (leaf 141304224751841))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 1089541) (leaf 1105927)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1777753)))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1957999) (leaf 1974385)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 98416021889041) (leaf 137998441078801)))) (.fork (.fork (.fork (leaf 100617461096501) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12885426187)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 1138755)) (.fork (leaf 13422362635) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 9866182672)))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 98965710602256))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (leaf 109960827043856))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (leaf 138548129792016))) (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 12080799796) (leaf 12886106176)))) (.fork (.fork (.fork (leaf 1204291) (leaf 13422977096)) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16912638076)) (.fork (leaf 10200834072) (.fork (leaf 98966247473176) (leaf 105563317338136)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 109961363914776)) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (.fork (leaf 117657945423896) (leaf 138548666662936)) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 16912449571) (leaf 16912769148)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 35 0 (by decide))⟩,⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 138550545711156)) (.fork (leaf 12885450816) (leaf 13087801408)))) (.fork (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 113263120072776))) (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 138551887888456) (leaf 116562057658446)))) (.fork (.fork (.fork (leaf 138552290541646) (leaf 138552827412566)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695307) (leaf 3022859)) (.fork (leaf 3022987) (leaf 3285003))) (.fork (.fork (leaf 3285131) (leaf 3580043)) (.fork (leaf 3678219) (leaf 3678347)))) (.fork (.fork (.fork (leaf 3940363) (leaf 3940491)) (.fork (leaf 4137099) (leaf 18858770448))) (.fork (.fork (leaf 19932512272) (leaf 20335165456)) (.fork (leaf 20737818640) (.fork (leaf 22079995920) (leaf 22885302288)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23019520016) (leaf 24764350480)) (.fork (leaf 29461970960) (leaf 30133059600))) (.fork (.fork (leaf 31072583696) (leaf 32280543248)) (.fork (leaf 33891155984) (leaf 34159591440)))) (.fork (.fork (.fork (leaf 2236563) (leaf 2433171)) (.fork (leaf 2465939) (leaf 2531475))) (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2728083) (.fork (leaf 3022995) (leaf 3121299)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 42 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 38 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 1 21 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩,⟨(endpointC h 8 1 37 0 (by decide)),⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3137683) (leaf 3285139)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3678355) (leaf 3743891)) (.fork (leaf 3842195) (leaf 3940499)))) (.fork (.fork (.fork (leaf 4137107) (leaf 18321965080)) (.fork (leaf 20201013272) (leaf 20335231000))) (.fork (.fork (leaf 20737884184) (leaf 21543190552)) (.fork (leaf 22348496920) (.fork (leaf 23019585560) (leaf 24764416024)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 35 1 (by decide))⟩,⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩,⟨(endpointC h 11 0 21 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩,⟨(endpointC h 11 0 37 0 (by decide)),⟨(endpointC h 11 0 42 0 (by decide)),(endpointC h 11 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25569722392) (leaf 25703940120)) (.fork (leaf 30133125144) (leaf 30669996056))) (.fork (.fork (leaf 32280608792) (leaf 33891221528)) (.fork (leaf 34159656984) (leaf 2236451)))) (.fork (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 61 0 (by decide)),(endpointC h 11 0 62 0 (by decide))⟩,⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩,⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (leaf 3940387)))) (.fork (.fork (.fork (leaf 3940515) (leaf 4137123)) (.fork (leaf 18322194484) (leaf 19932807220))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 22348726324) (leaf 24764645428)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 30133354548) (leaf 30670225460))) (.fork (.fork (leaf 32280838196) (leaf 34159886388)) (.fork (leaf 17516986432) (leaf 18322292800)))) (.fork (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20335558720) (leaf 20738211904))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 22885695552)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩,⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 26912227392)) (.fork (leaf 30133452864) (leaf 30670323776))) (.fork (.fork (leaf 31609847872) (leaf 32280936512)) (.fork (leaf 33891549248) (leaf 34159984704)))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2728003) (leaf 2809923)) (.fork (leaf 3022915) (leaf 3023043))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3580099) (leaf 3678275)))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3940419) (leaf 3940547))) (.fork (.fork (leaf 4137155) (leaf 17517051976)) (.fork (leaf 18322358344) (.fork (leaf 19932971080) (leaf 20335624264)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 1 0 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 22348890184) (leaf 24764809288))) (.fork (.fork (leaf 25704333384) (leaf 26912292936)) (.fork (leaf 30133518408) (leaf 31073042504)))) (.fork (.fork (.fork (leaf 32549437512) (leaf 33891614792)) (.fork (leaf 34160050248) (leaf 18322407502))) (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 22348939342) (leaf 24764858446)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩,⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 62 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 49 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩,⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 30133567566) (leaf 32281051214))) (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 19933069396) (leaf 21543682132)))) (.fork (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 26912391252) (leaf 30133616724))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (.fork (leaf 26912407638) (leaf 30133633110)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 35 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 19933397116)) (.fork (leaf 20336050300) (leaf 21544009852))) (.fork (.fork (leaf 22349316220) (leaf 22483533948)) (.fork (leaf 23020404860) (leaf 24765235324)))) (.fork (.fork (.fork (leaf 26912718972) (leaf 28925984892)) (.fork (leaf 29328638076) (leaf 30133944444))) (.fork (.fork (leaf 30670815356) (leaf 31073468540)) (.fork (leaf 32281428092) (.fork (leaf 32549863548) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩,⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 49 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4276485))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 12644987756547) (leaf 21441483431939))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 13745036271623)))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40134926016521))) (.fork (.fork (leaf 40134926082057) (leaf 18143619719177)) (.fork (leaf 31338833059849) (leaf 14844279480323)))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 43433863667727) (leaf 668530540958528860065840054278))) (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4309263) (leaf 79716807745551)))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 4342037) (leaf 17044108140551))))) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023))) (.fork (.fork (leaf 4325655) (leaf 18143619751945)) (.fork (leaf 31338296188949) (leaf 48930482233365)))) (.fork (.fork (.fork (leaf 48932092846101) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (.fork (leaf 4276505) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4374809) (leaf 85218258296859)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 33537319477275)) (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 4243741) (leaf 18144022454287)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 18144022437905)))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 35736342700049))) (.fork (.fork (leaf 53330676293657) (leaf 713101823203226734181224775696)) (.fork (leaf 713101823203226734181224775704) (leaf 4227361)))) (.fork (.fork (.fork (leaf 4325665) (leaf 4342049)) (.fork (leaf 4374817) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 56627600613383) (leaf 57727112241189)) (.fork (leaf 57728185999399) (leaf 57727112241161)))) (.fork (.fork (.fork (leaf 57727112224777) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4358441) (leaf 4374825))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95111849811981) (leaf 742796666782183246296282071052))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 34637770743847)) (.fork (leaf 34637770711055) (leaf 61027123585063))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 757673105447744466510940487698) (leaf 4325683)))) (.fork (.fork (.fork (leaf 4358451) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4243765)) (.fork (leaf 100609542250535) (.fork (leaf 31339772813353) (leaf 35737953542185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 31339638497305)) (.fork (leaf 35737953443865) (leaf 66524279021593))) (.fork (.fork (leaf 32439015923739) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 68723570860077)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 69823350956091) (.fork (leaf 69823350956087) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216705583)) (.fork (leaf 70927023349823) (leaf 35738356260897))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 46734412161093) (leaf 42336097181701)) (.fork (leaf 46734143692805) (leaf 55531042086981)))) (.fork (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877))) (.fork (.fork (leaf 4227397) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 43435608825863)))))) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070))) (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 4260167) (leaf 4391239)))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 4227401) (leaf 4260169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923))) (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (leaf 4211019)))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (leaf 4391243))) (.fork (.fork (leaf 51132727140421) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 4391245) (leaf 827006209981051255051862458382)))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879))) (.fork (.fork (leaf 4211023) (leaf 44535523156041)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 62127843434569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523123217) (leaf 62127843434513)) (.fork (leaf 62127843418185) (leaf 44535388905489))) (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 50033618231379) (leaf 63227757764691)))) (.fork (.fork (.fork (leaf 51132995624981) (leaf 117105840791635)) (.fork (leaf 51133264076821) (leaf 64327135043605))) (.fork (.fork (leaf 117105840791621) (leaf 841863304062557166928214507540)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)))))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 48934106603545) (leaf 48934106505241))) (.fork (.fork (leaf 48933972287513) (leaf 851768033450251791294456725528)) (.fork (leaf 851768033450251791294591041560) (leaf 851768033450251791294591041608)))) (.fork (.fork (.fork (leaf 4276569) (leaf 4342105)) (.fork (leaf 51133398212635) (leaf 67626072629275))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 53332555767885) (.fork (leaf 68725718556749) (leaf 51132995575837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 69825498701911) (leaf 69825364451407))) (.fork (.fork (leaf 69825364418639) (leaf 69825364418591)) (.fork (leaf 4366867) (leaf 124801751228515)))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 57731273482279) (leaf 56631493189671))) (.fork (.fork (leaf 62129454243881) (leaf 62129454227497)) (.fork (leaf 66527500738601) (leaf 66528037642281)))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 70926621089897)) (.fork (leaf 61030076801099) (leaf 67627146567755))) (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 70926084202601) (leaf 70926084153425))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (leaf 4292977))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 64329148555315) (leaf 67627683438675)) (.fork (leaf 67627683438643) (leaf 64329148440629))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 921101138278652443468940214356)) (.fork (leaf 4243829) (leaf 4301323))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (leaf 68727732002875))) (.fork (.fork (leaf 137997098901611) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 137997233119347)))) (.fork (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4325757) (leaf 70927023824959))) (.fork (.fork (leaf 70927023595583) (leaf 69826975227967)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 109411004637315) (.fork (leaf 110510650499207) (leaf 110510650499205)))))) (.fork (.fork (.fork (.fork (leaf 114912455172233) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 95117487743109))) (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423))) (.fork (.fork (leaf 4456847) (leaf 4505999)) (.fork (leaf 88520417943569) (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (leaf 4424081)))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136348821) (leaf 117110136283269)))))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (leaf 4473237))) (.fork (.fork (leaf 4522389) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4522397) (leaf 105014166282395)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 123705863954577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (.fork (leaf 124805644050563) (leaf 124806583574659)) (.fork (leaf 99517413499013) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 95119232573485) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1064700371882249584611865968782) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766673)) (.fork (leaf 102816619602099) (leaf 101717107974323)))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (.fork (leaf 4440501) (leaf 4473269))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555189) (leaf 4571573)) (.fork (leaf 135802505322675) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)))) (.fork (.fork (.fork (leaf 136905775063223) (leaf 106115288719541)) (.fork (leaf 136901614297269) (leaf 136902151184567))) (.fork (.fork (leaf 136902151184565) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 106115557187757))))) (.fork (.fork (.fork (.fork (leaf 139100906021037) (leaf 106115557138605)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405495)))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 105015911309487) (leaf 105015642808479))) (.fork (.fork (leaf 106115691323553) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860)) (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 118211393167559)))))) (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 114912455614661) (leaf 1129071441495734758279226654792)))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129207314800843) (leaf 1134023806189555049689116655690)) (.fork (leaf 4489675) (leaf 4587979))) (.fork (.fork (leaf 122609439662223) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)) (.fork (leaf 123709085573321) (leaf 114912858284177))) (.fork (.fork (leaf 123709085573265) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)))))) (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)) (.fork (leaf 4440533) (leaf 4473301))) (.fork (.fork (leaf 135804653068487) (leaf 1163737994057491022556762914902)) (.fork (leaf 136905775325399) (leaf 123709622509781)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136904298930391) (leaf 136903762043081))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 141303956119769))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122610379350171) (leaf 138003542139035)) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 139103053766869)))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 139103322218653)) (.fork (leaf 141304224555229) (leaf 123710025195735))) (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)))))) (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 123710025212121)) (.fork (leaf 123710025212065) (leaf 123709890961617))) (.fork (.fork (leaf 123709890896033) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588001) (leaf 129208120270947)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (leaf 135805324288227))) (.fork (.fork (leaf 135805190037703) (leaf 1203352075904991068102371623014)) (.fork (leaf 4456935) (leaf 4506087))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 138004481728715) (leaf 139104127639725)) (.fork (leaf 139104396091565) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 1223161534459014882702117945454) (leaf 1223161534459014884901141201006))) (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 4407791)) (.fork (leaf 4489711) (.fork (leaf 4506095) (leaf 4530727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005287166179)) (.fork (leaf 139104933028083) (leaf 136905641320629))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205941)))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 136905775538359) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 141303956300021)) (.fork (leaf 136905775554745) (.fork (leaf 141303956299961) (leaf 136905775456441)))))) (.fork (.fork (.fork (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4432411) (leaf 141304224751841))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 1089541) (leaf 1105927)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1777753)))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1957999) (leaf 1974385)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 98416021889041) (leaf 137998441078801)))) (.fork (.fork (.fork (leaf 100617461096501) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12885426187)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 1138755)) (.fork (leaf 13422362635) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 9866182672)))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 98965710602256))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (leaf 138548129792016))) (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 12080799796) (leaf 12886106176)))) (.fork (.fork (.fork (leaf 1204291) (leaf 13422977096)) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16912638076)) (.fork (leaf 10200834072) (.fork (leaf 98966247473176) (leaf 105563317338136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 109961363914776)) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (.fork (leaf 117657945423896) (leaf 138548666662936)) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 16912449571) (leaf 16912769148)))))) (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 138550545711156)) (.fork (leaf 12885450816) (leaf 13087801408)))) (.fork (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 113263120072776))) (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 138551887888456) (leaf 116562057658446)))) (.fork (.fork (.fork (leaf 138552290541646) (leaf 138552827412566)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179)))))) (.fork (.fork (.fork (.fork (leaf 2695307) (leaf 3022859)) (.fork (leaf 3022987) (leaf 3285003))) (.fork (.fork (leaf 3285131) (leaf 3580043)) (.fork (leaf 3678219) (leaf 3678347)))) (.fork (.fork (.fork (leaf 3940363) (leaf 3940491)) (.fork (leaf 4137099) (leaf 18858770448))) (.fork (.fork (leaf 19932512272) (leaf 20335165456)) (.fork (leaf 20737818640) (.fork (leaf 22079995920) (leaf 22885302288))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23019520016) (leaf 24764350480)) (.fork (leaf 29461970960) (leaf 30133059600))) (.fork (.fork (leaf 31072583696) (leaf 32280543248)) (.fork (leaf 33891155984) (leaf 34159591440)))) (.fork (.fork (.fork (leaf 2236563) (leaf 2433171)) (.fork (leaf 2465939) (leaf 2531475))) (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2728083) (.fork (leaf 3022995) (leaf 3121299)))))) (.fork (.fork (.fork (.fork (leaf 3137683) (leaf 3285139)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3678355) (leaf 3743891)) (.fork (leaf 3842195) (leaf 3940499)))) (.fork (.fork (.fork (leaf 4137107) (leaf 18321965080)) (.fork (leaf 20201013272) (leaf 20335231000))) (.fork (.fork (leaf 20737884184) (leaf 21543190552)) (.fork (leaf 22348496920) (.fork (leaf 23019585560) (leaf 24764416024))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25569722392) (leaf 25703940120)) (.fork (leaf 30133125144) (leaf 30669996056))) (.fork (.fork (leaf 32280608792) (leaf 33891221528)) (.fork (leaf 34159656984) (leaf 2236451)))) (.fork (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331))))) (.fork (.fork (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (leaf 3940387)))) (.fork (.fork (.fork (leaf 3940515) (leaf 4137123)) (.fork (leaf 18322194484) (leaf 19932807220))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 22348726324) (leaf 24764645428))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 30133354548) (leaf 30670225460))) (.fork (.fork (leaf 32280838196) (leaf 34159886388)) (.fork (leaf 17516986432) (leaf 18322292800)))) (.fork (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20335558720) (leaf 20738211904))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 22885695552)))))) (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 26912227392)) (.fork (leaf 30133452864) (leaf 30670323776))) (.fork (.fork (leaf 31609847872) (leaf 32280936512)) (.fork (leaf 33891549248) (leaf 34159984704)))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2728003) (leaf 2809923)) (.fork (leaf 3022915) (leaf 3023043))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3580099) (leaf 3678275)))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3940419) (leaf 3940547))) (.fork (.fork (leaf 4137155) (leaf 17517051976)) (.fork (leaf 18322358344) (.fork (leaf 19932971080) (leaf 20335624264)))))) (.fork (.fork (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 22348890184) (leaf 24764809288))) (.fork (.fork (leaf 25704333384) (leaf 26912292936)) (.fork (leaf 30133518408) (leaf 31073042504)))) (.fork (.fork (.fork (leaf 32549437512) (leaf 33891614792)) (.fork (leaf 34160050248) (leaf 18322407502))) (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 22348939342) (leaf 24764858446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 30133567566) (leaf 32281051214))) (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 19933069396) (leaf 21543682132)))) (.fork (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 26912391252) (leaf 30133616724))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (.fork (leaf 26912407638) (leaf 30133633110)))))) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 19933397116)) (.fork (leaf 20336050300) (leaf 21544009852))) (.fork (.fork (leaf 22349316220) (leaf 22483533948)) (.fork (leaf 23020404860) (leaf 24765235324)))) (.fork (.fork (.fork (leaf 26912718972) (leaf 28925984892)) (.fork (leaf 29328638076) (leaf 30133944444))) (.fork (.fork (leaf 30670815356) (leaf 31073468540)) (.fork (leaf 32281428092) (.fork (leaf 32549863548) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,3644650234838872628229737811970,244597423595542238537108102780661698576,36348583872420101510567642270797843,337644439144631823594504201035474407448,26611551472501694385986224773140508,200727545178449032575217684647669960735,29856964834787578064664681736736800,180786690887054981592196098807461842977,43567507215594198805125342282715184,18256080217365912373479318407614514,180786690887057399296261342489443831860,32886730854116157514563312765433374896712696565816,334986226631124635566015799560618381369,149555107611017002656281555317992886340,22068687851214777970012097658523720,204715716399240931661029344854877540426,180781498580256658232740009300354928717,43567269502090665129625028923592783,1481004571746774251303190768474697601945681,1366739490099697801733747252476442647859290,4753999269073820604872522731644,3169205089899514502266808701053,334986226631124635566015735788138664062,110339657856,3644650234838908665822849798273,337644682622678749505226878858565652611,147387617412,42269670743487100654289191162679430,149531234439,129667010696,146314006665,139865002122,129667797132,146311647373,146312695950,334985983202574757716887362800646361231,139864215696,3644632100508856551023087980689,142011240594,15578396065443909484708332898619540,101030090274871637800221066389944144021,3288099320137791868688260272278,3288099321908733349556975440023,310730685032267724477960344,3268289863133344097525284802713,26854801702185222375792807223038107,304677643984648196863725725,232140323415797669238149279,28337441763843861024929,47375869029320258097314,736386377141916161395494762864524466283019966583443632,212692057929625910616795628322530791602,6154882267793533346930356730734165266135311712500276596917,162180745131974368052331511499049046202,736383088094209810908009872595943656690759585340854471,165503733912548318768011936215374139598,26611640623527778859129845882032335,20202993461656632660168403024515288,196739374274607258476056057037340283097,25962752021863400093072131648688348,25962752021863400093065534578921693,36348613611995264012430942070116578,24015492156778941693797094019338521,409775835226847417130958358717625243157410957616938225933164515615,1644360053834124851057981014944967000494368,204715715834702797636837746145349112113,112546911607397776044286712184767738778019303297339,15118059898329441885040861517870158155414298679106569635375549427052160478400867766613,229802647850511671546519244820337049911594367655574846187519261736642073104812,3410843029228949073930146899591168722046067041827050849610686239379889,165503815042186733374693632004379283892,97708643541792084438637597717119275448,209004190203027195483829063202642501465242642108880671530757198271,30831758462400725410223732161384919,1043086267455139953330502705035015776288900531999695340626231583320035955175072534575402193407]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 35460316851162206348730560456955076738597156685849937157364887108081300047943553413004154233792398541768253333999827914975765536913135618801380637096656361228676489759023565886982133765297943124228971049035356350443370123816725798819018657158439871633789481873534916468205400930498130144783793915154859286938732005883967501955660450904961037015359568875562367184661149543093463505216209961959635261363733190350606416040526397402355493114672162212178541983847856189624179394050018491651481328706427836703129029787033896205717839186873356993267001806292574255567556663627303525517925569550844557808028688275875253581916173756780604187753784778274334571143707752906999557580996668340799276943905996049315831282198263269855248746504316214480465654570824227550926161023919098140975496125536495271861736609485506922639322313532859109335610475104629387214710725289112321202227086842114196685627507348278481933745612009670641235394474254692681718011226717197810597656904408345375561391909318764188370362769567699591872740351222773367795198973494259751389522154263214083067159501424214335812847590922169675011232117402053192957915021817788272116330604509680869328683289853362222753155866275546426043429413120757484946051950073490717740695270141307484821483323590889173682907483294263684053808175126402995220670886003097070767783387471403003895542298377552973257035420060649948444137993722059036398332391862039683611903954604783995723117873420423069806945914774835812818783453095561369989169038627564354382326670380306795130872966803976630072995510444584397391264645197310659699375111525267832145131554288377792779956128092143373332997203195874526358481888515034400882230463504552159185525272101271828992761624164696119440019842166078704687073544698658072465572553808182957223550109517396554212777695789508469790410680226190367172528230719903277160789096848291840831272793466311785390742185445639450283609567546266457998906991518821957892402605730681998458950807422233654015000484930784863532964003927334139926118146957712469226763416488514484836942803579913341721510934683667580979813427693551384354106215565306792328610518954457762402408982711085222411080306104883565951917421677936142593498560885958315275770410148559369865918594014143969089875763139286486017424978282180430504255510916457844043281613782325907718489838430718948954209201751583717246204996281772667495459026273135404610538069310189474833461868027656494246333161863939063545992458900314452711885822688103367235897191492272284986619439972295481129003747934498880328228629660899164113343839526122792734949670133928485212366059886037213446643936453207075726588908480264820394429597487456111505267030072839495078207159231069573425765447849844981620488556260391129884827709907729408929782445103060496957581466339237642864939521709822889540952942729300858863171775007292493203389666717494884141044971160607977731730175266743651623344493958392360506898103164070970827439934533611317533870805104684268082594114456915423768979164170322149925667102029600607572111371552767154290860593110846341208454083812111340336333688522323410980954798150454530860875325768726)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [26936109646286007343011323707789867,1807715528376092308027882575648795357778477,43162096766047774152942870219264585,751328401830199965595201289394025873053751355124290350,220668398865760987745790957904384791390,43242750948432238402841872903017329,29856964834787578064664690595206043,29858083935000943687662457752916925,7523244424245250451756220154082006895483745134349904699294698254116267262210988549035410314053431324691239870,7413156490677727019181494073508624581445798888240964599349160297329263301325372897851418180516666955561800640,7082892689975156721515006602310845788951086114326413019876573323166779451506989736667002580555931510473069505,265862476172014914599720371986606068674,297767842154862020708585894520412967877,16414655235488411468259922763879513457773941707,29856974723800044570451421764785101,20991059131033787777540730499958405197763995657506442114786402954726287984486988562656763789373184707188674237691149332616143,2562385147830960970405542898855456413506337587041439641843693617843795256441117886878800573893157414595157847894074168273,180786691213871151963536491380830639058,4536095224758220198756466627539,22068687848796335998934887491474389,827662427258572401453511522205702636180439,42594189297145527381072347183256537,35374632025900666463176820036080603,24015016763624158979734246875468766,904926329428433474022939041685756474637500655778415059621212283133304143831692684391935207391638520435679,1644360048722908113336188652890461175059424,29856974740725743986883371311043553,212692057454238801643915383324452230115,127618220558274641696612097738641511398,10220398796649574549398609587084100723960787019508621597149594855448089945996036954106787961210583449679795175,44542568424457712653901311507502057,1644360053834124851059899494347431228150762,41945152189828673927506035142104043,334986226591504507170974256626002564076,1408687486448463336240141428848258506107578859326222161538103791973448033650478995327123640582102719530823419729226830420199426069485,101031713531268881230498279541862831089,10073614885226209972655517049784767159749806860201851605230389169727326881926373926390306773811535405740299253,2674044785497858175912212894710,904031575804392245143645056591249485087655456158094328,1644360053834124834132871930343378427253753,110356576607101797108096338200095887757124739273724,9871787007019083679645700750871343922859427683258224570001989225648476287325596992499109312438200027723174909,26936109663212001835288658740384767]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 48941701334913370721000696638605188166341494374318580694847276704999087788824137466516569406129448131746366296838187198644479958858004834340876969672977592014647447258018870581744047799882838357774567905749433632452649949704212599861304375842283230114363104184420099776512795944889916122333104665918940129452816436922444014517019748567335797659243834314470028684054699540813151307449239306914614568183462601332623979988484005386999721556290814542273737512972066343326899294651236330619146058703806466415008990720939035095219555700558643973053577127178496951514471884695687076729367858412854359553726484413544668142175498648352778451911666200958374270939516004219416052886869830898091035029569010659873361944697867977410608019736228732757280408557255375438252384046991227550334843935536349050919695879723448697803324062964972820847958109755709449615122917931195682241412872076740092845805171786160985155005461096569616644977638983667304618119529759722129717440116820666795236778983972373749727340061160103471149814181085601728327936813558166794128001439745788205769224605179857860557093344094548619956137239284184851179413674779299967026129327746883009876319735592184839283743742127135951307840351325736883715160405326906726904075093969746477840037839762608963452365371513078782634763321021026606885805627056674145929911663726742895684448382844619881132892127580664374656186976746237768035663821205744673980027236420091859946837444981742917428142503417702311207757937121393470913667357561619688613464739738802865390748917531604518177100775190133750683576625894384094546250149499544399729209558398077494194228230401908459671570754058019366062609427991919283332430243399581778350126063070745938442499916109024518534001561953098982246520958956517713466568084157843761599601029753892673276207886283142578588255011915240164469515264664778361888984090374655416455674335390984342211008185050022410978118823826576564538254204883299697052184307609931444606810643074668917343125680266835123432064915445195945286096358519702685429808171667281561940702151137476329715576234045720629937370965985562420290719900904502647136398965938516486414231801740293193540308028040517944457908634738041282376264764209952026861326471533268871673920523638783961072431009548801897338491498236272130249081461260484442419649807879294456313453905291656985876681474111141373127814993811673673885730016547157585158694796546887769290100819919744232066360349430850620191394807428816283353821807127743191745820525379560244277543252431506404067830306546540750093592909769334970735977101922342814274106998175147300198002027617457507594021363784629043546495985672467709997731569639721990451852185520701143190853305785331426070856002093115450238665408347387983627245815606432854933051174644589935557642000859486296978190280880298375325630311419429715889765950908585298427785457025805447807156539451473851242657927359551930131002004495994826192055944213335771899792116848466188005283657833757972187980719148076102672923118857331298459072217183788293162032)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [380176407275923842260080016913644009504578146004177922,180786690887057403723516010550748517383,10000222929514527684295906721008260791544035322651648312931294200654143968386552141751030351412367066170233865,25962752096817538833002882751960076,42837340469862738669863241236419602,43486615319706200879726026239841300,10055266896298289400574566422495510878123152882391687059900996332799430117412675777144710796687010082647544857,10128658852009971688946112691145177660228642962045072055860599175659811649447507291002951390386534104617292826,45434994447018386152554990564086813,138791064606,138792375327,138791982112,138792113185,138793686050,41944676733798531495709248820712483,41944914447302065171209562179834916,139867362341,139865789479,139867100200,42269195287456958222492404841288745,145238496298,145239807019,9926830973802845395912424512485433595538826700895081613311183484006563817856710898673825586412487361800803372,9926830973802845395924360452358594009438545242998263316971691357793762436351720627892789757712843044200485933,10000222929514527684283970781135100377644316780548466609270786326866945349891542412532066180112011383770551342,140937827376,140938351665,140939400242,140939924531,42593713841115384949275560861865012,142011307061,142013207606,142014452791,42918232394773811676058716882441272,143085311033,143086883898,143085048891,143085179965,143085573182,143086752831,143087014977,143087408194,43242988661935772078342186262139971,144159052868,144158790725,144159315015,144159577160,144160363593,147385390154,147386438731,147386045516,147385914445,147384341582,148457952335,148459787344,148461032529,148457886802,10147006840937892261027063318434433941855296939855236601189992012587708413961205440248547367511059427710047316,44867086978116139380684467528078421,149534315606,150607008855,150606615640,150605435993,10293790752361256837770155855733767506066277099162006593109197698308471478030868467965028554910107471649543259,10293790752361256837782091795606927919965995641265188296769705572095670096525878197183992726210463154049225820,42269848960903835281478738002482269,42594367514562262008261894023058526,43243404621879115461828206064211039,43567923175537542188611362084787296,132933509403897990269499990891456271457,127616597381139409817474135336864093282,42270086674409139736314939791774819,43162037289307330768059620097660004,43163225779453746131677400647472229,45515668438861625791706024665814118,44785739406633699313910045381366887,162184964378319170115823908562999186536,167502525438183862775128340907517154409,44136959851301934857934275641283690,44867126597033394993196376687580267,37192095212952838640748,25963197756440607443559670334100589,3288099321908733349558587888750,904926329428433474021178475770095774102270372099727123943989294107576086587569933819753195863850409366639,2931578632419250345192301827184,2931520601028285667213412930674,37159692081219339868212979138925683,3169281252668908119266956416116,3169281252668872081673844429941,3406956073380423186836915754102,2852329916837526664636671988855,4437086614293784211702045217912,4437086614293820249297304687737,3763492480381300689683561190522,3644650234838872628229737813115,4753961791930654664802058638460,4753999269073784576075503768701,4516285764802221305012859180158,4516285765982939033117443495039,4516285765982939033116906624128,3941811461496542637806823085185,3307908780684068547398021354626,3307908780684086572792720856195,2753282622960706511864854680708,216680227991626147811965585191812043909,2852329916837526664636671726726,2733473164185317259833700914311,4991683760158784831759117456520,4991683760158820860556136420489,2931567749578026538715247285386,2931509719957967308410813944971,3248480404358026903089242707084,3248480404358026903088705836173,216680227991626146631373964474400740494,3684254645279851767947855533199,5031297842006212819711761978513,4991675297235325671585865274514,4991683760158820886948710454419,4991683760158820886944415487124,4991683760158820886948711502997,4516285765982812925730270483606,4516285765982939033117445461143,4575694797429831507103957062808,4575714142308998702820923479193,4516266421989107470946063881370,3288099321908733349558586053788,3288099321908679299764377228445,3684259481425906158219733636254,4753999269073820613670764811423,4753999269073820613670763238560,4575714142308998702820921644193,4753999269073820613668615754915,4892646137836059539604564808868,4892646137836059530808471786661,4892646137836059539611007259814,4734189810298395324043813131431,3406956073380423191238185063592,3406956073380423191238183490729,4437086614293820240499064181930,4437086614293820249297305212075,4437086614293820249295157204140,3169281252668908119269104424109,3644650234838908665829293298862,3644650234838908665829292250287,3307908780684086572791647114416,3307908780684086572792722691249,2931567749577900431328611144882,2931567749578026538715785073843,2931567749578026538715784156340,2931567748397308810611199841461,3248461060364195340917863093431,3248480403177309174984658392248,3248480404357900795702069695673,4496476307207549781085215986874,4476666848432160529054062220475,3644649025913053013600563107004,36348613611995264012428742509991101,24015492156778941549673108507727038,26936159182022499016046890506032319,36348613544294680262278551577203904,29856974740725743986881171750917313,41216391921713714539212265485669572,40891843652658051479112226904380613,40891873368057206489992163032306886,40891873368057206489992155247580359,2003667657326918062807106406339650669417672,40891873363220765035519318435796169,2562385147830960943528605892560746930450349357495676702977302326152647864770428084445906625375252546576748584379252577482,35374939035030261663501614721930444,220665883797433188783241912310643987661,354244615838900883189965544579389297871,2896650335649181557428597256690425469670608,29856964820279730287409215859889361,38944454997077481061004461380474066,38944771949623418457329287430149331,265862394982955378107340423002442962133,1481023850745019859579198114395175669470425,29856974740725743986881163159966941,25513157721147634890832986995585722050992880147189117816739043,91714892801540740355956259979051239932860737852647,30830530399283615249872336041448681,37484250257423127868046414793086186,265863855375867962913309200399693518059,38944762012251852933385782236812524,212690516020761455292052988652118086894,2874757946501646635585979363391870945531119,82523053139773112096022519646668261438315314505608043109011117195874136743534739428916388066833851090113422005488,10055266896845168929155354244622000486377458805181581944777284857473142432331203165389991167865149419507782898,868893098436704487309668820865621686774271911361405482066250110196,84326733843343416015041640745002472275339838703169632769714316662010873274822758713496508897593353454041948067062,38944762046103104012139907586725111,101033011130056508903720690379796518137,25962752094399687139712835882325242,1341079759528382104999911124498852189135359725388961022,175397146440018657051985400766827420561547909272833,101033011466776199589308067765889012995,40891873363221060489695665292317956,30830530399283615249887734573470981,372204367015233805325378681560091399435,38944762046106646003185838929745164,26611551471292768566375994720818447,26611383109028836191610010159289617,66696020751470984733766391730077383561898155393595328294098198,371667483063232988365621621393456171952621159625825494210937380277822757197381360619739708469365427528336115798904338752248845602,40891873368057206742228918752417059,40891873368057206489985562741314852,3288206923538307164594506208549,3644777174263631538332431291739,26286993318060046824709804441834871,41216362206317068501699146976499069,32453915510862602248068972507731327,993845963730392202492330809936374427959917805433886102,1882543291191391613308884786303680137575810145419487713050105403549155407322781154,183030372793442924193276888761466996096569216090608428691730567367532436750806519707178495]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1311886934771469959918399816358250158709878691166519779254904856944661367287058214040459361690339711317634710389277736917153186148471774935415249790424786201006472718890500337673805209784382383054124889953648843589467041243325056422268179770672059771378231750634610960927686206222819958777941243923113222673069691021225243893201084616510346823394202532842094816423491036529393494265792483420261153737314070818467116852536241627804330552944971768385343948981758546596091877775254316658565104790475470704325988345884661735457146390838489227007955110201511537754552306993278908185188147297246556575309131790386560854949659425415888715830321472074669772546689568870939995329841323871739504359329705158325210370750283970859037041489333305290546339258835389879127089769805949556887457385931389505473100374343062387415978260942822300819556572363666782785394036870472671270760266778205202734408839179861567995572876802907057267327830550332655007634332897964539316788968063428179900806804434893464468908883539588626798775202288761470303572149024888387596147219624261780998381904250129732310744904109370548445700933147015801231094882263849691996667695214980159158290115835874602438777558848730415093880037044065822582099640263173498863625116389894275057689268932279497193877738545171164087823739620957160774094455783567073363953537503725702544533518819009735733012464291750366939194912713684983886034764347152256910812258462934297623970635708191897277111284903823928662976909650074662901816938439187226657980014965458320269986624484186600173928683167017955416636011769569283578616759235606743118452619604463244311509266076764741374230890099398345520112495379440215911882336235222003516914933310225417454022802548439422942872049527282675467323957242333275996601059606090929489218740370855799033503149111270947629109099526075214601568966156183142507140084852088712821006431442543913500707677911288033260101469691505360943734460515060992984869816178650531623877964380492362699215564049501882002396780015151107955025924841289840368918536478692527601261163572853370796451755673948454382474320549229255751269877533082442716251312187022210666303500070204936030046760153410181644975183613009490645664389726730500796218354175248227952366742850127634677790907411670427714034212317057701386908203808706826298648802752252746086463294769560782807383478329157011989488577184248769552568728619805666734429601420515971336365577788798076170978693869350050168658532466710691718905099258362791626306108103973301942675068827975102104910288959391146493415999732588381183976803463200611936610253843192830994848064597020234581094826124532758068532923134451853434162181008148372685590371200955743543433252423068367233875404909648617399239240470952687004261767790349596191229664269826596797992244928254022573874005567602332559347345821626038077839810285907470283801942642966120618969428830834741052308051361887738270457556478601729343840362589897787116689753726575428238187354917574180804514899575493656670588996511830123146856160290456440406489809907961333551311496542356168885068202487973632372281569940514617943992332287104648507691992840385674298292545848082984545976751694687035942190226761204204208225734181868233251765589541880311273587519708413856921874366778364196364523802324296175109848572206045284580646028274595730923836719263412520484831624667463175294096204955576800887654761839201602066717699175001960896366929553780334001912603044465163532097425378110804019204084827244130964141756745307575254750209471470348175474106743237383386968090429677887505179432016073021868283808776563274290458904402651932615190268721818309206631105741191679926827013201158413262562229151559368220488136370971353398684676619229860526804894660783484021337756723078553863629709511259578742471635501876660866486299436393212710360256331043527959558976678167040804777680887449484604599212177492297470)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4516285765982921018718397142534,40891873368057206489992157663499783,60668581112232381681842144953609831217031139583101666813416972,3288099320875715681430851163755,43486476661956663344217073532376684,15421794641439880096221444040117184486166451834314063526175659583321098402307946681972,41216391921715633288841700593538678,101248867491562818833801255342198914292288746921722165474498167,372204042546194121397460360335843202681,372203474559489802933572223882201470587,4753999269073712500858944394879,180786690887019922300633359198328100481,29856974740725743986881163159967364,40891873368057206490011954241607304,353595011675925481313622101479824365193,4991683760158820886940388955787,168821191800840131848027118312841203506587338118798,29856826164950110498593756398720657,36348613616830967308897256181634707,36348613616830967416983647238526613,676028851321021334290816729730123983022903589714894492887486754011037186174423732486384046714242972568290849995200150,20988876850168089428896355433915705799876310485581730537006063364687797008838494903321439854479170871997015417487224290605447159188919960,171958756401428789473613662015367300052038921186141562208721751100107408807698798854211920425455456831101669564795522019957511834,41216391921713714629284258033079963,36348613544294532688325962169226909,2931567750906282192812317611680,3248480404210543035688134416033,36348613611995263976402144514283171,22068687851214777970012093631698596,40891873363221060363568482614941349,40891873363216485354801648857945766,200727545010089187232423986059018802855,40891873363220765053538114991789737,41964343434077515671559410883274785456876090745899158254309677809013167787,2814900155290158374912647394560452309620396,40891873363220617479517355325953710,30830520495764334128664042811561647,26449272401930183902095358774318768,3248480404358008888690196354738,196739779833637423912041247776539154099,397739251164516792961963702,446096283949101959950210745,1030085803425866628615685379772,11683460271360928952060639893886655,9927160217100231402313022340964475863237346286636898154407689128102788127491147153692983524677554378440283840,354245183993966258135752028319805183682,2814898825899734948486219871193763530479299,196739779833637423912077283177338771140,289791500574969112473386972039515608775,446104400660633770826766024,2814900155290158316873581431276759979202249,343615741612568149783125404800753407690,10055266896298289400574566726037527099301133669852898803356807663370545035241252526695105708154560583315855052,66088858179353675268031404005543874539000007140844163016267474,337644682622696886934710375181049501395,3836087548218650282393803440915119821295818455,25962128096455789640779783964759769,269415772397458143863466829732639541073837354066745051,24015403000916416018380015402784477,40891873363220765341772897511544542,186104251986539796595883853344057595616,36348583901434321181318742463747810,7405832655303098032862185503273322958962461807224272721635,25962752096817538851017280993007333,200727545634048443732645679314963470055,244588255926579839505174628633081714408,3644650234838908665820970751722,627197981398385751912055581088469000659280015901226186783688185496310696637276007983735938713336240248559,24015403000916416018380011912566512,3169205089899388377286107469556,22068687852419423748623281525495542,126335341702675497748246069576639975310675573426700808406431003306566438003618110702196471,27098557110553816461373319265326841,25962752021863695313034909334673146,627197981398385751912055581088469000659280015901226186784053560905643422366826929191915045497047242348283,24016086405474498940258565040117501,126335341702675497748246069576639975310678496653031937482352218866340564692056483393804030,25962752021862366931282223063635713,76562253588670135731452097300838501057041017566067649753912788202471201562920173569943701314227771141,3644650234838872628229469378311,353584951580955029456525739244800513801,180786690570086717552731123186665789194,29856974723800339790473561267017483,353584951561122601090581810463697344269,5427436234807343818367428925200,29856974740725743986867969826723601,350936555684355638941192705867319154451,25962742176372263093350481607530260,29856974740725743986942745207379733,36348613611995264102518327780742934,24015403004542750683297541253535512,354245183993957794326849152608494524186,180789044280397931634582743388680099612,24502874167286566609022247913330462,24014897915335315691232747059418912,29856964829951874786153388748281633,25962742176372263093370273354127138,212690516010915964745421141548668557092,40891873368057206742160748763060006,180786690887050145888953636101090940712,29856826167368552865974546345760553,10055266896298289400574566847513625650104283826638350297337750580336087537522822176256836065947130425587636011,29856826167368552865981135898318636,289791500574969112473224703885473126190,20991079307324638012649736238245047707953138643472261145599030111545943337737808629600669473977910247718189032250157259921199,359053624936848659371366195,2703702151933648721566110947125,24015403004542750683273349849847606,162184233775764140360870569237741705016,25962752021862366931282220647487290,2931567749135250637747737106236,2373973971095469731080074268308302556960573,4991680133381361948492717266752,204715715834672573900997489475398571841,8789255660271769926165393288288758886803449008370795879597847293457848689811832163090060555370220703669393218,2814859607994071457883925199271443317233475,38944762012252443247195142530570053,40891873363218994166107038874834758,26449272401929003310474641363015496,36348613544294975410161736666748746,312791155741084099551831773994231803033489911803671472531408975360430647554983897027088211105377508127044504928753483,252563623901301424001135972225541379917,40891873363218994328232227413595982,24014927624687332720740317417150289,24015571418791378817263514471896914,110356576607101798486824804139141376371162039457621,38944732301690467236285229141333846,38944762012252295673268945161787223,4753990806593047240681904969561,40891804034950016888066559675471706,116933333969600480352173641170382078465030152787803,36997413005813749779671864846849885,14274088619335996136739944808491782799710492512,265862394982954168886372903193915430753,30994037522090575153807239197202275,265862475835275876673440246468148991845,26611551471292030678585444024489830,24015403025097441221909818387502952,3169280052597579674625787074414,354244615838900884223001227105633671023,379785911415946031409221619287234798096405511546458772608625272005235751625415908276128866210268684023785895198731218842198054772,4753995645838190659735691204469,101248867491562818833877483245417435758218292067462387318265718,29856964820279730287382827581806456,29856964820279729728936473519363962,25962762000337853134059480454010747,4753999269073820598275452966781,42269383506330724808859309045880704,45615444409196696627556248896414415425716113746960982692316090684944635646904488375977273953320697951173080546407760709916547,110886008230039816602743766519232062502536821908486768093861775,42269383506330724898931301593290640,2814859607507362968965365026380577339709332,136649414549,680960565339806890616993811232157346681269511248761122411164305775888096276321394357790790371945128497471264632444831,83125069011206895827269752347311206941261082934061136342929558882560131792269543242042253208519250126488052275113,197406017147406284754602279276915365806,44645758369276766894750703916933607416823637652192696425647420961900495311200600975997029141607597396907387885542,23366286704125035495188702297233384,197400661957367037026371139093591005163,108526532958065820793184911415044184752299891070966,7282849862568897135451824109155310337107705700857124395004,1238660052585704562474336458220418195351079769911307061643612569401568596978179419637174624879761892153343]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8394212545268827134546827455443951238177011135468103391003822715130152565212385441511293497800802388318004122170570016755337415805956341231363570832697525194421411355400756127309150810067380113877502761787760712980135729542562142096552012107025810513744350689007619287949244092410686045217483275661467186505343424580948210390955819253381017739971883169076968501381893019439905066124467310052368851486426608313754786642012410689196885245874705094960470685099669416341871132256038305407499671152994381526210164159916615796567719586266087692842368011184266778581028528810967483262548699317597534809316339704006915418104187884135472669306942925311734807320121234389873546775301372631479827991376784956795878936678718523916842425073431490362709047074790010961353183321240352542317273924737725337718570709821975397499791236081915086359140919406559951481880871411729632343580565118327579854574827058217169955987058403411703330496191448373370905051440009274759408518983792694378085423091682269410123360571637394380478457491916664608447047292786215103085150805777208727430839602523883087583531622148168151769675580663981559100691174295781752191906440222706691803257376945975367081806003475648625511256082144053498708768390545477658179452706993736143777294435099597325267010353096030131567248541120104000576726625511389056552621522255944111278576378900920410308986809402294291663304043686845002872200174890438077051242873742596239265173760401042867362866821920579086093688215492305343653145801207988859401993282236701988801743360994243047469822710628464680588437690084363532044626098105093464477704328967901747117127986435018679078473431723525759811391820620973618101028421618663675019356198382112242793669828722870331881143080710485539427567104365479456495653182182701899826319057749858596544263079428796872517810073075457357307417581551755735614958101064837029901015109565027157034784255881279834204634969868219608446280892988405804979877215786549852041583644357525041211688854833543262639607948785205578546747635939941414566446087322934466580525464313034023314411131425765961340777135243598939995746316200584915319494080925890325363310480889991336121064209653383695071748998780072252387624692947706506800518452653574596764949092102352856948988947922343576326024362186768427217652767538822826114919130708132850783490515936687904264087073088515419296574140870579141437194255236810817750274860378187758347525215855777048907500169799897797836653158949652580571041982354947323695750033003327016611935359144224111385787181051699812528422017019601907512918838845548138208697892012084805869501419878314580758582847292523145659527441491345938485221844272876074064187645775422480541911080261379397668676081971800462271622243563302992728394509701087291009571259130408538727478966503259519695932980847515239784355057910445133824241831064285019426116508200322349667485584857306707426540275332942891744067564459873998588720403910094042368612958395032896148872598919165296215392109045707979624429828338671332816410865164589420669532016083814346900406785742400662647622131525866319238986534591454609097688613658147055255497280357286579689242122187548019112470243652172391776679051740488759438917330762734469886267520210119712847989008013927616568416883154715485654958054600906781822002189903501706181614872324437196086474402529101282774700623530472252186843684501346690557630461226697533109644255920602188618820721998805537116413000175341770355218726998592624585801110100911475493717959940513772)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [36348613616830967290882857672153089,3049095516132774056459739129932759820212319,29856974740725743986883362989512802,3049098175319061122623029178705868187834512,36997581370494795833821169830860946,5578428951263698047934413268214591116032725965692415607646904209766459709288058085004354729426143869341097890942185216147,22068687892318255800852101250422932,54455112777958980425938,1426203646406363384273394833619,21905774882800077508576728058009812,36835133924361464179372770690439382,29856964820279730287409215054584025,29856964834787578064609705617561818,29856964834787578064596512015816923,3169281252668745956693143197916,29856826167368552865974538828552413,627197981398385751912055581088469000659280015901226186784053560905643422366826929191915045501447973214431,627197981398385751912055581088469000659280015901226186784053560905643422366826929191915009468250223384800,627197981398385751912055581088469000659280015901226186784053560905643422366826923146548041632155967789281,5268813058533514346204580944099,5199430377267353556949168986340,5159845313771883211573554452710,5467009204911340248280034842855,5556111869978225804651614345448,5476944164676928099755417082089,5159816296010221388152397011178,5318272621038750063339484911851,4991680133381109799695511460078,25962752021863695313028312264906991,29856964829951874786153388479781104,29856974740725743986867969558223089,24015403025097441167866622859057394,265863855375866753692341680591165987060,20447085624778303561417033802193141,16226640818596233474598515771611382,15577564092362419610404890259658999,19797969284462789320779285712345336,1742442458415038590910637794005344580049146,20991059131033787777540730226485266119633657289828492873212865688575724789835684993092412015671971382265417601971191803910396,163706025333054456176746963439358066351512062793982,8141604095638547941133592578218770630427721709496811460863,993845969037975008912787837884496346007271463129815296,46359112196564013962451069071174989597390396310582413026890033724400585188178073842103557088181899206814947130203932387809538,7405832655301804404521746210157450099587636540951109179653,41964343434077515671559410883274785456875522759202093493273469692433209606,48552154674371923908871,43829788191502278695176,26773830569670458164952863059581195,29856964820279729801011659206334732,91714892801540740355956259979051239862490114398477,984800728847886252752229897879882612347094704056277262,110355506171332270396682402819027104447519955097871,3114399134420688803989714058994491590768832532048722893072,1666118846724368421419410788357719806023953,4753999269073820613670762748179,5138005863615576079663559320276738053400821890262844922131976539525732188987076855325926264078361159918524696,5138005863615576079663559320276738053400821890262844922131976539525732192974923141588510347777615651722598682,9913349778684469736311933302684189524746185257938549249529822982615220832441549238319421354776868,26611640600556564756721445286189350,135575673127,43242939167307185580800907216591145,126335341702675497748246069576639975310675573426700808407891455647529341333836250700945706,3169280043742926342063968491820,2373971973440353332822661843203198518171950,24989711405600417246976269611571505,29856964820279729837049257687161139,26611551472500956498200064340236599,43242770778445114142980012639426872,29856974740725743986936148138629433,25962752021863399894898354881599802,99063208251,81344895292,37159692092101738279995128829876541,36672854840491326939714692990802238,36673023200336669751432079271696703,2177945402042579981707936028535229224819009,9048371541767018642498961886928035963296181382348410034504,4516285767311230720409042426187,1644360053834124851057833404948181504203084,1595471651057511637145781069908116348316134054427728205,24015403004543193477223899436587344,265862475865002155865607708504244787537,343610791872621557239770770623390914898,116933333969616434252208668891460359412122296523091,343610791872621556206735088097146542421,4516285765835365080527230212439,29856974723800044570458016686971224,1595404420867097256681728889255074673556724579534215516,904926329428433474022939041685756474637500655778537659264481554241972811593864709126624706521413208611165,32454083870705731396463146419362143,40891873363221060705883835736955232,25962722369331634455210688206870881,204715715834702798374653448307358865762,28428231306576003052286387669788488418811342517114994938313524170495115514253372847630793861721163672840236950041410500925795,43243523518530599723453031593023845,25962742190879372856670636689332586,4991683760158784831759117425004,25962742118342052648240021454494062,116933333969617100732574493059120497116948065425775,34753566459996380427636555832741417969961038425321494710163831,36348613582981044431769426878962040,2562387610757402074276048503447340147759094643442148843767931460632753204385642078299958618415450668711549063871936436602,38944762012252443301271327436413307,16458891953818143569227199245614054489710500226,40891873363220765215667701577128323,11330096293705026225103510946061609143865776516,446097317110909466358946183,119640824322797747452775220116616288648,11330145295695172015183181723005793163738683785,5659073776133474810934670376909736649133627621369068530727864055928510248381315752115219125750828153781468427712160962955,9913349777689701668800998598488774892303498512542322068949075109968838220884404370276408036006284,9082823483118499079651578362887426015225409326984335863436258664899374817951158218523022930168316791548385677,40891873368057206688117553503115664,760274131699843593269329179417536296769916312359831608335740115346,168821191800840131848027118312841203530778204543380,40288013329350044785045,627197981398385751912055581088469000659280015901226186784053917831905461988518774026260819316064582211990,40891873363218994328232229829515673,2297891170954439507351533885852,40891804018024022215649638399842717,1131140548388391699289604984681590938780411929457739035850072157191172154754791248096495271139376982235551,38944762012251705233330202360158624,26611551462829402259233055093004705,29856964834787578064611905447106979,252563623901301424001135972223662070181,38944454997077333360948881503820198,40891873363218994148061854039775655,225985959905795665316196373801070107048,627197981398385751912055581088469000659280015901226186782957434677645245178174165567377833232305292941739,2783042760341585984931855702446,42269215117471162128203851665414576,36997254528935653899748888864332209,3654494503766829551582275803570,20446451664059604868956127637313976,36348544258338844324355649970379193,103857689066296004630471642159455290829407697806589199626082746,38944762041267400769710189517478331,30912432514701915903784797619132861,4991680133381109779898933352894,244588255926579839505733129961919257024,289791500822561956476607513468725762497,1372133491951551531699563201354615676213698,719027515827675724544910714591775216062267481287846817714588095562090196819348128952507081495876911339978,343615741612568160409747186292697930188,7549680322524564829628023514660438585226997114362181543090767914932691,27098418441924980053435779555826133,3179183572912907672899575454170,517868495836902060307058383730722469274446092082190813,29938094473203659080596152629402079,960880333646282690422423448298592918756567725844503018,47371563053654512605675,2941594590952405942802891413998,1104537541719606767881145787784713431365877260693379574,253903155390880393044392170315171994105,1742442458415276322546730273846432054680059,904041075565377921905630841241999991822377204750490108,2248360270018290800717692246527]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 13207603022467672837443759567072729789822161108199238094485018442693725029820691227255721507065507652202628170406485010302531823344058123571930671776083422409540888986794870971591017119867463844901154210136867096184148168205614133295174282855465378925891869988705222438261061313148686462038604796461461640567523312642573508361244977120766583659522453488604826548749191778235582156623000417836312834183962436955667495476286324327983919026761839861146122644009165531639383993737004657935042510416012872147416222718536211852800674196035486573867958568355669831932124713830434131807122072803190020626540330500496730787162194155672477276653814024345698371691338711882279612110721783910200106217059294322696397560591389008188116662298055174996168196890878984684326041876212255869581581265508329662423001069345485459911139304337356676806047957743025941516696749972937688833467928316736320113415123561520389625007226241243315299370918274418947404693097367022422490598875068243459159679819082131986902979685934933780185465095588850273156547206661140986913073756533997048051988136267566845153963627262097826093617385055508943186689484823757941142634960119679233739795391013051710786699559085904583169616709010740068176426618801697210443725477973571126429374424852867299702192065352055933198624318773498975744983379604218644454696567669202724767344035363904828799048574078840136618093299995483035913306851924928234410941805646876672623210583418851369042667399269425467807292340590008515271122403144717557299459430600263926955117861595293430918006698318914011846997797141713109086011962287482231433264256279772146489581376077963017014371440392653530764820879934707306700953582777215207198638548033979783383636245833157364989310701384070872258246640014090171576134233778587127479279387123600429600283617944277882120802650780175156300519186748620145212820154707607385135740962452276709479368099239033928695594847857555824401559363937956019564044359886370367581036240541602711641089830053971863828584248723538279154088992772356714437707674358888596692868127274406202787193324692334978563822412468113116127922605165986794731010667008781881153157205300121057723936374791585989773425264205598601438533551418610880445831558605854426788624433233400273948887268394009980690887174570901538555077509400312352681536029394105392753531943664501894591710337735983627439134364178445915041258532548099171872700964415926439499110918429404891475128602082921269059704112013857252515525361969889960185081590208444827686583457910331565317595868876587494624998350187214201167289438420484799967048805047958425147365130592757228302647516254498657073699567282844297136751460604372909811493201544547155248150977822278020403384287320793002635929158395415279883367367584234199905584084074573746034158119533158332474004961064506603944180261171582723667470517736165064883673899078715879837962453529765605975921390837375126107744571486127771211233520232884460307972771827537622685609139472104450376954800538007196154110860558660931635367269219334151232882427661150785508222629845949870352204782468500958740714369955266477668610482584674601469954206311476302327008811388625219538497022418668241166111088126652559830039621178083920137880138041580508857351812645534320450910703651274658687050263592895906002376408166789234084731476634958979757449191577502054340457876083595807838571768562516845366680482695743471491938876238880721921681253251141858759791817540537527161053834080724423103634306109627693280173752416636052638785301114806868142825570527920677740642943063627170662653345187080144360200790)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [26449272401930183902095367632689664,348932653486757012514218377358037031428,42593733671128260689424696788294150,82973973315665688075846558647488297040027627625235464606672388674657224153039447012080346097214711124833668798985,36348613544294532688310568200706575,388068877769407265973049878,388071239078751689385286168,627197981398385751912055581088469000659280015901226186784053917831907455830512451400070175026654197422619,232884070863470617004330087790907297126902517900206038534664390004694981784831499587495563677814679951310544160952797538874923548,719027515827675724544910714591775216062267481287846817714588095562090196819348128952507081511272758483485,316832559924097471958480946502712737088109574617705438054306868535508438848786242785288318914213101232382532054090481300488165918,27748782766037111985915519268756001,18172376793522612596866914335737474908540895977944858421214422925609658980950193726188322822669539404893007126519305169478822899640015397,2703769857682865580741826779688,42269452840646544884311788559407658,1023778252741565632822899702773044171239086309555411501,2416733410593332912086616513078,446099678294150901181553207,3169277632975053034082530236984,2009142084206316353665429595411869469874745,29856964834787578064611905178606138,11195665625187754118371030811754408379378932283,4516306319640423952865722374716,3248491284247627533779473308221,4991683760158262372412042156607,4991675295168948019971099368000,4753999269073694484289868012097,4753961791635416667837070056002,117294962603305992483205987340398834979784388549189,5659071313057130610650765267477415722337694862131642215196536918015995627003568091174313903595351621191210581462075152966,380175675588462988768275641928414807704264011692481096,16054312505962318155677638642232511947394987752102470748226060183512089430674161321869219876411979,5278679097571677947133996210764,14674674404379469239460428492884139133164952141,2009142084206554078047524597867788462299726,134831242885694185532614019599237824513960719784527,980554908393378670689491458649,194748884720298308927348689736665649560902680287834,26043871814793216247707131812813404,14317769954312973076377648522259798264689826400,27098557114180593920217206789446241,960849642111833397276346339593834567287377904118372974,8032388858218151860399957738625648,45367528243378641192497200280960829385933780137195247544843187883472070639915588513356725779409244043031835364598170735712881,227315350190570389196951915093632981619,36541956938209240966662420811506031286971317459573,1069699889406013868998261840504,200727545178449032575235703445299698297,1486409877147907927196495103754901710281339,38944762046103104174287089580907132,312791155741084104200540685608748149274081403115218659233296341559768673633215290824892592436072205217361250096355965,4753995642296361760984998615678,904041075565377933207963028057686032226135089380334209,372204042496676520563914927684375878274,24015393153007870083274670648597124,2373971976685538869406929201194690994936453,14318020388172696730525442357800960131483146890,26611551471291883068604057329113739,3288099321908715335158465960589,353584058986549653701798473273676438160,106066052055261778236043557234572999429020523770869550491703953,40891873368057206742228918483982994,25962742190879372658496854553041556,1742442458415266419026415990804232861686421,185630155584802529821156445478791077754420914985625,1508709613137665802145415503259554294069479680612375195,750430433181945815379398576720712732711729806218020373497479961245,371662855671451456625300481744297576920740866843866019864393101865227914673972710928314337769727701533624890026257998665331350179,265864829109788672645582608886605028006,3307908780684068553995091122855,3248459852176353591022632311465,20991079307324637792469389340240647162561240105885359310941788675029886517274958816776946944072667491975821171749111373863594,38944732330706457938608985564256942,4753999269073784576075235334836,24015403004543045903271312713063093,204715715834702797046487874998929103544,25513157709174282682218376104739414928141933905928956340705982,24015571418791378817272311907097279,180786690560200124561358153000472156866,24942182574112806016535927102084763057045329491533917940541879268077070932418602409823219865936245275979689468256521687006055918769117895,4575714142751846661379248822984,22068687851214777970012095779478218,3248480404210452950499029424844,44945903644966468406768773568964820125790593194703,244588337076025294740530558983204149968,29856974740725743986936147869997777,3308016377443467717804030368466,180786691213871154472293705198686739155,29856964820279729855037263354239700,9078979841783096167856395883103453103276559506036145066472358355316850307678599233237208587672278,14274088619337862504664399796668290998189955871,6471137617292096751133777456745589411463418167251852678410321908865829,29856826164950110480574959842728742,116933601584033243986783655093547179947382937164595,568964071289081647681777288531972929791321991929422531773048175130336731316869801647902782099055098043248,112543654968936352920353586962009383450412436822898,13070103765463135331502226614322835946057890073998031690612,370992546875965537599177610133549739008481520647513591667190776169511076366119154156019712653386105221829992521705125138667772789,289791501060241607873256039778228804486,24015403000916268444427422236154759,29856826167368552865981135899106188,121319354978374359577964099074269142554329829448663,69453621983530474570529454166500601781170047582613234078357467717109189874613729819636959540578196442,26287161677905389636427190722730973,69453621983530474570529455976856518174180015380409932523162141938023790477320022174660343006297693150,2562386379444708430228517973130263626494533461457324177013296619646063396373738243740881226535879659202346901106048736230,11389181450354535358440407293502849421255758460047147921834836136024235949135695182197423752854630172537872228358714287949550663617563142767146802175]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 18479815308486201978883667267118710633107637327766649483375193839436683019226973977404396395152581923807455093025569178333301834036358378414400300835353419538729057239206109115032034938112438289823167583662597198813145423270988256329487897193588400264971910126072636138413906776883068479151206037080227434319958154591618583113812340874019458908784198449280931644276800219192514132958513647130884535315520893273307571568948245923892983116294284330948069983195814379088499238656315658714002461895998518906606733326141274181829029145106706027207108238290877266872150392832586492696257652248694847904355121826800593631174961832902300481657739419996676555500176732910165345361793830895107290596747770282050642494864028517491935366575661190316463969912430364008138313397117112513886819389233607781538696847058507373785794935017295061624969500581604981885108146929241980922646668147753819611151347821240871111575706290938486825156533788969417456886661904810733611001807498694059763025239528612468453308561976445550588982874742535543907989278428607968536813443295554562217555685234565389145388774173385383247742930885278997047553334973191034179656341744625659569014213156106031878131835508217025587696396803664527829580272991227483480346207840635478697642173845577976578911415374209551493156298488158758533914626647140832573326391677027267145752840796317349685552913373295962237520749868444611409147557544151299704555938825594407189015901668892777330069154137198701110409707187363035388196181899671503486050456990226892983139812318314545404135574622135864568649170305938903999985212826728958127286936130367302197804573093581915670058745320558370064094088797737642320601432605200727587421822209909822050755170916071910430833442257430244495613085832922964009634604894913941377974011675103605946198273282845016317763553335988519784556287005762009427614978671800159740848455991321468438494238489989859662647115990155113363857172967622854285155040839650749937259685265372652886290733303591077021146978397324900644950028642291584807006668915191034772116956762461426460576905565692408544441423085157293718880726767777799026272368439141586084240992832433673854420117867070171124630510892511527693864017020206559393021801624747971699501561449647087847884154776109524372711972326647154769377133756589452873382478274865632841765698043727245443105302468407898534851651095642830580071611180934547905488557970946082511160443113721469319874622962042261962237816648936363464027964251911580259093089689125734288722139834783147646245851649854818186959437164898136739597912446754845344460773502150287478902437482402234137802652308128157461381579078615054976997708870845210043646879791688884841870095748840110291434471480679455503208950425217817405893535531736591818803820635923446566369774914675271362897140111907869580115510395401032150770715596972431963460311391133855988432598272834541976939804930164735106378538986903003466098422600869844302551574604270733145305412076038337669380308397182049729572913284247331553701095177612251163707662187173180477419892640550548065817940751320719505188963543465161092173232920102561461534406716410030543599319462427097637505823026317417407085376321532192776967226556734736969676366636139920618795222209724431202629990144944386513034378324057243943146870958056293635038704570643675938497115656500157498809026)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8478225339786434884097833760559155490865141033074595507577779518519889263160772596397764526578735,5486522377953713192277177360387315661870832688,33207904660844987030578,343615579333458902830439810956124036147,109644420801013191087586193485992524226110465344619107658613857133869666427002997855644677487311559733,25962742176372262967249692041452600,125703770752719159187607211191646153839816340675693,252563705030939839641123597313348869232,42269215107799165185404467014704249,29856826164950110480574959574228090,40891873368057206435948964282637524,2967429077461865220762482914508515754777944,3268310416200443119517873315178,360820050377098394550791095353656158147143237950986222723243988299390797196357082849121210734386467217554868952777876839268982128,43242859928264339102089824987946353,204715715834672573900997509266607873394,10348721929557946407712505632402277769360350583,40080557161152999622339805307837817,29856974733472189105285956805893499,11539967888985811630316493527445499338007574473826052598832654864303916421249335326123804400111356058674481544228543363870219923552836991,40891843652660117640569063149837696,40891873368057206489989955955891585,4660951431707867745096526107793113419333166585245644220938472793106685590756459272373212827755108214268599682,4660951431707867745096526107793113419333166585245644220923498977144736969761975070564799486269933115370741123,568963797815901824352603284642714040445943186675493679313778417127280955821738644480739296267221134843268,568963797815901824352603284642714040445943186675493679311950558826050520343625749206288823183932437667205,69453588600573953168042393144862553765373924154723349525384589700445376770218758768451082259672440198,568963797815901824352603284642714040445943186675493679311950558782492383535751948509462665627255038909831,371894615992601448418451271687478812480483958995412668945307105089227825905715527513201280215506970400009580087188872,568963797815901824352603284642714040445943186675493679313778417127286937834517318966582019974410541309321,4660951431707867745096526107793113419333166585245644220938472793106669257202847067326966880921872064594419082,4660951431707867745096526107793113419333166585245644220923498977010932498570791331715583848432440842228178315,568963797815901824352603284642714040445943186675493679313778417127278961979744967105306591049349670739340,4660951431707867745096526107793113419333166585245644220938472793106685590091682975572917835857429228045835661,4660951431707867745096526107793113419333166585245644220938472793106778158858699731807059785330705063452188046,568963797815901824352603284642714040445943186675493679311950558733487734852850558066395067595095191690639,45397291991284356496392977500912940976621577025807210564612677737112091426258476556932100307371687850421702991248,4660951431707867745096526107793113419333166585245644220938472793106685590756459272373211499553506109356613009,3046560694211391065443952817663826431840124592090420583999955804890939376003659620100707955210319190875837312513471520146,371894615992601448418451271687478812480483958995412668945307056037396068925819949988553069693933880726611370663058835,48102813046639812374921659148353415434073311781714193956906029232731261884854508952031188473499076243439610862996,5871925420732398971548054095257985282479652315457475170447541207247649849723868828335848039975813468932644245,3228125138764376825654134634441205180300726846388655529123628576559386602379084950051298716591346422458433199488976919958,4660951431707867745096526107793113419333166585245644220935479637753431901579978125835809880130852864420584855,4660951431707867745096526107793113419333166585247251281594348405798516772601572281133748334762406883125992856,568963797815901824352603284642714040445943186675493679313778417127280955821738644480444148362041782017433,48102813046639812374921659148353415434073311768227636596306257569772747568937933441727273188406236018811317886362,4660951431707867745096526107793113419333166585245644220938472793106669257202847067326965257572349385287769499,568963797815901824352603284642714040445943186675493679313778417127278961979744967105306591049347254820252,1077386674576124399231297779346566560330276858094021149636420365280518373955413726107140555160004981792157,354246563187936337726579473214343552415,244588255926579839505282778795813019040,69453588600573953168116514559077856277268746443289244111544520908503485098104173636483902670976949666,29856974740725743986936139547647395,69453588600573953168324035694007858896254427567984501971400303209146437796468639025323084483003522468,69453588600580916422179082309421931259962670336588679069521047639915593141968827321777906285851811237,70273907754918976570609226393459521316953249224697773875215107589851808898921471256985349159817158055,1034939616673148789562723847724506285505998661263944053482216094911263458116517622206418754984,36348613582981044359694239849684393,29856964834787578064609714208513450,40891843652659822492663888360480180,69453655358327910713088132932137481943220686187715891744107518794565723401606024703605632909707419066,1595382863628683746732840535666752228087485845148376551,43162116575506549524145321444253162,38182550829014213066626556435875462375533612102491907687776078416709099742189871369922751254188403465568756276719,4660951431707800942538718194656400333360824128230667966864414187397152604582863911864294727983650227599023605,2562387610757402078755264514614977595667700818695649221501952963358442900502491482562579351755806646646427274221260479999]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 226373464378077654897779746114359434501747586269808914834079386431772777859968268301776746562444568673107392391197132323220297274539282980799405188280966141630049936934438270238491963703966947869426855004960266131723330494453345561946274008147110000113555409046246738748954650219180313001841993754833952470618775108930027160819561715357298345517826867976522893721702417684268183418584790344356940252880579216669992447742465997274074668725302198181543937437702996242888672761571100091572569536973602922249758105882155465037543482436840087434523457511531076133768069798060464458156457080235425504422879128152525157741955633121130863741601304946998186244187076395631462185258130483360019170817290343195171663509520137576107404640958960610318820761995631554474429947461688405031647934901644255462972366978397503077122602833073497479604283315385814715467063948738504359005008166554151745122744865180122974612585029700348340653333408689222383084099254539543722794498974672596896911896847302709844692961871382397521210583951030528924464183251381793299100328879065591939621320626679664365811608190632563131011276526288223518110084719492365423755690389038955590176390742658050981438252854706139748074969230543019436703067859382195913898771846872962981473511813711695655327632257946286256395947834635386481678898457303245705735853321245929953910911826847447331997798172007622585452350739741451140987636939720225904585239973711790309211989631615088869344466758198621271010847863039848544397969288439362466143125233980474351857467690441802569232208829357738774722505707171475288017107253626893443117413610968214160289163532108346347899907608114158852612846643541103359774399503637476748899685613587808535310409980735970457760743957204678798310467320909502328694716517211294017919057452634801055275710824120395305062375421065618090498560994235928863319134039142907954026590521069298934574171174991243122066505886067800607226045471008439289519451997206963283913618572437193472104279695592876571686143911299737931159189448889285941507003024722635799781775874816727610962568701751500248928394858106553269674957973924563819907155138920910981463561840907000035450772989888574740026857409346832958216755272074207627207331135171977297666778202736539006654973167809134757614442313220509234769427518299926084519959798599250686501786058386668759206458583419658053265848462188347517657241943642880560726995613976431476111960183107758335387412099499120896657835417128251773187813852340382699323528823176319862791466262245018685254295605871021404700065649315174183598674614233688494271900440486376425276839012581849153842829511212200551373893864862232137237831223721910358302582355337950359973149939580048876199555609041176293154206563270287225444903141917162186531293299274356339081141906639689123352735324027015843072532230998574343004033467761683148491171381006522637848412859196877794551289851694280231603976964688805155484837945812707238935249512927094609050855393587118260788276186988584286240930441896311961638621927926184987466342134952689775638036329926509044635784060938572170873137426424546015597309)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [38944762046103104120243892710252211,8478221264718500142583299944441229710298619014530127632417598112877130060389366698098759898865448,980516218044207988565208047401,69453588600573953168042393144862553765373924154723349525384589700445620159134002588496154230035423031,70273907754918976570609226393459521316953249224697773875215107589851808898921471256985349159817158457,164065735612576550598403197343521080181718491111239,4446855936462437481309919485768,627197981398385751912055581088469000659280015901226186784053560905643422366826929191915009468249954950986,3308045404797508479761575780171,69453588600582905108025833253527704776135273251090942352854252100262398714068443528820401040475135821,4991683760158766782167377420111,122767925149711262937696751333489911230160884112838241461338863554029405598237231563486572648239046486,23775039039284600272169430545164982309942828898,13384328711061180552683861509520571804141607099156654785792258173734314773448360634340517267742563,8478221264718500142583299944441229710298619014530127632417598113201945722075664103408879643238244,60127351070441838501715812237602948687449858211073930141456235834629198265917370382685017816023794803520993075045,609280023460963319224792342707761706202874341534791704298361800425892080519848897493761359406425679437670,609280023460963319224792342707761706202874341534791704298361800425892078410458486836327535107902932098919,609280023460963319224792342707761706202874341534791704298361800425893410072363236068060899904855539294056,609280023460963319224792342707761706202874341534791704298361800425893410072363236068060899920251386437481,7339764534966044779720696191240906490218082314434983747363375366412893756947059756637603380627194828667592554,1747805223165612392653747998189517231202155,5159836853800137316764074811244,826535263452210327648864243922900801180673954766552709183660743219379891375287401878852932611068934594413,29856964834787578064662482176483182,334955235183481624156939671593095758528320721675451496465096519578226422059282566393319235930553617070850092140961647,492563259969059541006055933850443537869141426332569572636963520081028675939231667489275939249421380083412766440922992,492563259969059541006055933850443537869136902872665115593796971843585157603098829259478521278597331261330776540684145,334955235183481624156939671593095758528320721675451496465096519578226422059282566393319235924507659735146045141786483,492563259969059541006055929785323828429198735841329145266757400062882899783490129886768495558631232926847981246848885,4660951431707867745096526107793113420768783751855844794181575495876321832538914032373334980812805613555916662,3307929335227123279076952317815,4753995645838190659735422771064,4991221952192211511089498871461983897213946605853013641612179869088907906338475924161986241910448972728737657,609280023460963319224792342707761706202874341534791704298361800425892079870811790176907815763723044364154,29856964820279729855037263085739899,334955235183481624156939671593095758528320721675451496465096519578226422059282566393319235924508692824876166034857853,4660951431707867745096526107793113420768783751855844794181575495876327277058245120692090975087180341959565182,4753995642296253656997729050495,5659071313057130615134903126915170921677699811807931701660011855350825750536218724412455514931474016834759980261453176704,200727545178449032575217684648743706497,394058244478073342975358231743311179235928570115802676894974191474534497360728143316727775914862325803354161303101314,29856964820279730287382827313307523,680639843986481615771733548460894599683972,371897321568705256162582286119860432699324099631724802401333296361515373492844112784188420915514636431749051576328069,371894615992601448418451271687478812480483958995412668945307105089225998047321730304548404776762858973035946261454726,45397291991284356496392977500912940976621577025807210564612677738939949820045715837540257643564906249972000857991,4460688102808745235149596245723932246663077768,2967430407258006159068145383198879702982538,371662855671451456625337218039199448977390015729191832604469819726719395390284759799663046025729046155212127553548308820810375051,80118145535012706937511058643785657791260051892112462872381565876050442490569501835767886283037821621287774166924,204452714701770815012043952357595557699584769180531669809380963157579195190851069278084254443622205975103817547900147638156238733,18172376793522612617061674124788489053220442402526350253126446553505821173570305660361283557063689617701276929748590261033788511715696526,184168653947468969988454040925238543268977158266768,11988880292739590361678332017304753237050042892471093207553909301379800895520547047263926723009993476577932184847239451095368105370665530035777150868,69453588600573953168235096513965234059775804091717984727856179151593156620469186641421223678925971349,74375002863887123928807668069305061386864072368246856016274469971286916099709784156559215289172074390,669741501215052879916647627000404743659415,154207973622649109478481197839203606424,5527943899511873984116205664767979385121804725353929891175447564603496868493102217136297826906997473643367392729874145177,371650791369757827897403438215098340435727568465055694600595795277404377119894532736488432942604964147452623669767530453116493722,5376637732641374983650313248539807768868554203972015123415648762872677999680594844357985418057235220811854692001163354011,16764226583339792037987709406319392074739913396111098999013076600796912792704857782604896565909656982536631630145453777778815318408404892,169714663448075957775217938248922604688998581240931339593726686994652334785190888500134630886538895332252770580803623726365637233862911303581,42723304368217646704949585385649339692798019636196977801141517308410020399154057743733665046870310389774860763956565514493854,2902226445225170931660717053682197175836578,492563259969059541006055933850443537869141426332569572636762652825496302154788922227733293924106104709189917336510374,20028078284501796783158196755610343333957836713,298447060042296469921267352252467257258,1005714842826434664493459700486172055944229965897814337132319332281771097617627580699770739956763580276711,8238815992434152771530421866367891046628040324878145368701033666456390091144612216335455028199077582097981418,2009098880077712182611919666799948358328303,11988883342066487310738464002333541343777916942356199428843425404599107272927231819917915577063428311056823584693474931855026720774646608538460332031]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 8885998125426971910801134820133893488866008078919672362539242365834138525777958772064193717646958823007288034822300828289008613016270232346095074107704153943268694518497174215779501261233186773240821562972811126381033157084614419642610413903101593207029371839422699282066034253897086859646865077475437177420135662513697828502284142708000438650098017140509432567148339465159630865952555822803583615057166733135016078647842270953788337082648423680666827567621522323151401570492027607994775272420600555632953524026859204562685447228369624501441092230038697557343068669539088134396716986357606163261760357133789200327886013192137585879563289852185654763640568460522398492717789283340101890331950793194315624988081227156673331801943093479784668764847790964299161143273803989972835946908520103847657201994239668409269592932459865915033338497478196426032147552166548471014704952301973470316487878928156827067848707898099873797421656421304325830722790546490843162819156751452973248705516988896955450501137976875881991714163844077748643877548368245570388915275597584591614856655517928068212185853494048752098736860893979368613801499429262619400751146306409946447211561202953268973636321382377200344812005751583703501110416289293545664327181676451547054300939854521706082731459410177457032682835527247536106115941951808584717218445790645133439063351530960363926769642808951313396114604646218854430637907219940657674222647660228460438639965012461404529035542569736298229542671355955248965473236983944886903382319370654925821729127904275366967253183458384231614317891990199803654696186602953888188528043655254528340612818616804592781722125316940675128766596467188742134243490115496239687846818495320936357971053258790561517760865503778786672072541862864200371355680481620222414022794176155133189872835566065111030767337371807173346158863207608050959826421522883339445991720954416641733670607170514733826491093759101844687983404877016445125211670458554469869296704047708451003539115567573569142037022806928193256311341850256779265686977671234486803080428877795517343617270255249983494931194768425156964550136724432974572567128539931936377142677785700081904053967464137638704462679098426641821578165709612583015857512136979363679669117161751961472346087208755851510628331834010558120042247945078402314739203618399040331317517043264400014700918049057620741674815912788696695933913080196481801503074223425656778162371106356957027501756072194603446776018660828571134824962122840909500386593979842512367298199971335546315535406783292977607046463289424873134633508404904262071096643844747300561511076680268725070564617067574136967219824244663904708447369663975351801846680085181434098187816533758569610174260348754650658524709877383297023558510803192676844873277373674727636982597750567093093832620334415801880032482031871857093980824115684346526514875519796486073490294244060943424447550619897319716669718925556312563042332545120020925459562509839150849973117424910501666467609835147201905410302129804819086450872303973023286707703915861440254564135329258231711812427475301647745125835300265053439431465796892459436394678952)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4991683760158784831758849024115,122767925149711262755549279844282434085429315566134871983612150678421674318186169767660740796664094988,63580986048788642915276079273354599407539844292878,517868495836902060307058393636662553910304993573970191,36997412994932236667391085199466927,122767925149711262755549297937900791660924361606768595558579636072775981894396312562418313321276088815,920209032300070546481606837037200563538934433689937755365289289446723023988249049474355709427498577152163322529886873475114658452758399110448889401933144575]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 679481607446634965645351838044149708848244378831258634008835826931202895618238006091163180181397774761190207341888748207473412524277463110821766211136188059421298267118939565892737230810662162429290057462178462518005050672184145690952535322264211137721229781125846424722811135128810247233413305411911183008173191156687954099211349267451587859696170721132750412361124131988062989542048424565298330446661159884848044929774121783443355862817478320423202633067529127584716027926828570035393538457313325793991879848738707905775665634119134474930516714059917367173289150044658245282377658878177082654480389165927497376832384663845620360569965156253706680832938244846819871786840395400403752355100689793821659361198415632190333219722601751205648210731038016941894426420291171622480537936094004919175484202165562632258959243273288418893603991500531375845012875592431999612098113226101380852075966463085799120834409644026337041064617796580950710839365645162043662247597411540349870791494181865923559701006574020682850496467563196968923457149680814289821973575835079740969093757972861698048009272278854949266836694836257275019758836932817304107983200608890322191832291235012891278379537294111041375934305066583696954794195362709100737916653133859057625737823986339453615948726369735980904476982004212967681514054049377894015147228750928463153010611168011225036699572830828311613580633404557344514315460230796582505808005234723628047820859853869068872735462997529052109820662894511457195164828935210221574041356579959489365250618204963196178949488979341300486451511196178751204903162938416873231503190639742127654676906249243417446414448860683386558407899780349135309811910991498278660841980705698456909903619741272198381060999596263001759892944099435102500380957244615639660942740086713379547584698910490939098898698123242931163902347572862358899584612632860028360161522468619980589331420131141154139606569164819255419341653828673077311995977631915765469908408042295543307987901402835158995401534351724425124933738729782652940575241272272863111545892996876187176105927979447187352174541631967950271017547856707902765208356943539223502441445448717717355572553917339644885151302872634263863079315913310830877581890843032993719193341413927806623685055682132090326745495922429589707940184629720020519933557956897318673240524469741155769322541523401367488361685270453186692145771418321930785816952293446183925384370251826001162430295277219282871281640916244096407241832870542113151734320847484504664526587401911088484975232258110365447442270681311382695314285374774385778926224398251489492711584485958074749990599611213915887006837828842502804729956458761393015609757716458171157470729595744245015911073073237604194263028486944387949435748985282041641837021842177551602852166146068524095011031708)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [14986318988001863129339511699741508067069008247819198240187030112112020759361843646742478347936508,14986318988001863129339513135304748199506276034248417593808324221942686970802247120547516898190142,43162235423795835588514793758565184,122767925149711262755549270796920940360154321555482466372023985708306029669172954207610405207899480923,122767925149711262755549270796920940360156932927896078122028792882871489210125363057617791214017422193,122767925149711262755549270796920940360154321555482466372023985710300196181403986443692898954340574121,1005715389739248411640371646629799189268944644767251845861972641576804622609767116681075170739911837983700,8238815992434152771530421259209744433467457294144575857070575628508468499508858471241718114972619345659798527]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 29382256604441706144630125479564296764904702824467037269410919095246437756576442039596556227689553364935339804899275261804070267332323964373037772437450085493687260746631980278539697884824028212955603307293394398919922372899643451257096473160498418050384979981747399954786583107356291508437902243242441669565633709467920542958011558161472860140652563724941791597030661017403259708368126819234017903137534693189589693477142667352574145821314170151699089012157069332394931738321443163366829815877968699865383832923625208772738540640546048026027994899903935530398624446250349086052201764392557586100647267371729103885553778266207397694865693392182100828913136127280794610436502033021752815370098800309515360712040440742919855366325974402833637213251627446004305667469133804104307622214232419843618612894225257778945923556937174476965087979144410776127005941016075373639408923247982372342104480568251102235235814451778019632615290131537200446788741551601319330483030900441843691382885363500917269752348583643519837311283508921900165673508065747624762856303319076449526723956756884337195514557476195932868750720051409368412263889364890332402119659779065043695039473974015385857223975904884477579395989846849378807911404501833751186653214249454050014488748848827236860080369355292630791081872453308203563590190549367970509948127523666837338220918049690176793232761366560045699181814125487463663639632491431530638415438534889004484767504672069642839364661443578284643383152954011895102165165524839488665549778021014257433378852984834492006453904762035664423741504892982606308497556694689993040675121249430951799570791959200186717271293153079329028190306922345980960537616985321295777523085841777227157135245729508997433737690161063087759163984349873807594499673641762298152824921393799764214129112392702955766602322064004452236719813240279051493815476002293890041410686890662479376806860863068237756160174993730028829124911960232401364001875403946286186373436626225681554790470820066170106569950095053245646271771822383606032629124929676011116063422160370484338814280372736592890037547355658890524207878550698173588022083809174048229772224887133241334597986236303852106624017985792683672830089739040066385163129150981909715811360145100883048088160565032731034510311969852857935014802749525817959312473606588494647769036144926383642532564258983339383783151540845667616589682021478272961954501499391150674704382885261545628886609793179505313149180867914987984707148242239851657064419038795428008764025524405011416586139960502332710436969823866267283291908787037746882862655460068532849656636664250379798171295571228571678299180495544421133767899507709688042218134001038100777271913873756525203267022420395612274508062035804251183177927005845784334006658007356)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1796756701430786462997815353213168618939430,1829384642090071182780701976968660061957751535705960785925745751087425951343212962684694799399,204715715824816203021845010916611597355,69453588600582905108025860392519475655215873691738465951675520024893490210685092646456853670276473900,343611360027686931152521571837562430510,8807603649199690506409906662756142640050746167083216882127963154188939228644116196521189414940338730083394617,29856964820279730287382827313308734,75759250501384472633430338871557758569282731788883012943002774192672701960900953094226964237289088668936152654915,159656180682182952011973923099169606856732590857782931361915112242287519639412324937344077,568963797815901824352603284642714040445943186675493679313778417127278961979744967105306591049347254821979,39748552508661528009665973062188697595047276479087219248355663587198654856460301417956498327368297991772203190530704259785825,87771913553183071965589244210400492239778605015134448238119619468284280213098972101080304086469944432,5890273409660319564012297622198528215996380568673027721075205012639920760446146578048406515058302917518927209,36997412994932236667391087615386986,217312732224360907754472210042349999231905851268648904786321560975060922287503599672093288105053797869238647876234771657916524031]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 29384989669469386869497981468615752998764679155075552331609230364914774025198424621896211295187423734107295008239125544105956004258802176695090702986624416214039983556363412305339493851157871740014226405332034551557704241184328081471125671047886478517721754415610024780648142265784365628044600775052248919653902972260575241093839394713444529912320722180699849476083996283788200944105552910916308327908436121544548240416696461370835311872920669873030385006978218331886815188629433325114566152256141034258164079654569585000405110920389226901644957305564082745846736819926165897522967578515240955312112983279744693142722930595139823638935899920692390893936777206226657523786363426344112265156680135753948398949942454439393490386442598440183375047165745633848373911177782625366980710876389532241555107208148152198466972258741583848354456860747643907329303823366959323840027512134317259718331073189230952876483391665196891781455534839349238980079115030412494554603087433206444706467670428944081039480190310387700643100954219048692246408120014009253786227551915760836195238583344184921985350759994896973439363745068879145792951670727931507849049622909042461989227340171475055780158844720215445788399692541031104573074865029670973839782799295665608548670026174576308503902400766997059921419499756649896361212529099612045195196463763299098167067995763969428349972976108149038101940260742341912997570187268097155294354170083022555938399600888754339549791858022169891718149670146877353424496962591568236079289729797866645580614096726741785302278006564548117082826665769750727640906964706644786879080801577112508160864874006902652356681695276636942647750753790703855937461888872028041705298979315443190098473452413693500231387455340953461549325863568616008295111322275775712726494837943417439736102998905688290606153661361581098145161866440934955464323852341111215926288966020648324460328519424545817447935208372779606283556373779278748845964862845273526260817499696371440528202670443885181156045403226342573780270988808014292158273402988635982424731909156028125177304170869768094630446735558879559149133665696565756802868200494041713581626101769337761453312938910850470364742211664717678142791594413888303394703190787630289708782363944821747695613166759589511874604862758390803946739001700973142521018001258227489062984832382620851227664186221511971814195143904961685749578574186871255908532349010249939872984167343943619356877734439528828630834507885514809433500951739198438455540052935906045457840052667657550835691904796028093421979456420867896308347109261664503383023879271618536004490458084267290030986139272700765381295824961479181903819212765238055555058723925736562395722932819814610838956595302883470258979668925635461912632388462146707570418864794969268306410280518735942447168697580372730150402451236750704560055688930998589957176983291101)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [131516928048843310453039279705391425821566999279055316117727068133945841665970457900504442520144553522,1307903432148442744695979880735859252728575626927481105762893796052704338603798765901745071670,38483182627598191473486351598047496049205739052245714526331636269993087845633633127859850082174092485580571125304,4697654129345482357603314404073353619991395954602740904060528267199075120293938807913167042880404491360904761,38483182627598191473486351598168942498650090605342894209542244809348135247047504098348174648840815866820918617658,573444107586118451855873340334652175448895158311772191710256743301071137328891273689490383325789912409659,38483182632078228504776863428508759631115679972858099932589634458809832399105748224824449170548545685382494266940,4697654129345482357603314404021476049362991208614107718638982286782943005473942029389687076279531510752716349,4660955911744899035613330712261774592828550616714580022346842752214820762026766489031959800453532792100333118,573444107586118451855873340339176187385241549614066040434124015847240286077043216020554565023526807512639,4697654129892361878024519461487884791427523948036050785076865412977639141197497662706822131919260008386242112,568963797815901824353210442801994611626110797467977224400343718524955244725142462289079509994104688846401,38483182627598191473486351597986787646323685018779481341743401304160512631913253767820730944369751726667908359746,4697654129345482357603314404028888552325573773250256083012560947169204944164001911173817881280048484646495811,1463414168377567930229329812425659422480668329562268603210925073361711319485183677580046811905041448295513932635563133813361511438492218538698308,568963797815901824352603284642714040445943186675493679313778417127280955821738644479115820637157607974638,1340496007769794522076275011750409303305399121226136085773072043242374439400012153200679430118,29858014593433043839522367312668647,4660951431707867745096526107793113419333166585245644220923498977546215723531744536674377735609859994456008681,69453588600573953168086866356258064448946353750039185537295538355920114424699180775638425763699599338,72151889094243864628509959857693300694822396575138756814655016302648184723466357925118059617767862252440668710891,114986984616903744181629627788702099439,4660951431707867745108462472684376845742803628819272750450273935837345329853734852404119337334509694942816249,183035715644241650676624392042665662494453612430401587528504912935426442447986871170279423]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 21759473019698183701360807061627283557441411555796137091592899208213429054032962813985948873142407958447493691316286291870733951592314613921554044384385237103129554879853323814825131793209405230123755774894868638935595169377969598245524293612073467729686328815994553620165967023954731872263620596549980293849324804162265385304632211481648671491103140727037871838784890393539933072609424192272940540858206096817264109419345542524893273777146672057249339297193056408174281215917442811619016889517269865333494032893935786136210357319885714494178022792023373694868262972417811404192074672090992033616102819783879124897577918743940976596828092927255422189517615083648177783658115076691054373449508113923211940345177608825545130341714311636844130927393549677244568568014150402760448326805557237483804681276183748784810952949601375258857337025727706655158299658240573491040138280834151532164697126781577927225908875043952646987979261677741895826817597425879489187574295961272319933803492660525254985840384713812403918104834570232871046753184579259852263540809301506537896745874660394473156817070891493825736352885961484251494824240008235735958077671940397481443078689331928753935822280169776133040829716224959580050886728318653911903206942844398946329557380347577677604212482344457597663750937291908187248804285150665369477666182457820933045993073108292581891412270335854214767268922189502826910922859950982537677204395598285010002599027329704739668349650616736640422568387854688120113588065145897139846811173292754435598096884727366588621329227858951150651355835141314948410927037824887350838729206619284964900057653604129780432031861541905758985365602919230495295369141870429443173959606645935026302058300251949755234190119195260548431465253288235626610595447284870595299180809454957801258039028629308406192323329220489812286083794254144468548350718780396440405149922322705228153248496895505069616163484755059409903313548676514466557323657657132206275254675144164037277842314343026466436232188089536028942387565972430551601729274656593930477491909065069051347735105656671038093553981178731910578794604358137543119420429243852748987424899712012599027304426350032494683196018385821251357850097727111806957892741322924650126779000782586427182448764937064305584690370318018001933428913451215025706302898098018039295768806959758447745736632401643700735420362602761726369909874626410207377336456235320277583790431630877990210173023964775808991456241430532286976450200405273478551650004319839523910009033176219844964009147033210679770574249371246600416191700322426134761913526598470063230916622651276169355555941887200528722451422470240521791176593760404530980143681529071173082538201069249332907887387446124672308477516216046939164284028605055685324152643164234891089305967642247675376849181083898943051614517487193018339929789525098048077163061495351298677423666231040109826780761270759026986916)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [60127351070441838501715812237602970931291678019112495856193952200543426219493374607500750800528942720871561275510,2562385147831052732756653634395612655788735375407855013642270304241865479434000220885361657391848982653231223959275546743,244588255926579839505246684027558602872,568963797815901824353210442801994280167038270058876256738817623435821221445768635110291551716219860134009,4660951431707867745096526107793113419333180071803004820710133923762705718756474094494625160523827232131623035,8578357880239132882154445476818606883749787013433638269914049638448353230331939175526915607996540,568963797815901824354910544896614522644591243817130899302643464360026848037890062403855283481142196545661,69453588600573953168324008554132448805211297757426972286086879869556215254258800104045979923673884798,625545331550389955686970664329497124266649021540976820451996572798086504697284127284635465887674651984414902321260671,69453588600573953168086866355374425236983824380129179450803382940960983379105990971997773834171295872,69453588600582905229457498399558285059089780914069354233522527267750474684923297525039885118051821697,69453588600581910461553046246989347889916240529948187321619605951489140484632745677037078974453360770,69453588600577931875661739005829795502882210070481131500436263852253450362676590536664976729166686339,69453588600578927007816637398745242798503713876758345579767430808287111207822979075108338327024150660,69453588600578926643566220106421042001104606347348550584316148486010950973108152249063784851047557253,75759250501384472633430338871557691873039331094754448966115409188437778477389785685262077509720700110973480052870,620620080775840645785035250080101234764580426007509266616163870403758396457911837850245299761444778993960841455446151,312791155741088584235669437440337388594604447279585035674306046693986176505296269876830161540098078637039940517603464,82372746414475587370289888029019426518416599355038279159631299220343212469987791879371260689141500123301827160202,9706655106667798538961346632203074647491508977346841209336787918844142097350931359497548025461943879029860491,9780047062379480827332892900852741429596999057000226205296390761704523629385762873355788619161467900999608460,9486479239532751673846707826254074301175038738386686221457979390262997501246436817922826244363371813120616589,9559871195244433962218254094903741083280528818040071217417582233123379033281268331781066838062895835090364558,591068576128544786375659087863699933594480461478551863453814701632097640331446736880442154859232790595496010942883983,4660951431707867745096526107793113419333180071803004820710133923762705716762632110723190107548328044544501904,689573290951031941168946830540012291720235870128256180590474640517164962482682104126902727660506819004236156960352401,38182514128550852567830741875041185131177300666332317457878932265016808800871080648532612188827891745893541587090,9321347339181466561678373492335276341471278978323364320105615251220858936127779339938877309713613482849577107,9247955383469784257010539413009712727586948892599963315899381835664466465958027428393427293546020255020722324,38483182627598191473486351597804655017935787668761482477637775749805500798667514043218398356563038758144760195221,257251089634792566357180708745938007127954140756770614970010192467498288182495420353600161668474490961624673954817164011332806806,1191613656427192413969727335655557218514480778452988275916319720232150104966316571327135005223721776556183,38182514128550852567830741875041185131177300666332317457878932265016808800871080648532612188827891745893541587096,76360514105272211387537064121382383568916516924174580440303697478797579246046017327341062714437490266761729255577,625545331550389955686970664329497124259238327829788583944888029757530478594674848266034469789149366607908462024304794,4660951431707867745101500008157164127917509592105071096603693992758317108473935901402597981200760186354116763,4660951431707867745096526107793113419333180071803004820710133923762705718756798613048283587160533997558278300,568963797815901824352603284642714040445944832983765236903092519990564662771880627283900059512930710956189,75759287204082110081238097808130862208453198528928603054305889793462702884328046955875571416424102590543579687070,69453588600573953168042393144862553765373924154723349525384589695129032783682098794342349928558340255,69453588600573953168042393144862553765373924154723349525384589695128708175994339096971017776160417952,9761699073451560255240006333690324734070626537087281936031810403360809369915393115406202159550635589362624673,69453588600573953168042393144862553765373924203793140213904149918932077793126312078604512316084037795,4697654129345482357603314404021468810590324158887459414055522216347920407234408941146851084490096289532455076,69453588600573953168042393144862553765373924154723349525384633259248421234680205959842363426667079846,568963797815901824352603284642714040445943187077473404632302796135891582011477306157786306155216755599527,75759287204082110081225875592272855292840434407847776860127427215668674411742380303866871487553550146143462205608,69453588600573953168042393144862553765373924154723349525384589695128464787079095276925930409144985769,9761699073451560255240006333690324734070626537087281936031810403360809369915393115406202159550635589362624682,2562385147830997682058604031511243887366999630304004871080683667485176635214295613800876002458113228683036842498986191019,76360514105272211387537064121382331694060538606519030680502413586614860981092887120368373037439854721679650564268,2562385147830997682058604031511243887366999630304004871085622993838224979531660432775406870944793306581892246747517921454,8807603649199690506409906662748731946339557930576108339087407128086329949625515200422664129563832289786439855,9780047062379480827332892900852741429596999057000226205296390761704523629385762873355789652323260014245554352,4660951431707867745096526107793113419333166585245644220938472793106734590752519590717701486172980717289580722,4660951431707867745096526107793113419333166585245644220938472793552825737914013969850418715607224482602789043,9780047062379480827332892900852741429597174303236384627976265365728813780585555909119754664094338717789038772,75759250501384473100697874334212965703324784388188662772003333031297709783990347922146212363791514650838986500277,8478221264718500142583299944441229707687246600918377627610423546768611424203991122660624831719606,620620080775840645784935125687792442230450857301785639111711888164957940070823231741286254313087590896363837138774199,5497680695676698866357616175842274641272061332898677283733189840753382447786285227507866010290450670961653026201356314808,656327848222824095232090592409892108625990584524356428380471567342041488874389656983622872580309038984044882157480121,1463414168286701995628830522603859432999830604134909837671785257689452507256227071955898538202878265830501354868832358028550374373580431123654842,9247955383469784305901889582725177198519599927274649671313176009145423771214370969591034809011135030151456955,591068576128544786375659087866684358732058805863256194284400738544234623101317727463853108955136940783320127563212988,72151889094243864628509956873268103852640443511127875828152527940858616459902293376624050643284647787679243675837,72151925796941502243122447249533220985846900330367173534597042557830078187125757616042766485532917420651077281982,568963797815901824353210442794755838959061070819672640940273283502357005192054219453087720558883468585151,13384328711061180567543245420114343981116979856051708662726748906245355965026363234225256782735714,898207642114713809533614417162513863919108952512220007671793127347772068843245764112634281789728697198975,13384328711061180567543248512096707343289556626822334962834151604342175497359539947036109044820451,4660951431707867745096526107793113419333166585245644220938472793106685590756459272373211499427383329557686756,898207642114713809533917974036306940198559357490060301810237528171756752070054974072808621096737626499564,2562385147830997682058604031511243887366999630304115366436912543356512500324267120019758622757946828198569126899170257395,7358117004203735527701856043305426454106665661365974170221487948531582305052728364160460005999892121899870718,38944762041267400859782180454279679]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 974267263359795332025382780649074959029316581471245686592548896559982046391073126737017092444960401350985069075576021965330543201258188580212546704692359122015918852978785630769368093108855533953860459153240518693527695532491408824968001150886795698702899063068059210272574306548886477812381773016482340637273836401875754697770524068247246719513485585824023558003010130534891557397903129868569926748476100571609451682862529940051198109353434618934917076416665447877253238004668578556403245719110310127191109739547085074146527563689173761387373745999461624300768016772956353097359780336561953872241866727900170241362158297667523091344216377453340898142963013288441198516660388206107543503105761467029306076650280864072266312153215738528401211349222077419566219618711580187275410311104203919887980011273002797147791061389974853292823343288516316868076186805786766429003088124184794105625372532681751162726908885616290467803838883410652306913948724538445909065709342733236120118734804330680835996785205647107978207615404998822489326224765920172919637447482500525043971573304765484570702017845059033892717295597054700581487450812027184753026248551517387690369795750714283208100040004420754022019335201548203702250695273330991430369226446459210815005923692905370008517143169942249014927802600835861123025307673236041950163157188784581517389989103757858261883442250258253463269401385525537017095777674097304682611597937786017939658873025652618784286317452477884291898028696125499694026325676915450266980868413734380510306246807893510709333317274132346894300364499088623152988362006221751749510086199458301459024314793761816716806408410971512924225700768338718682817734923007555387941428121814452348239484184180702634388394001815254898399259550288880861770907631058930585916020212547891883757733182869751328806247597267975122226455597304784703943613815465666646790443511780565227239218291106259923111757215681828698079462495425971442267028054261438753220055242808304809603472273210763204272169575175428373586597560273942995509737410867480952217620402532561305678278258908571987634371425929411879195790102036774843888352242066077688647661623124218848569062191462962961680007889568892613816681461395559270398008455044962068734891228449829245160847424593528725003499648029703410307633782725653547065460074348717738292718960267440806082994690296906857239001254699226738702369369335737826234503844151752460571208022368949321222623400229182155908905647698970537282473272335023101245552902832929509232865505420654917483716265276676618275349216843199806423389665107202447565007756638317289135409952168952904464532158888228348857319920724125301847272617034940709400409275050894120788832755020270421545687205144864471890662578361584187635254300745199387246213931384013932232852125319564127495085204373583407579809466919569411977162511615520281667286637188870981450775472591672219691192172924634831478977114884108995894385873197567501056886282752802046105424563488273467482950272414769171653701126295438932909326767354063377696128685925708426918481817667694949286242890732629395807592394387884487237304869830108528733916366514541245512691838722887001692122882052138367322484)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [69453588600573953168116509131102817394974788265492384513204322499147365729675775375451301035355777682,69453588600573953168116509130219151218127671658899264145242726272901863694130255048411018957972155225,568963797815901824352603284642714040445943187077473404632302796135891581281290748548666070700502942853978,101248867491562818833801255342198914291079821102107536299797365,38182514128550852567830741875041185142937876495199787536025642137787001556276196297972764031834123993754223356790,4660951431707867745108959795920786632384959020941451349586963404647222983394230014323457373716005903457692535,38182514128550852567932598648365305640161991847032244443304290513635459383696616800193092535885751247926661852024,38182514128550852567830741875041185142937876495199787536025642137787001556276196297972757985876788289707224181625,69453588600573953168042393144862553786766286967030805564764963740691558845120350162681236548543949690,38182514128550852567928533528655865701994960511061917403732509811377639774997244090167372569787416765131368016763,69453588600573953168042393144862553786766286967030805564764963740689449454709692728856938025796610941,38182514128550852567932598648183084092497584339992289456542363902870573310496309949698228671763775776669583911806,568963797815901824352603284642714040621189422833916359186554582963727969932981801625870342815478785878912,69453588600573953168042393144862553786766286967030805564764963742021111359458924462221750374250949505,568963797815942566069326274228279669074349096484151403091080374740553463908370813544010674792631692798850,69453588600573953168042393144862553786766286967030805564764963740690909808013033309137593845908876163,8478221264718500142592347305934964856311717877633177798269353348514126931002766959767270388247428,38182514128550852567830741875041185142937876495199787536025642137787001556276196297972757986909878019828117252997,4660951431707867745108959795943030474204767059507166087303329318875176559398454830056441878863923254025890694,8478221264718500142604107439998119908778963681488934081416741395961011493477197965804125699550167,38182514128550852567830741875041185131177411148210215491257432077279779625848589743653432333137117144975256169435,4660951431707867745096526107793113420768783751855442814456255143772827337747845321610628944624964151185353694,312791155741095304291583695604933185521085861255841676470003699248274594612814791188976153634379237352660637350734815,10128658852009971688946113116148471044787424393224185357856036038006337531151125335062448629466122670573726688,138078680223192346104428722439294638029499275618880138579416100953122497146952904081457391243972684771,69453588600573953168116509131102817394974787922201409275884524006725511590079011656909168746229246949,2108209230022469309117994523421103469913800515683563142965273376245268957513686418816445511970653504438111979256785260187095973455851933128899241110201294766431032844238179960988216319]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 100298447791527106550348230448782534048912822948993035004250726309946082140645498522388702037837368233790769017414747690795392441082181342497928539399743481589251820735195964648380991798948137781459701037867982779195110314245768676755626362402788460105836383430902455308938035843124527189126539461792818220334146966548387350672013414490274143896041410648985224835739052707393828564108785991611138362700058881329180215733989967740376611473402649321310652499450537035938125940221561387350582027883835507852749460689685467646146421701071902128029354845083936897492806951917838516461085011887273386746366460112902508647949547265754858687726060249622221595689275290798468212855528251101340700922593366595582823571861316719178550397857206657617278240809554714748814620241652382386222984342763710884079840173110866725426523473906178890839553203096015902384844146282052372766883995723203081267888264447840046575202353557825089412937060345976791595880186226748434622337274130328750689131323045332196031345946918929385790189817584728239785399437834910167166072638559648821589663107390054777604618673604101095913525962634606855094330108788561363266619733347536582190134700348646548656984583049319932738909521752116692335930477636913479984051733190674902818013938278163744885563094720919632954469831777182458960452881576260616338928892424842880019757146551302337378023079842649629772028184294058806621921026422967675618286303821607252675065477822046058436495167130187327109663223919000249863022411413623154703516031110788766513503205252137118523264013429672966131442651625312134008777861445790213975755242536273057459786365924413025332024725304472108325636102021400326784835417935218894502108733986109035803822731575021564618269658036079946379220558981143207263960585510506781737727968334626203688239387146914421945561967736832609209751359627250226870036959101210232773001682939910668003328250438949067612815665065609689330030231417072459583442119250437477862968836602093157812813277713524748350804777557698167203513375415050110654624249480267681817098340471911078937942911369093918784338389475005363821848110839387723969629771264011227749456069733493823602122171615455658283786667782687579223415170312825932970989796406066497682414835807199022156164609383798763194655019818731481601112820305827839977614676331377641989161644221014649368364606615635171330227530517133461648739478844711509903133352979822399742493850564691077411242282885530794456736443204408655229201152883288456418339310769057307210891557877176240591997984011008643614876810129187077446963771165851821911775996964518920379918131373768700573886564112682289867585550856115074175462269833289526650992560405165049206277664955555717479510229688713409599740962220644127804776570297235153392746992153409472883934953785542392472791930578971641368065672012209404947657278693743319801635922925404424071609127928301993304537725128894664270448185160796967679125455331456015175514414461964777362610332336027151238948)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [72151925796941502243122447249411826389547178944325769245698338058094494743765000337475647285678383854525905742910,4660951431707867745096526168634911504384720507204103582157841165413782640533214541164810702305331856705432677,69453588600573953168116509130219151218124859419230119655632024887805773658237467641130114514950401234,38182514128550852567830741875041185142937876495199787536025642137787001556276196297972760405056791263850405145813,69453588600573953168116509130440249745682893798607673078927381028559211947764924807848849199402691800,27098418441924832443454392860355809,38182514128550852567830742870780468509891024691185847045391452795834361612460486309791881405985108199939592269027,8478221264718500142583300717679465008966728973251904083677135227856796314025339525625772236713370,1547507725215742118025555009304405632958984061685411228,15577732467927930598208705726164385,2618983257210600551123058102523333690699175,16855307644432659436575771782046093990371001947986215536956200786445421827841901528127830659018152,3228667318805070720771186339241,568963797815901824352603284642714040445943186675493679313778417127280955821738644479115820656948280405418,46299132343069508455902538050444296812426163325385404502567262020203599938995969552993273354932914405036773191083,1225155440819264731777177854727458594925996,379282492154425413270753591709239679487395129961557233685031010469507890700276764637287822740021037784036558619389357,536890516940003334767844462988064420396135180032685591581794080842389056493409715634262377017632162051692064910978478,379282492154425413270753591709239679487395129961557233685031010469507891057181244617580288266654568075675973850344879,8807603649199690506409907209168844663839872364176666242801671560798301398936797613994728399996208740340706737,3307912407461527382483278540210,4660951431707867745096526107793113419333180071803004820710133923762705714768059920582268274002998747801431476,568963797815901824352603284642714040634679270400235340853270762033994099102072109916709935606672008523189,69453588600573953168235080229598163002241408347548160197063023271930473060282815653463155191824100790,561516770812749880994642775885586648214328588216174873183894096794718730916003160877876479800253003051932643997363640,69453588600573953168338829941554852238172181994147878639485733981955165491332445432496413881948810681,69453588600573953168235080229598163002238596107879016073273773352768409390451207891260233022762495419,69453588600573953168338858890681629702334198147362254418532630509258224797031674929725787461310852542,568963797815901824352603284642714040634689143829313779154271260734579966371571812978632582438335279115711,568963797815901824354181777240868151314361618388416153219473800351612170052237729875998500169245578603968,561516770812749880994642775885586041130299767675840210852048214445060405163865957084276088608874959644343517369707969,561516770812749880994642775885586648229161736877136571070430999103844776102961787572870086117405548082460312285064642,561516770812749879627544286630704900045383185329743609648754519973244251805467189837759219548825690896298585859665347,8478221264718500142614058322666951769323176813013118198497881785187035823433160755023020764016068,69453588600573953168294392919163105950225993395822277501168414627803027240650693922845091910916353477,69453588600573953168294394728414500283291546889118918261916974835146537641284507039369842034559004102,69453588600576937472037386723960487404578388240458080059041935070630902624015011258785285731971608008,69453588600576937350620580959852420472112019063988148393891507629872182545776735650103767906646076873,568963797815901824355031813461364531509737639897008097379577887747807718981151832039436441479240728292810,568963797815901824354424714611156568798602291825367111285462085964593272671136034441890441741957492485579,676028851321021334838230157279729720076702746349160012530287443987787782098209377607104880830940928405662029312011724,690804603644669264542834797317283575253607648575584555030768054014379927762520831586385230676522771770964514808376781,75759287204082110081238097808130728814156262080161559618534894851055363809997881716046990866891384135360020852176,68544527687103256857229462169246241060676614578910957078500503348325126057133725978969737025843105345742412295633,4660951431708034627252741521014585514112536725344440614982711707569560582692648122855711778578715248630541778,620620080775840645784935125687792442104468158481366392010863365660979751615773469787967135038517532051589380536643027,591068576128544786375659087866684358769113179044894543352720200395334768167192760959687897496842143053167364940082644,9247955383469784305901889582725160914152528869737441687477203798071969990157430378603983111106594007635045845,561516770812749880994642775885585130333785249669366514543486900227906884531546865696827735700700114524022108305075671,69453588600573953168235080229598163002238596107879016073273773352103389496776250622136534579837775320,8807603649199690506409906662570866249578437944137898712826450387753262707377998895536842185892369990408056281,178648601638846088646888217428755915946631348977627871574251824801770723544403466544954373968074760531183571300679702009482700827470501883355,2528899519904839966203486802522566282777666228873578544167951920673746334188517495960101350671152035375325482600677349636899105517023,353583409909824626452426484877882600928,4660951431707867745108959795920782108925094993944253749012622874174640366791112253412308008777309028700237283,131516928048843310453039279705391425821566999279055316117727068133945841665970457900504457915991698920,140908472136508109476480348811873791465,15578148459308954308956952320290282,1137859782614925112916348943251774136201744181634252651984366620430478498272556559753140210838343908437487,43962784309699362846336906489383003035218456926232452893745627886133846114289401033271047791322492976711387168408758265163250,578755148523672464282916391122429798957292594970601876190832342801657159047109724916145010498941063386301990541831669,591068275460045739036753566709294480041742250880033052664969140093572749112604048771522714905728048275163706638314998,111816071226346884969675814059581362318398617398775,312791155741088584235669437440337388594604447058594344614341268003559043261217477445717423801289501393388879374036472,12687566640157097507029825248008014470865920185512582736566484644368239042420092340506045764999507620485452669845323916994175637580909993851028090361,8478221264718500142583299944441229707687246600918377627610423547417767373764615972733327188798974,80118145535012706937511063617625298614981859305686707286522813293907986353061126583281950571681869887828062744063]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 196691248229598966207898434809437249718564483204596526924768820422210154340497971098296020813354543688243012001757625883536147971747879749203843925711585794708147713877757283313397772016206815721013033033564817796339457169825196597566452023771066706599260115187236574563327477753125139691828341897750913950414806112820730085811962035883324553630068246322312795775787108825082190887086325365686120918503799125211984498403989464156202153271238625954513079680943033931759034919052879839251887419268207883553719833842060201400387578881789686408687396976480039692384707108177922449210947607122962153585912471596359017140260672394685390364384698870330155439833339416624553870931223180703801454491373506587070376850238197642544868360546930550923992698430837129736125022167071300527236591659024844674578989674829040190100586158650748919066826608185226665627424624911789553334700013331582120566931688076028187597795963470682384894145203799290692252517616858717171238343171136222284477713412310690895696367897318453556522745807912748107370351558682232358958940688715785571607149558222791688735439468340474893385826999845744018863730127056878330194852528858784683267883578333196108031085915678171499973182339385943067364367747062114269644523196159640837443631552267637869925672671542575038407953737901127555286320489504484507882971212223197060181674093241954130626053978549653780258803130358172187231488301969809181000210868186376045386013172526102713663099765341679725766737461544648948292167883282732196109332508844349719762329336733359314354361229701399853473479936923500931908129566300524496543070646945461460718548002638357905508827126129399855546640268215626514009484125538191088186629689894779084490334559134237791633057256269590675582733399408829030407858908197594662301308449242437462679101540779158604894767532362021744630202548745604154368388568047898845000149416952111944323988914088440133815670062107742237434446297029078729937235117962172983171624644233990880443132416877543119841586024447524166254100720290532917960980806096713753649338796283829880988013320070367793844077962511942099174588586113693220912414204797979436981632174207020136843634814713215492966539126773787349518641409873069570101454176075769577448187471180386029024782245978964659868046758563815112815047876376324898457438849903859070728258318174619373475117823696766938470833048253938642629010640985756785984419618473224540384791696765056350462887827222866894958050968030676875165389168799094414078326497100273012326110845971732666212058531801014890389230427179580314736585715905757039499741828934565757214533667219559853164223794650936900752264357300263167216252083240565823109482559984396188087092232828180716309944744720175108854226231147482070952421717318567239864830036601898927296143704845252065834373660787907637736811977085575224717083434584262767978632990187501893061466216046331761743608852292591694516267738210965635814331413727358912966395635146211581504530046398324081503950396267519086286075876502812638319772522984319614003154316093086697325189286901566130718779468004198654609744401689142458763292212624)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8478221264718500142606821317089619507109546917425312524055544832999325294518113934838847561117218,1034939119228332536940192666341180635903708107057265405090073460105809110474470396936895704616,8478221264718864437504563809077207935129197783259042975957267464676623825247141718691646699318827,8478221264718864422683176386700734920912111702146990770738709427474631628196570965678766105407020,1128900803646213904529039255703754994403384871794121299740869604256832274189139420289740821758212650937909,8478221264718500142606821317089619507109203626450075204257052411145185697754395392706558434586166,8478221264718500142592347305934954982681257253323989215775393663062079664871048212388549157301817,68544527687103256957353854478220952286413545858867213238996096160260225735333333061298785271763444671512840351296,1034939119228332536936437981509047178762290154027251637955098482579433477097996619880914333447,2582562669242649689439426766927372794562413783331665447107127743709600910748582413701150834523831670126662286001431490428,1075146929833946595020740574217245118790811119919997902101033988295130015076481497355915304681233235160975,1034939119228332536936437981499173548301665844838669143995413030611395507893513578753227337617,8478221264718500142583299944441229707687246600918377627610424876970103446554816321302970081849293,6590631502984695380435476234092510219187276870437573065873127892419818459104027771069583806860629787976990840402188160599411458170634518178654638293064251191295]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 404832201066116796018039557345093601400631489742213804236942586474107347623388660225965331096227843915812481785895541389591661698055898853688728634722738263845189938446516384533819128360571814866450917554200108616726176930633117957754579744343615947228260850342078553410501009344294361002164747198668764782224369753347567264838318948854430018134442422614110249968679722974022089863785818461306730995120766059722283438290141901251938845971054634899893421120034109881415792864310637671695839259229387217512732103853931509043837446737115496213789028111271777645385206268026178813536584843769219537449546227114589270646284534906929312898625491229185856843018295261329212454212473575573184989961656753795469295225825374674109220900524493467793521101075208383507792633274354909034865241506057392127858926697498649898145369246795274940306635602911031978117734048149363454630098977618912682428265390727566242130444902147222181572591412914282388520420868280876146616608820782294519401163801356164491252409430660334095144706117714589098042731239757238613440814925904667910790921558404553351503327411432488471175013166290846759030183693016643454621347075033204863561777333951204703190584520547240767042732139713124970642092115074702208136285354742749933264740281535531313452255666100524254465380794026513448519280289915737094371924952407089778338266380498607506537472580969440196202772810844119791556699563705568515777115684077572365787372968255487830077227752048056793027644263748044468967690086515452343594588214263182787727134124294098013150386906703907207276307610451622933410465647217209700150100735176148400479777040771200725849872161965324585293791919159290135917638297829315816227723368300830202220482407692437974883083279421637879522326797234384924584623287752249021753789848001667912241212908543709014864853983722773089490295883901814979519936366391666903756250309720192132750687055210010813135274509697369539757107932958843930494671211618521845659153907534573011952220378439659377799409555775642368767421491726123291625862252478250422836629625800529461681070289345879433695612891429541760397460555569274513247261086359022056733944885637178689349019620772753014309970348690845682840743036021104604845653854519597787116526343731537655580915306624709014213238167868079036647492025900528981925214670823647549158621628294726899715251252785763447526344948005277325046786990770736524212877678294119003142127891980500550159950676544559103663062327088745754579686223313206887229162943431493494533494761236990601411820518460737774143975522204981781072582840538390807800323874701482325202491376030934302290882639754295185860819032922663267517775957723483551918201719791143467926008984429590899130775563627512089659222777217759329445117811441794496071770528372048961430980936699096839607884271081627598901235737287577466121721625118330227039853799585630487706197216454401421023888531830838717972061813549757827524987052)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [126335341702677311637748777038473333532918193950032854491627567191544155736600532003958925]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 142 s16 12288 (Replay.Compact.unpack 142 12288 1725411083849255701017255844428580095726510411379564355927399982062047256430955606541994706053121428302959630875152468518058798365708014227656870512810860241794826912587740040619512240396242503073645287615939579973106641809458472777350373571811549757380313479376631761496493749421320016476855420907701174092021539030805450667931458737758066117892003542129028080479664744355456234619209304503629767570453098542466493517729577525423793800403810009141141198213383123800033267010784903070704159861821359172557902312964244077556605531857813346108924220832994425236324047668779469804185838476907887804549463072503865357358911325700061363951701267971693094367447073821837187119982000489858241781348678553798933191348932892820953769385597939934002579263989)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151064761179411144657737743720279496193587844972593954802242109099474952 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12429
  rw [show get s17 12429 = 33471151064761179411144657737743720279496193587844972593954802242109099474952 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151064761179411144657737743720279496193587844972593954802242109099474952)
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
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151064761179411144657737743720279496193587844972593954802242109099474952 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151064761179411144657737743720279496193587844972593954802242109099474952 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=47 ∨ z.val=77 ∨ z.val=99 ∨ z.val=108 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b23,b38,b49,b54,b56,b61,b63,b65,b76,b77,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H4 := by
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
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
