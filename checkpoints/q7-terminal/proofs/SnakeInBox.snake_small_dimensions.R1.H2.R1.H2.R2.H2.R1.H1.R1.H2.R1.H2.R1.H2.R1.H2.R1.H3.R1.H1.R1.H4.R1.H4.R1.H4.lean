import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018749874179) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 8246941245443) (leaf 12644987756547)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 39035280089091) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 653673445696395303623195672580) (.fork (leaf 44535120011273) (leaf 4227337)))) (.fork (.fork (leaf 4374793) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4309263) (leaf 4342031)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143082831881) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 4342037)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 688339998553290462583100424198) (leaf 4276503)) (.fork (leaf 84116465000473) (leaf 84118612484121))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 51129505521691)))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4374813)) (.fork (leaf 52229017165851) (.fork (leaf 34636696870935) (leaf 52228882915343)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 53328528777241)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 713101823203087120943374598160) (.fork (leaf 70925010083873) (leaf 4227361)))) (.fork (.fork (leaf 4325665) (leaf 4342049)) (.fork (leaf 54428443107331) (.fork (leaf 29140078338053) (leaf 55528894341157)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 727958917284696616160911966214) (leaf 4210983)) (.fork (leaf 4309287) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 61027123585039)) (.fork (leaf 96214717030447) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 99513654517813) (leaf 762625470141591779518863261732)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)) (.fork (leaf 4243765) (leaf 4374837))) (.fork (.fork (leaf 35738356228151) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 772530199529254877038446444568) (leaf 70926620696633)))) (.fork (.fork (leaf 4374841) (leaf 34638576115739)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 35738222026797)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 35738356244527)) (.fork (leaf 69823350956091) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705583) (.fork (leaf 69823216672815) (leaf 69823216607263)))) (.fork (.fork (leaf 70927023349823) (leaf 35738356260897)) (.fork (leaf 35738356228129) (.fork (leaf 35738222010401) (leaf 35737953509409)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 46734412128261)) (.fork (leaf 48933972287557) (leaf 51132995575877))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 4211015) (.fork (leaf 4276551) (leaf 40136939708425)))) (.fork (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (leaf 66527500640329))) (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241))))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 51132458688581)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 52232104534087) (leaf 61029271330831)))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 62129856716879) (leaf 69826438225999))) (.fork (.fork (leaf 4211023) (leaf 4342095)) (.fork (leaf 4391247) (.fork (leaf 44535523156041) (leaf 53331750412365))))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217)))) (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 44535388905489)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 53331750363153)))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 63227757764691) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4342099) (.fork (leaf 64327672045637) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (.fork (leaf 66528305946709) (leaf 4243797)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 4342101)) (.fork (leaf 52232641470535) (leaf 65427317907527))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4342103) (leaf 53332287348821)) (.fork (leaf 48934106603593) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (leaf 66526426882121) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909905947))))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 50033349713947) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 51133398294605) (.fork (leaf 53332555767885) (leaf 68725987057749)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725718556749))) (.fork (.fork (leaf 51132995575837) (leaf 861672762837928402911926845468)) (.fork (leaf 4391261) (.fork (leaf 53332690034775) (leaf 53332690034767))))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451407)) (.fork (leaf 69825364418639) (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801482793059) (leaf 124802288115811)))) (.fork (.fork (leaf 124801482776611) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328745918563) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4358501) (leaf 4391269)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 62129454243913) (.fork (leaf 66527500755017) (leaf 62129454227529)))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 59930565173323) (.fork (leaf 67627415068771) (leaf 61030076801099)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 58830516477995)) (.fork (leaf 62129722712109) (leaf 59930564993069))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 69826438324303) (leaf 69826438324271)) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 69826438094895)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281)))) (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555347) (.fork (leaf 65428660183123) (leaf 67627683438675)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 921101138278638931019851006004) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 69827109511283) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440148023) (leaf 70927023808631)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440393785) (leaf 66528306077785)) (.fork (leaf 66528306077753) (leaf 66527500640313))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 68727732002907)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630651)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 69827243729007)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (leaf 69827243532351))) (.fork (.fork (leaf 69826975227999) (leaf 69826975227967)) (.fork (leaf 69826975096895) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4260223)) (.fork (leaf 4292991) (.fork (leaf 4358527) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4473221))) (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 83022322917507) (.fork (leaf 91818818592899) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 4538759) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 92919001325703) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520954880137) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 131405532487823)))) (.fork (.fork (leaf 4407695) (leaf 4489615)) (.fork (leaf 114908697059465) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 119311307055253)))) (.fork (.fork (leaf 134704470073493) (leaf 4522389)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 118209782145159)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 84122774183961)))) (.fork (.fork (leaf 88520954929177) (leaf 84122774085657)) (.fork (leaf 88520954912793) (.fork (leaf 119307280490521) (leaf 1010224360840251973481186525208)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4489627) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (.fork (leaf 87421577519247) (leaf 105014032031887)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 88521223381137)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 100617059360903) (leaf 101717107876007)) (.fork (leaf 105015642808487) (.fork (leaf 92919941079177) (leaf 128104447402121)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101716168319113) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 97318390046765) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 103915459813421) (leaf 130303738880045)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4506029) (leaf 96218744414351))) (.fork (.fork (leaf 105015105872015) (leaf 131404458745903)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)))) (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 1074605100974796305447552958514)) (.fork (leaf 101717107974323) (.fork (leaf 4522419) (leaf 4555187))))) (.fork (.fork (.fork (leaf 99517816021045) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555189) (leaf 4571573)) (.fork (leaf 105015642841239) (leaf 100617327796375))) (.fork (.fork (leaf 135801968418967) (leaf 100617327665207)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 4407735) (leaf 4473271)))) (.fork (.fork (leaf 4522423) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 101717107875993)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 136901614182553) (.fork (leaf 105015911276699) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 105015911309487) (.fork (leaf 105015642808479) (leaf 1104319288916514748262167855166)))) (.fork (.fork (leaf 4407743) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124808731320451) (leaf 1119166711812874212685653246020)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1119166712108040133912984830020) (leaf 4473285)) (.fork (leaf 4506053) (.fork (leaf 118211393151111) (leaf 131405666967751)))) (.fork (.fork (leaf 131406606508239) (leaf 1143928535577249675705230868558)) (.fork (leaf 132505178595473) (.fork (leaf 1148880900271092483464258715728) (leaf 4506065))))) (.fork (.fork (.fork (leaf 4538833) (leaf 120410953392339)) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669796396540917596242) (leaf 4473299)))) (.fork (.fork (leaf 121510599237829) (leaf 134704738771141)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158785629363652716749034913876) (leaf 1163737994057491022556762914902)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 111, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163737994057491022557568614486) (leaf 4407767))) (.fork (.fork (leaf 4473303) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043033) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 122610245066907) (leaf 122610245099727)) (.fork (leaf 4563499) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 128108474425541)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4555241) (.fork (leaf 138004481728683) (leaf 139104396091565)))) (.fork (.fork (leaf 132507192090799) (leaf 132507191861423)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 141303419363561)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192074449) (leaf 141303419363537)) (.fork (leaf 141303419314385) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4530727) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4588017) (leaf 134706483716275)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344051) (leaf 138005018599603)))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028053) (leaf 139104933028021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 139104664330421) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 4473333) (leaf 136905775538359)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 135805995245751))))) (.fork (.fork (.fork (leaf 135805189939383) (leaf 136905775554793)) (.fork (leaf 4497955) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4588029))) (.fork (.fork (leaf 4432411) (leaf 1267728283084220674326203465856)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 4588033))))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665))))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473))))) (.fork (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 137998441078801) (.fork (leaf 96217535471641) (leaf 99516070404121)))) (.fork (.fork (leaf 138000722780211) (leaf 138000991215671)) (.fork (leaf 138003004481621) (.fork (leaf 9663807499) (leaf 9664815120)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 22 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 9866182672)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 9664225296)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 0 47 0 (by decide)),⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (.fork (leaf 123154966773776) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 15033589856) (leaf 16107331696)))) (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12080930868)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 47 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 47 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 98967723868206) (.fork (leaf 13087653934) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 123156980039726) (.fork (leaf 131953073193006) (leaf 136351119769646)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 47 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 47 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 13087703092)) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (.fork (leaf 117659824472116) (leaf 123157382692916)) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 47 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 1 41 0 (by decide)),⟨(jointC h 32 0 47 0 (by decide)),(jointC h 32 1 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 0 59 0 (by decide)),⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 123159127523406) (leaf 131955220676686))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 117661971955796) (.fork (leaf 123159530176596) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 123159664394326) (.fork (leaf 131955757547606) (leaf 136353804124246)))) (.fork (.fork (leaf 138552827412566) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 136355548954736)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩,⟨(jointC h 38 0 47 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 47 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 47 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 47 0 55 0 (by decide))⟩,⟨(jointC h 47 0 59 0 (by decide)),⟨(jointC h 47 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236427) (leaf 2482187))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947))))) (.fork (.fork (.fork (leaf 2891787) (leaf 2891915)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3088395)))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350539) (.fork (leaf 3350667) (leaf 3481611)))))) :=
  ⟨⟨⟨⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 0 11 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3514507)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3596427) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4169867) (leaf 21543125008))))) (.fork (.fork (.fork (leaf 22079995920) (leaf 22348431376)) (.fork (leaf 23690608656) (.fork (leaf 24764350480) (leaf 25301221392)))) (.fork (.fork (leaf 25569656848) (leaf 27448705040)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 29327753232)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 37 0 (by decide))⟩,⟨(endpointC h 7 0 47 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29461970960) (leaf 31072583696)) (.fork (leaf 33354285072) (leaf 34159591440))) (.fork (.fork (leaf 2236563) (leaf 2629779)) (.fork (leaf 2891923) (.fork (leaf 3088531) (leaf 3350675))))) (.fork (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 2236451) (leaf 2482211)))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2727971)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 38 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3121187)))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350563) (.fork (leaf 3350691) (leaf 3481635))))) (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3579939) (.fork (leaf 3580067) (leaf 3596451)))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4169891) (.fork (leaf 18322145326) (leaf 21543370798)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 0 11 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 0 25 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 61 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 24764596270) (leaf 25301467182))) (.fork (.fork (leaf 26912079918) (leaf 27448950830)) (.fork (leaf 28522692654) (.fork (leaf 29327999022) (leaf 33354530862))))) (.fork (.fork (.fork (leaf 18322194484) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22348726324)))) (.fork (.fork (leaf 22482944052) (leaf 22885597236)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25301516340)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 41 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 27448999988) (leaf 28522741812))) (.fork (.fork (leaf 28925394996) (leaf 33354580020)) (.fork (leaf 2236483) (.fork (leaf 2482243) (leaf 2629699))))) (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2891843)))) (.fork (.fork (leaf 2891971) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3088451) (leaf 3285187)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 1 55 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3350723) (leaf 3481795)) (.fork (leaf 3530947) (leaf 3580099))) (.fork (.fork (leaf 3596483) (leaf 4071619)) (.fork (leaf 4169923) (.fork (leaf 18322407502) (leaf 22080503886))))) (.fork (.fork (.fork (leaf 22348939342) (leaf 23691116622)) (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 25570164814)))) (.fork (.fork (leaf 27449213006) (leaf 28522954830)) (.fork (leaf 28925608014) (.fork (leaf 29328261198) (leaf 29462478926)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 26 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 1 61 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 22 1 (by decide)),⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 20335722580)) (.fork (leaf 21543682132) (leaf 22080553044))) (.fork (.fork (leaf 22348988500) (leaf 22483206228)) (.fork (leaf 23691165780) (.fork (leaf 24764907604) (leaf 25301778516))))) (.fork (.fork (.fork (leaf 26912391252) (leaf 27449262164)) (.fork (leaf 28523003988) (.fork (leaf 29328310356) (leaf 33354842196)))) (.fork (.fork (leaf 18322473046) (leaf 23691182166)) (.fork (leaf 24764923990) (.fork (leaf 25301794902) (leaf 25570230358)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 22 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 37 0 (by decide)),(endpointC h 41 0 38 0 (by decide))⟩,⟨(endpointC h 41 0 47 0 (by decide)),⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 11 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),⟨(endpointC h 41 0 25 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 47 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),⟨(endpointC h 42 0 59 0 (by decide)),(endpointC h 42 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 28925673558) (leaf 29328326742))) (.fork (.fork (leaf 33354858582) (leaf 17517248608)) (.fork (leaf 18322554976) (.fork (leaf 20335820896) (leaf 21543780448))))) (.fork (.fork (.fork (leaf 22080651360) (leaf 22349086816)) (.fork (leaf 22483304544) (.fork (leaf 22885957728) (leaf 24765005920)))) (.fork (.fork (leaf 25301876832) (leaf 25570312288)) (.fork (leaf 26912489568) (.fork (leaf 27449360480) (leaf 28523102304)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 22 1 (by decide)),(endpointC h 42 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 47 0 1 0 (by decide))⟩,⟨(endpointC h 47 0 7 0 (by decide)),⟨(endpointC h 47 0 22 0 (by decide)),(endpointC h 47 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 35 0 (by decide)),(endpointC h 47 0 37 0 (by decide))⟩,⟨(endpointC h 47 0 38 0 (by decide)),⟨(endpointC h 47 0 41 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 59 0 (by decide)),(endpointC h 47 0 61 0 (by decide))⟩,⟨(endpointC h 47 0 7 1 (by decide)),⟨(endpointC h 47 0 11 1 (by decide)),(endpointC h 47 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28791537760) (leaf 28925755488)) (.fork (leaf 29328408672) (leaf 29462626400))) (.fork (.fork (leaf 33354940512) (leaf 34160246880)) (.fork (leaf 18322686064) (.fork (leaf 20335951984) (leaf 21543911536))))) (.fork (.fork (.fork (leaf 22080782448) (leaf 22349217904)) (.fork (leaf 22483435632) (.fork (leaf 23691395184) (leaf 25302007920)))) (.fork (.fork (leaf 25570443376) (leaf 26241532016)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 28523233392)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 21 1 (by decide)),(endpointC h 47 0 22 1 (by decide))⟩,⟨(endpointC h 47 0 25 1 (by decide)),(endpointC h 47 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 55 1 (by decide)),(endpointC h 47 0 61 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩,⟨(endpointC h 55 0 38 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 2 1 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 29462757488) (leaf 31476023408))) (.fork (.fork (leaf 31610241136) (leaf 33355071600)) (.fork (leaf 18322751608) (.fork (leaf 20336017528) (leaf 21543977080))))) (.fork (.fork (.fork (leaf 22080847992) (leaf 22349283448)) (.fork (leaf 22483501176) (.fork (leaf 22886154360) (leaf 23691460728)))) (.fork (.fork (leaf 24765202552) (leaf 26912686200)) (.fork (leaf 27449557112) (.fork (leaf 28523298936) (leaf 28925952120)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩,⟨(endpointC h 59 0 38 0 (by decide)),⟨(endpointC h 59 0 41 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 11 1 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328605304) (leaf 33355137144)) (.fork (leaf 34160443512) (.fork (leaf 18322784380) (leaf 20336050300)))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22349316220) (.fork (leaf 22483533948) (leaf 23020404860))))) (.fork (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 26912718972)))) (.fork (.fork (leaf 27449589884) (leaf 28523331708)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 29462855804)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩,⟨(endpointC h 59 0 61 1 (by decide)),⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 37 0 (by decide)),⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018749874179) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 8246941245443) (leaf 12644987756547)))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 39035280089091) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 653673445696395303623195672580) (.fork (leaf 44535120011273) (leaf 4227337)))) (.fork (.fork (leaf 4374793) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4309263) (leaf 4342031)))))) (.fork (.fork (.fork (.fork (leaf 18143082831881) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 4342037)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 688339998553290462583100424198) (leaf 4276503)) (.fork (leaf 84116465000473) (leaf 84118612484121))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 51129505521691)))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4374813)) (.fork (leaf 52229017165851) (.fork (leaf 34636696870935) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 53328528777241)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 713101823203087120943374598160) (.fork (leaf 70925010083873) (leaf 4227361)))) (.fork (.fork (leaf 4325665) (leaf 4342049)) (.fork (leaf 54428443107331) (.fork (leaf 29140078338053) (leaf 55528894341157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 727958917284696616160911966214) (leaf 4210983)) (.fork (leaf 4309287) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 61027123585039)) (.fork (leaf 96214717030447) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 99513654517813) (leaf 762625470141591779518863261732))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)) (.fork (leaf 4243765) (leaf 4374837))) (.fork (.fork (leaf 35738356228151) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 772530199529254877038446444568) (leaf 70926620696633)))) (.fork (.fork (leaf 4374841) (leaf 34638576115739)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 35738222026797)))))) (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 35738356244527)) (.fork (leaf 69823350956091) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705583) (.fork (leaf 69823216672815) (leaf 69823216607263)))) (.fork (.fork (leaf 70927023349823) (leaf 35738356260897)) (.fork (leaf 35738356228129) (.fork (leaf 35738222010401) (leaf 35737953509409))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 46734412128261)) (.fork (leaf 48933972287557) (leaf 51132995575877))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 4211015) (.fork (leaf 4276551) (leaf 40136939708425)))) (.fork (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (leaf 66527500640329))) (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241))))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 51132458688581)))))) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 52232104534087) (leaf 61029271330831)))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 62129856716879) (leaf 69826438225999))) (.fork (.fork (leaf 4211023) (leaf 4342095)) (.fork (leaf 4391247) (.fork (leaf 44535523156041) (leaf 53331750412365))))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217)))) (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 44535388905489)))))) (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 53331750363153)))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 63227757764691) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4342099) (.fork (leaf 64327672045637) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (.fork (leaf 66528305946709) (leaf 4243797)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 4342101)) (.fork (leaf 52232641470535) (leaf 65427317907527))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4342103) (leaf 53332287348821)) (.fork (leaf 48934106603593) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (leaf 66526426882121) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737)))))) (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909905947))))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 50033349713947) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 51133398294605) (.fork (leaf 53332555767885) (leaf 68725987057749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725718556749))) (.fork (.fork (leaf 51132995575837) (leaf 861672762837928402911926845468)) (.fork (leaf 4391261) (.fork (leaf 53332690034775) (leaf 53332690034767))))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451407)) (.fork (leaf 69825364418639) (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801482793059) (leaf 124802288115811)))) (.fork (.fork (leaf 124801482776611) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328745918563) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4358501) (leaf 4391269)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 62129454243913) (.fork (leaf 66527500755017) (leaf 62129454227529)))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 59930565173323) (.fork (leaf 67627415068771) (leaf 61030076801099)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 58830516477995)) (.fork (leaf 62129722712109) (leaf 59930564993069))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 69826438324303) (leaf 69826438324271)) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 69826438094895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281)))) (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555347) (.fork (leaf 65428660183123) (leaf 67627683438675)))))) (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 921101138278638931019851006004) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 69827109511283) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440148023) (leaf 70927023808631))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440393785) (leaf 66528306077785)) (.fork (leaf 66528306077753) (leaf 66527500640313))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 68727732002907)))))) (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630651)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 69827243729007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (leaf 69827243532351))) (.fork (.fork (leaf 69826975227999) (leaf 69826975227967)) (.fork (leaf 69826975096895) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4260223)) (.fork (leaf 4292991) (.fork (leaf 4358527) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073)))))) (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4473221))) (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 83022322917507) (.fork (leaf 91818818592899) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 4538759) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 92919001325703) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241)))))) (.fork (.fork (.fork (.fork (leaf 88520954880137) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 131405532487823)))) (.fork (.fork (leaf 4407695) (leaf 4489615)) (.fork (leaf 114908697059465) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 119311307055253)))) (.fork (.fork (leaf 134704470073493) (leaf 4522389)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 118209782145159)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 84122774183961)))) (.fork (.fork (leaf 88520954929177) (leaf 84122774085657)) (.fork (leaf 88520954912793) (.fork (leaf 119307280490521) (leaf 1010224360840251973481186525208))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4489627) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (.fork (leaf 87421577519247) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 88521223381137)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 100617059360903) (leaf 101717107876007)) (.fork (leaf 105015642808487) (.fork (leaf 92919941079177) (leaf 128104447402121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101716168319113) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 97318390046765) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 103915459813421) (leaf 130303738880045)))))) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4506029) (leaf 96218744414351))) (.fork (.fork (leaf 105015105872015) (leaf 131404458745903)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)))) (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 1074605100974796305447552958514)) (.fork (leaf 101717107974323) (.fork (leaf 4522419) (leaf 4555187))))) (.fork (.fork (.fork (leaf 99517816021045) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))))) (.fork (.fork (.fork (.fork (leaf 4555189) (leaf 4571573)) (.fork (leaf 105015642841239) (leaf 100617327796375))) (.fork (.fork (leaf 135801968418967) (leaf 100617327665207)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 4407735) (leaf 4473271)))) (.fork (.fork (leaf 4522423) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 101717107875993))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 136901614182553) (.fork (leaf 105015911276699) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 105015911309487) (.fork (leaf 105015642808479) (leaf 1104319288916514748262167855166)))) (.fork (.fork (leaf 4407743) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124808731320451) (leaf 1119166711812874212685653246020)))))) (.fork (.fork (.fork (.fork (leaf 1119166712108040133912984830020) (leaf 4473285)) (.fork (leaf 4506053) (.fork (leaf 118211393151111) (leaf 131405666967751)))) (.fork (.fork (leaf 131406606508239) (leaf 1143928535577249675705230868558)) (.fork (leaf 132505178595473) (.fork (leaf 1148880900271092483464258715728) (leaf 4506065))))) (.fork (.fork (.fork (leaf 4538833) (leaf 120410953392339)) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669796396540917596242) (leaf 4473299)))) (.fork (.fork (leaf 121510599237829) (leaf 134704738771141)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158785629363652716749034913876) (leaf 1163737994057491022556762914902))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163737994057491022557568614486) (leaf 4407767))) (.fork (.fork (leaf 4473303) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043033) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 122610245066907) (leaf 122610245099727)) (.fork (leaf 4563499) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4555241) (.fork (leaf 138004481728683) (leaf 139104396091565)))) (.fork (.fork (leaf 132507192090799) (leaf 132507191861423)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 141303419363561))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192074449) (leaf 141303419363537)) (.fork (leaf 141303419314385) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4530727) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4588017) (leaf 134706483716275)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344051) (leaf 138005018599603)))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028053) (leaf 139104933028021)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 139104664330421) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 4473333) (leaf 136905775538359)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 135805995245751))))) (.fork (.fork (.fork (leaf 135805189939383) (leaf 136905775554793)) (.fork (leaf 4497955) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4588029))) (.fork (.fork (leaf 4432411) (leaf 1267728283084220674326203465856)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 4588033))))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665))))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473))))) (.fork (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 137998441078801) (.fork (leaf 96217535471641) (leaf 99516070404121)))) (.fork (.fork (leaf 138000722780211) (leaf 138000991215671)) (.fork (leaf 138003004481621) (.fork (leaf 9663807499) (leaf 9664815120)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 9866182672)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 9664225296)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (.fork (leaf 123154966773776) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 15033589856) (leaf 16107331696)))) (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 98967723868206) (.fork (leaf 13087653934) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 123156980039726) (.fork (leaf 131953073193006) (leaf 136351119769646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 13087703092)) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (.fork (leaf 117659824472116) (leaf 123157382692916)) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603)))))) (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 123159127523406) (leaf 131955220676686))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 117661971955796) (.fork (leaf 123159530176596) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 123159664394326) (.fork (leaf 131955757547606) (leaf 136353804124246)))) (.fork (.fork (leaf 138552827412566) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 136355548954736)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236427) (leaf 2482187))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947))))) (.fork (.fork (.fork (leaf 2891787) (leaf 2891915)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3088395)))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350539) (.fork (leaf 3350667) (leaf 3481611)))))) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3514507)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3596427) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4169867) (leaf 21543125008))))) (.fork (.fork (.fork (leaf 22079995920) (leaf 22348431376)) (.fork (leaf 23690608656) (.fork (leaf 24764350480) (leaf 25301221392)))) (.fork (.fork (leaf 25569656848) (leaf 27448705040)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 29327753232))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29461970960) (leaf 31072583696)) (.fork (leaf 33354285072) (leaf 34159591440))) (.fork (.fork (leaf 2236563) (leaf 2629779)) (.fork (leaf 2891923) (.fork (leaf 3088531) (leaf 3350675))))) (.fork (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 2236451) (leaf 2482211)))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2727971)))))) (.fork (.fork (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3121187)))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350563) (.fork (leaf 3350691) (leaf 3481635))))) (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3579939) (.fork (leaf 3580067) (leaf 3596451)))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4169891) (.fork (leaf 18322145326) (leaf 21543370798))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 24764596270) (leaf 25301467182))) (.fork (.fork (leaf 26912079918) (leaf 27448950830)) (.fork (leaf 28522692654) (.fork (leaf 29327999022) (leaf 33354530862))))) (.fork (.fork (.fork (leaf 18322194484) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22348726324)))) (.fork (.fork (leaf 22482944052) (leaf 22885597236)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25301516340)))))) (.fork (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 27448999988) (leaf 28522741812))) (.fork (.fork (leaf 28925394996) (leaf 33354580020)) (.fork (leaf 2236483) (.fork (leaf 2482243) (leaf 2629699))))) (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2891843)))) (.fork (.fork (leaf 2891971) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3088451) (leaf 3285187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3350723) (leaf 3481795)) (.fork (leaf 3530947) (leaf 3580099))) (.fork (.fork (leaf 3596483) (leaf 4071619)) (.fork (leaf 4169923) (.fork (leaf 18322407502) (leaf 22080503886))))) (.fork (.fork (.fork (leaf 22348939342) (leaf 23691116622)) (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 25570164814)))) (.fork (.fork (leaf 27449213006) (leaf 28522954830)) (.fork (leaf 28925608014) (.fork (leaf 29328261198) (leaf 29462478926)))))) (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 20335722580)) (.fork (leaf 21543682132) (leaf 22080553044))) (.fork (.fork (leaf 22348988500) (leaf 22483206228)) (.fork (leaf 23691165780) (.fork (leaf 24764907604) (leaf 25301778516))))) (.fork (.fork (.fork (leaf 26912391252) (leaf 27449262164)) (.fork (leaf 28523003988) (.fork (leaf 29328310356) (leaf 33354842196)))) (.fork (.fork (leaf 18322473046) (leaf 23691182166)) (.fork (leaf 24764923990) (.fork (leaf 25301794902) (leaf 25570230358)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 28925673558) (leaf 29328326742))) (.fork (.fork (leaf 33354858582) (leaf 17517248608)) (.fork (leaf 18322554976) (.fork (leaf 20335820896) (leaf 21543780448))))) (.fork (.fork (.fork (leaf 22080651360) (leaf 22349086816)) (.fork (leaf 22483304544) (.fork (leaf 22885957728) (leaf 24765005920)))) (.fork (.fork (leaf 25301876832) (leaf 25570312288)) (.fork (leaf 26912489568) (.fork (leaf 27449360480) (leaf 28523102304)))))) (.fork (.fork (.fork (.fork (leaf 28791537760) (leaf 28925755488)) (.fork (leaf 29328408672) (leaf 29462626400))) (.fork (.fork (leaf 33354940512) (leaf 34160246880)) (.fork (leaf 18322686064) (.fork (leaf 20335951984) (leaf 21543911536))))) (.fork (.fork (.fork (leaf 22080782448) (leaf 22349217904)) (.fork (leaf 22483435632) (.fork (leaf 23691395184) (leaf 25302007920)))) (.fork (.fork (leaf 25570443376) (leaf 26241532016)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 28523233392))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 29462757488) (leaf 31476023408))) (.fork (.fork (leaf 31610241136) (leaf 33355071600)) (.fork (leaf 18322751608) (.fork (leaf 20336017528) (leaf 21543977080))))) (.fork (.fork (.fork (leaf 22080847992) (leaf 22349283448)) (.fork (leaf 22483501176) (.fork (leaf 22886154360) (leaf 23691460728)))) (.fork (.fork (leaf 24765202552) (leaf 26912686200)) (.fork (leaf 27449557112) (.fork (leaf 28523298936) (leaf 28925952120)))))) (.fork (.fork (.fork (.fork (leaf 29328605304) (leaf 33355137144)) (.fork (leaf 34160443512) (.fork (leaf 18322784380) (leaf 20336050300)))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22349316220) (.fork (leaf 22483533948) (leaf 23020404860))))) (.fork (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 26912718972)))) (.fork (.fork (leaf 27449589884) (leaf 28523331708)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 29462855804))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,37193103907136902041603,43893531317140859200334999466348549,37192959747954937597959,62721974620447916003344,29856974738307892275596510602104850,29856945013238511299420266272559127,249914984625692740376979467474434691096,26611551472501694385986224773140513,200727545178449032575217684647669960740,43974660955555465882030788471492645,4476666847251496850742612987942,26611551468874179003327384360587303,2795589178279578608743152335584827031729545696354209435692,43567507215594198805125342282715182,252573765135816230549585931142220648495,42512821916204311943080085215842352,252573765106100831984798803976665862196,32886730854116157514563312765433374896712696565818,22068687851214777970012097658523712,233962301564917945434038904101108486210,43567269502090665129625028923592773,180786691055414826934773596026428461129,142012026956,3169205089899514502266808701005,139864739918,140940972111,101211738192,145237708881,3644650234838908657026756776018,36602663981582066421844,1306811905249702041557340940604628504842326,3644650234838908665822849798231,337644682622678749505226878858565652570,233962301564954217193286210091148644443,42269670743487100654289191162679389,146314006624,139865002081,29856826167367962444069992996016227,3347527697054309484932488564837,146311647336,281811264772426257750606996552715341930,142013272171,142011240559,1287211731688800043706501192404475069912759643485245553,3288099320137791868688260272242,3288099321908733349556975439987,3268289863133344097525284802676,26854801702185222375792807223038070,233962301564917945434128989302559871095,212692057929625910616795628322530791602,233962301564951795799709967101868380352,233962301564954213651349200758264303809,2206991148294064896001969964121238533673771585601999573190,39674790119581311752153971198857452,3169281252668872079474821173486,220668398984603230484223859161219600630,25962752021863400093065534578921721,225985960004859882678661500509356691708,220668399459944399538034935507264639286,43162096766047774152942870219264331,751328401830199965595201289394025873053751355124289883,220668398865760987745790957904384790877,43242750948432238402841872903016799,180786690857339584946068513693184037216,253903155380969617994779996593158066530,1807715528375983369304425462182405211591013,29858083935000943687662457752916396,285803329997958015855437189731939979694,2994131061846204313416426277657773259178704170303369349190003133696098445944295855,3216460015807139145979633823338363902220670594747039645513535332103191227331416496,370922268568532057768090241888514330499668912879257846154200915437990937268657,349211251836495778413947995395534558270324463383177413006894349405800346587570,3453602214565162766869078945487878179924237461620202698614710612323456947355816371,3723878398533908730527130325430,212690516010896621932307325074059301305,25962722349988821341376621411570108,244597423605431250413191978365706736065,265862475835286759219624245176182510019,2341300877963929563555027474510490168103364,29856974723800044570451421764784582,25962752089563983969351706162401737,986041800329973693180084281199480153837536173139868075197332919341546886035347750228455756235,271179956122054270383555546618413191628,271179956122054274810828167504234025421,233962301564954213651421275946368668111,25962682735907564155164629111149009,29856945013238511299404873109770706,180786691213871151963536491380830638547,25962603507745050016945417319125461,289791500822561956476607493682885169622,34887794776707811614253449079099864,25962752089563983807211123655053786,41657524977320113908159717963498964063937754141150,122047429718497046194311240301905140033911867412963,35374632025900666463176820036080101,244591987919657472650655796081387278822,1916619174338915858696245878534242788872680,244588337076025290608459886472533021162,503902246051972883237624858180578560168052333522431604028357215541371793215979,44542568424457712653901311507501549,200727545010123037155373195676716569070,212692057454248473050364196373801210352,23447356888771741744569669006987763,41945152189828673927506035142103540,27099339509208760423651869536489974,220668399459952862018772237913366630904,1807715528375983369304425462184607456072186,10544766670265815057580245487241964792448763014180277588476,220668399459952862018772224714126823934,4642603440866303057995864279873436279188842072899025997162606463760006194579477600273024118091745759958831615]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4363618107318032579805223570924463828061950125652165510622558765295828272592673018198452692333904106659988057235593593773686448563479135054888455465081707473832973635555330612249348374583292395024507016280026386897500335537292827508504293759036778689495170093051047427762415357364321622616475009551233149088679084466828048495743158614995128284440090423828972279939148563514375498185073969726708232432168364276315345235720468385634841001554547363152697590401986436277892029578287538561701049678716549102232021964705176138388764782607901199637395973112546713623697970575119746996410658736581815801502883144805409254840026079528230782442073832937148802468006962579048577233750257339526622655129094809554114247287095561187873720566178791942457859059961132075902362507096265236495180367246244895587731359028269884640587157629508886062209331763194643707651185645480722389455413529727805539094785684098568504977902792869325302690974784708080488638279766530467290770526395737101393678900305943137288940147864894997736748395872245752726042481720525677471232497932345557098109296526434642110926077725194517623145610774624679116993501753660948492179028139347229873483783158979018768325869855599693534862458914176226454742309007930516282322333455174233785866807466718913716808715601886887645589609163069223522363679477974739886491531836097446872042316158245527433389573521607348692637541726588787845556785804575601934468979775375341570501685260308117676962167071049805458992872866837793168695948922413881370227456729261189876671427689951701803399446565176680702387331361955136845763392434237165824819070539086554764955038019331604267347144158256137887714267638744643172452237106143356158409458998325644743008910278317038174774059863099386212207775775075990418935761267519031314965718494250952770442553131747998336733516307576081067064313487015656272520461806823015032836852894820986861259466954036833738785573234970635533995358650431269882080678084798976892925964176755045307537561465609598622791001050928187309053203317861299133553898300269663033918578261846811786742610278181620224644754574694896782440363673848119922448453392349922004028829620123854522905275694765980861486807183883080139819770045036167863413014552045452458358733286887500694606218092448152518626211568242485964948422049436573783149883010712201967007696220317216770083602834996115917572017448325770277235473647462189437001033264914215854418724321447649737524741471702990272824355173892558117327092026487152983260406878956332308956795937473514576933392738146293691916978988798805118117862185240507594892913914273331167799676704800006749697842846219086882953813448888213200009118570105228063041188380420409948940634639907223476311004748596465958958730565611311118759093968803334155049719157230441692024495418412049875830723978543684019387870992205278012546134961369774608478378291128578373729684186723262971991040846598764696603454795429575746860527416990422241165485068153821019718151597615660927835014892127581110218736034695577307400055169395438289230848699741040062678928394270850571747434724757588384479293854243831926577668918704088720157180355228254742835732470125001089889150620678974247479775074556296949007869712025786506873055332708630020593725278044716027055379543539124740609199789737517789713004776155831098499336540954951458213634241520006279698894347689827368982608130418168177022855733929390818874228944670606)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2733473160643470340087429075456,291121134486348403863161126539186868740,34400779250852148744550678072136198,200727545010068633427437175704557556232,496665240474640621023651671617535565927222959480829068775891116540877222613514,30830530399284353119650679734309388,2911758290802529200292499755533,233962301564954213651421278145123488271,2373977959347879584934389398718513078211090,1916619174420104918231852760711298420085267,29856974723799453788243500499112470,2674044785497858175912212894231,904031575804392245143645056591249485087655456158093849,24502874109260193320881697697501724,265862475864968302991017218532130722336,26936099741556029352577140663915044,265862475865002157194043504385235358246,30506011845625926320801136804270632,253903155380969617994779963608614539819,30506011848043778158188776342065710,25962752096817538833002882751959601,42837340469862738669863241236419128,43486615319706200879726026239840826,495760614777513580959127710101005981153975615096901579259241123196522280161854,45110475893359959425771834543510081,45434994447018386152554990564086338,138791064131,138792374852,138790015557,138790801990,138791850567,138791981640,138792112713,138792243786,138793685579,41944676733798531495709248820712012,41944914447302065171209562179834445,139867361870,139865789007,139866051152,139867099729,42269195287456958222492404841288274,42269433000960491897992718200410707,145239020116,145236660822,145237971543,145238233688,489428234897308358809678485054492571686393585439226533523425017540382652011097,44218049870799285927118155486925405,140937761374,140939334239,140939399776,140939727457,140939792994,42593713841115384949275560861864547,142011306596,142013141605,142013207142,142014452327,42918232394773811676058716882440808,143087669865,143087342186,143086883435,143085048428,143084982893,143085179502,143085572719,143086948976,143087014513,143087080050,143087211123,143087276660,43242988661935772078342186262139509,144159969910,144158790263,144158528120,144160100986,144160363131,147384472188,147385389693,147386503806,147384996479,147385913984,147387486849,147385455235,147386372740,147387093637,148457951878,148458738311,148459655816,148460049034,500283743263306752130638264899057063047637646501630336402124166041124507914891,149531955852,149531693709,149533790864,503902246052012375949847544984429349674908660893704431418265484572078672089745,150605697682,150606615187,150605435540,150606221973,507520748840639014344611451462100057288467020543232871654590265041619078517399,148884245591001468287138688395452256921,43568160889042846643447563874079386,42269611266746657269405941041074843,43163225779453746131677400647471772,43487744333112172858460556668048029,44217594224227918884573400583508638,44542112777886345611356556604084895,45191149885203199064922868645237408,45515668438861625791706024665813665,43893095480028267547037878207058594,45191169694661974454170502289363619,159523424806761728873311335728447427236,44217831937731452542039522345357989,44217990394058842542234905365320359,44867027501375695995801217406472872,156867078403699560462169804471293448873,25963197756440607443559670334100138,3216460015807179648429410402833263935332277257101853112069764343046098185954431660,26936753373896771997326899487871661,36672854840490146402280107889758895,26936753373896771997313700248064689,32291636424574613711617968346075826,3169281252668908119266956415667,3169281252668872081673844429492,2852329912262680086762054226613,2733434475017242671953838478006,4417277155666058993048671425207,30830500683885788332523516058833592,3723878398533908730527935632057,3723878398533872701730916668090,3723878398533908756916214698683,5070913132336882697304813867708,4952064843050818288247934423741,3763492480381300689683561190079,3723878398533908756920510714560,2614577723545570838075144278721,3644650234838872628229737812674,2674044787859293618926168249027,3307908780684068547398021354181,3307889435804919377075756274374,3307908780684086572792720855751,3723878398533908756920509665992,3248480404358026903089242706633,3248480404358026903088705835722,3347527697054273456135469601484,5031297842006212819711761978061,3288099321908733349558586053327,3288099321908679299764377227984,4833217762395335503453115126482,3446574990340905884941785371347,3684259480983130226464554357460,3090043417567351111140193866453,3169281252668908119269104423638,3644650234838908665829293298391,3644650234838908665829292249816,3307908780684086572791647113945,4595523601084369933857034867419,2674006099871630507778622296796,3248480404358026903089244672733,3248461060364195340917863092958,3248480403177309174984658391775,4476666848432160535651939324641,28559851264043388645279596993843938,29856826167367962444069992995918563,28559851265248772635984480359682788,3644649025913053013600563106533,220665883688486002845391156710414389990,29856974723799454148540266781774568,29856974740725743464459209144701673,25962722379003041012127721604518634,3307929330356966659838521578219,220668399459958907385740074008964403948,41216391921713714539212265485669101,26936277996459205673996728802874094,220665883688486002845391156707193164527,233962301555043439782256570371100021488,28559851265248772581947881634042609,1287202962678927056298359362745851655836206944544625394,265862475865004575045682733644121641716,30506011848043777960030395153748726,26611551472501989533895802172478199,999812544253998590460794385441513639343217746919920376,26936753373896771997313703469290234,233962301564954213651403246153889747708,29856964820279139505146324918506239,2341300877963929563555027906908830953804544,30506011845625926320801142173078274,353584789282056866021444330250694628100,285803330275256584802972368094839116549,26936753373896771997313699174060808,27098557114181036642074973939634953,30506011840787713996911619969028874,3248595254672217664877708317451,3248592836820578435619358970636,3479275619725248328983523385117586881175982862,244591987919657472651178308204752179983,29856974733472188510733840984478482,29856974733472188510733840178254612,353584951541336113086410922290035364631,26611719851689850257485671195480856,33270079911961323682332773132433924445240510944286412399534644388996749886999192048409,27098557110553816461373319267160859,2341268975356205881830385713793776831861532,233962301564954213651421260552936100637,233962301564954213651421258353375974174,106066052055253374378616006709090222466923001871917217854329634,285799435537612702230394078295844393764,566724052573126505519147016052357463359326915409114420033887525441670653589899721954279295974084491776807,1677031144686099795064038543006562897466153,28559851380101300345963122765861675,233962301564954213651349218352329397036,4575714142308998702786828014381,25962752021863695313050305719440174,26611551471292768566371595600466736,233962301564917944105729211220783797042,233962301564917945138872997732151694132,26936109651121710621469840138179382,8141604095638547892120304075643675190909192072249525736252,507520748840639014344611451462100057288471673165786190120143570360482045268798,26854563988681688700292493863916351,200727544564406592507241439458740343617,1916619174419807806578237947275339799302980,265862475865002155865607695309296112453,2918337352985941592883281858904180409832263,233962301564954213651331188558778078024,372204042546194121397460360335843201866,372203474559489802933572223882201469775,265862476172013705378482625205320029008,751327671079381300143742187551609514912241527158018897,269408099156990343750078204944663368059641247310123858,3666789717468756055520180534594975302442822852179804280407148453794646,353595011675925481313622101479824364375,2989205819554688886890185199009368741319512,47489730822237565450709589855320293242477733425583309436134607643176473440,285803329839493228493781202322612228961,233962301564946960096377471987784618850,212690516020836418285482280756957942628,2853011777545171869053897302618575758234469,3248480403915305045320213468008,233962301564917945138872986736766784361,348928272010818129802198241841128772459,30830530399283615051696364278158189,40242836246231324307301269463536494,3248480404358008888690196353905,156864157617870762744337563727712850802,99064255347,60628081112627028933551229445499947012600458950708993610389993948102169461,245263012109722632767888566563999060857,271182714529760371142857923549102609275,446096283949101959950209918,271182714529760371142984030935738749824,11683460271360928952060639893885827,1851276988902834225634026231959291540673412,52093929536524157817736,489446786912857656984036624935516589297874832566660359499886877966362928911241,233962301257902770029004739477327877005,507520748840678507056834138265950980594348691350476640610667818870214380393359,4282233123276535247531950838859133605558686608,29856974723800044570495402229896081,244588336937369965121498335071832544146,26449272401930184010181749831209875,236968727547448260767086522290024252662352056466834517009813836696,28559851264039846780347651235779482,233962301555014424824607943530302182301,233962301555014424824607943539160552350,289791500574969112473386983034631885728,446104400660633770826765217,159521477319078196647846131822777865124,289791500535351403996074101564446774182,495760614777513581963463993750647602128805546364334079260031524105076562367400,29856974740725743914823576639247274,26611551483382321910427464744833963,6699930194347812483203797920870756898074825795855329351397328918320046,233962301564917944400877120798183134127,3971604240612295381216374363057,180786690877151461277913056608269046707,25962128096455789640779783964758965,285803329829580036330057194135986017207,25962752096817538851017280993006521,212686865177196978851373818865549480890,200727545634048443732645679314963469244,25962752096817538850997489246409664,281811264772427466086040704641112740802,949717943062093302253765914765940827271323374549360467878189076788375320299869060184689569367026560144326,29856945013238510993142506262533063,30506011845625926320801133582128073,3723877189608053087101741962187,115889914336968452093596930226310277387316564337399775059363952134893954083616780908401613,291120891097433160043116065561255809998,30830530399283615249872344632398799,10544838494668279926678850064167302132531156920257446417361,1287202962679106736687261877917840783126101621098419154,566724052840124885009260776351737827049414259829489264809234694502186878762080096778871646544841493877715,265862475865004573717246933364547752916,271175493397689143943090824959410082774,3723878398533908730527935534040,3644650234838872628229469377498,22068856289649154070303106226590686,252563705030939839788697532302248219615,25962752089563983933305310782460896,289792230989307687936742755783931466721,35375028196935940409237765856302052,421582301582666408284095732846534786492050049769690427456109323583901811512293,35536663516926800193909147859358694,312388539069637331913081823360327554024,29856974740725743986867969826722793,350936555684355638941192705867319153643,25962742176372263093350481607529452,22554663466326436531393935880426477,27098557110553226165562959485932526,26936099727048771907200412662764528,29856974740725743986942745207378929,154873236647647429155663556892562297845,354245183993957794326849152608494523383,180789044280397931634582743388680098809,24502874167286566609022247913329659,289791906767859638938543304787067802621,25962742176372263093370273354126334,212690516020836410021178788556307436543]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 879003889888254300042180231360553527400815171191181630457798965442070559236785070925392362002378930662440003895873964292508670772528330160464126661949571064368788619485546210499866804291584170280087157544165699683697970594623824233808153410396807722651027699637598176113466953787186148057913650875950210489288672221699061473790986224822908563204009688445734144076351473385200237526984071542729966234216730572949238821881805270409392422924992792675750499481332626434223622158495734725048721654422965674981812469990380752144707997560041277770773330271161645289554464506872309008259191245535500608010854422182428722747909967521502765597066223811332586081501035047539388249674521138300961545663172077886713953457074521980566361997010911850397296225814946755502978239879108998850329069221116865666866187722343761543529715800839106153664563288550990308274629100610770653499142629038018588714091655518231247849689373670297512562095930125533192446337473375355816568892898509410877849545054780762950302926079172251671619682940462483020011759780304364451535858053960492415467602002197815214613240401458303893779193920868551625866523779077065903754143914948381459506863919660523472502385133386795904125439743481806298349416078814767216340665167726198345904438427687278331931410479352130130456446758611306126012533332058652345618137564739508522067258553539306417496741323801740750716979138687373766768156677081960980448781361217755172467438504382590166669752951616400157695538905110367140314719970370192327296895209196859951120713263089941154110963760854394713427070787664101095136175429698115859055867078807057463894426299138087013473113118617433392101738525133866436737215092427396051581135024344292304879263753163325159362973998225593409243954918541211671137896201077702835442160739710133101765697234243769920663770495740421356748150825426357094216598571765766931954911040607544446264371960615066017502034485712796934997407105853940126529153786972298668772103953607821440638558248485384373917638493583320633999232265771149713271707547610353431327927237671460835094636779975723216816324545368299370478353302224981978364649247231854572261315114674325570174270069699684882067722279872244715090202331821264821844014319997160519913436602703047424857646610587723369618212119576519456548219516912250070716288464880440152839038053485560734182195311641313783783294009961752898735884780883304302975080840200369899960556711340221286317121896180978828166442557985546046187716132727457120918971720376879781672979280999924527267792366653901402004950385947292993914160910907470867691999975127252987021379370191175326609855019130273993084412265590643614383453417324800269508834173407159693922167471071516824311284003825344152018940486440541845841400559111130187275415889140126550167764412739190114062422476871726906629437838152671827882378966788850993604285528755901422605240938580210948673065897802035950469812088955837684399239781840534124892346071532941167720189988882629150033287936798067583157345660498228745135922785713327650249176524480237831743662189547514722119055181960939170579325233508924872942078877132986591518617897935759255877364843638492104813100987188654073944102447434044437308109483720011824634933448382218663047000074638923169938847866047237028759739814158337288734007058383261634424631921653198730910039785501697192412368414872545281229921360950933282437943933364972103167583879540762247115759897938364276129827173603285537807053186104551464430438423068598445733358246267904032943509397702464019711587953919279182546992143662933680133395172636573653299266625558946450182023388129178303321380198171219642344437792043738982940363385512617680545612877228893850358396557855998817761513614717201276542052014257883334968693505346984171698427202595113998461330585439863073814909614633998444983211944933273880767694885943236766251511262232450271295493541380498153721632354271358155579376910818024859822705091965368503926373351607072674140421133805729404920472184212396395789667980784768680568364639236348246550485545137417416364076562339474890699455358814822035887751365292097995750456275083513741739809337638012356670616486686166765592072261666406508366347423401456353482078029275346032429819934380994367692597141378968119106416470464688523670114174880214131792278532674001173542860401282989274951710490332658469288150978)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [35537247862103076625400500556862465,25962752096817538760938691644265475,271182714549567412066571908728794911749,212690516010925636152086164764332397576,170823972389148109520829347022620759052,3307908780684068547398826660878,227315350279731086245170045999448265749,354245183993957793293813470082250150936,29856826160113374148393130110915609,233962301564917944991317048532981879836,220660610242190476886619678899851105313,709259271768990676371042281244390640346524638762987575639843181609,167502038204720104756529083238304879659,25962752021862366931282220647486511,30506011840789780320504644432991280,233962301555033768375591571344690517041,271180037271499730046202059476307809331,29857420400348812579478538015904820,233962301564954213651421278145392120885,28315135193648142646317009315632182,233962301555048275485498989095393694775,30506011845625926320768148233294904,233962301564954213651187057966533350457,291118375831047045676109500998177461306,29856945022911246021895213595137087,30506011848043778176238367545791553,253903155390880393487528398838243988547,233962301564954213651349200745378911300,200727545010068635050768679594825552965,904040344814216246511890287541567807235314452946588742,3724019843887875353464639591496,3169272790188170816862733472843,289792230989302851790598324310127547468,2177923469780758495919401224712934495097937,1287211729547928504647561370817046115738516938911126611,281811021314183953288591506789509633108,3644646608061341673967591003221,351586728002387961548005855961689461847,30506011840787713996911622384948315,10691910169163352806344408622477431478374183553507003208797,25962722349988821341376621411341411,265865153450081387399248813215248290918,271182714549567412066698020513477563496,34888101777375073651259213396513897,265862394705648344612942549387177366637,2943916169519694873247561717574021342166094959,986041800329973693180084281199480153837536174236306524527294812695070409558435950354580804720,281811183622980802515359192178484319346,265862475835275876673440246468148991092,33103002145452433817909320525550710,281811183563557262187635827371307963511,33103021987555305858152680596968570,212690516010925636151978058582066205822,30505942510100885079679265815663743,28559851227771334232054041977853056,2341300881452504015382672551962631566988417,2341300879343272075559443289259857728181378,2003795266946496588838275863450103894021261,285803573386873259675482277098955412622,35537218121317955232211248051066000,28559851265248772599962280142050450,351586728002387962581041538487933834388,30506011848043777960030401059361943,180786691055414826935007816193742738588,218001829662727834746766376423557010590,200727545178482882498184913062997464223,26936109651121710621469832621757602,22068687892318255800852101250421923,271182714549567408672370972777689912485,54455112777958980424870,817862572552190275153270247293176666150925368139717711295872930983,27422946905149826026989546490664105,484814970777868088527393962,19148456740462739592814643741037739,1426203646406363384273394832556,21905774882800077508576728058008750,23853123972658047144816119916893359,21905457970150020451226353882207408,26936753379942138965160792841163955,26936753379942138965160789619938484,3644649025912980896623501022389,25963197755239945819331059543708854,3169280050826692261144004302007,25963197755239945819309065552827576,3723874771756197649870732563641,3723877189607836879129082041530,32453915507237153225034192329905339,5308427139790646515001352918205,5318301638800411886760642352318,5397655544949697129464526443711,5556111869978225804651614344384,5516497788721093635854842369217,5516500206867916803487610148035,5397684562711358952885683885253,28559851265248772473837299709252806,24502874092334789106400322591855815,28559851265248772599960081120138440,3248480405686318590380841637065,28559851265248772509870494774727882,34400779244806634040597222914266315,2693952182761000181303219721421,29856974740725743968868964479964366,28559851264042208053658877703492815,265862475855098636879760462186579236048,18173989825034336628310232526918865,19473074317231656356605387662169298,265862475855098635551324661907005347027,265862476172011286936547585587996529877,2003795266946496588841817638312256127669462,993848156205877428237179536917616913653569662451258584,32886730854124797821054468377034102546341315056857,32887310717063413337113088666322112093838343509210,1287211731688832716795413882423629771671471279035389147,87588128273402520507124119655136813270384987553759181552391389,447606166683197760683615782468577704922341420401486074406953391326,719132299112917912623972096339734743376421053956789054819934835935,699386244425063440118112466149046537316628223569186096459751527648,55635704398676391728353,27422946905149825990960749471700195,26773830569670458164952863059580132,3169280052007283877461758481637,29858014665971545108014037271483624,117320226025,25962752096817538832985289760183531,43893095500583696027472894103885037,44542112798440445962242664922518766,29856964820279139541230102888486127,10544838505995675841330097640283221506023319266025803093233,117856572659,3644649025912530536666133599477,33103021952493062383989320865027322,26611551472500956498200064340235516,30506011840789337598651277476893950,26611551490636024402067829469484288,4009396100278750075370493185711331398137290962122170300208178183445997226969961729,30506011840787713942842038577435906,271180036964461581656322210144965104902,1481023850745346749501718801246537436632328,30506011848043777960028198278010121,3723878398533908756912188167435,1287211731688832716796062939342823399691438275190592782,26611719851691621198959957067961616,147926448130175355678900554159420169452664816796613984845368845153751646319638697993392458355647976723,87588128090819312850985819501747450041106151140857559750448404,244591987919657472651088220817162933530,218001829662727834747757170540064904480,539746387153924151535757361444083591564473143712834717659756074275,65887010150625506511631089732596156705984235308453672570164518,271179956122054274810954279288916677928,2177945404801116451703865372547618703938859,2896563935017990779398043879188531699062060,4595523601084369933855957095725,36672854840489556052283616873846062,36672854840491326993900825030858031,26936753379942138965162995085645104,1481004571746467187767210688394810408146226,30506011848043777960030401059263796,26936278024267008336379222115620150,212690516010925636151815924593944466743,289792230989302851790598335305243825464,1595471651057511637145781069908116348316134054427727161,26936436480592036955133001238615354,279024077715606589447871327008348847643901038160495935862252901001456304047760286837642555,3169272794910591327533938545981,271179956122054274811332581657615799615,312388539307329073158672848823694071108,29856974723800044570458016686970181,2923770571688446628979705273270462346237254,29856964829951874786137994779202889,353584464634741726735062828236680893772,3941850151993125098955074540879,354247131343001714000621606652441072977,94768633170,271177440786321753299694849295800603987,2901992500205506567318049298394829180704084,271180036964486970131641859677476361559,3496097431895658550305350358360,26611551483382469574447648922146137,2308641084982070737509490293349774592841050,233962301555014423791446169010584720732,1921986594551649649267268345641602916652383,291121134486348403715443065359309673824,33103358707245695955364507380618593,102284825954,25962742118342052648240021454493028,3169280052597579674625787303270,301056916859746096622605681,1922051727291380289608230757603231918036346,11062487351322253089309488979098320861083538811,26611551472500808888218682208195969,8444846459325246287469827914487439108791911920068329868808759480693298816830414209467191704065414,73348596419527750456714,2373971310124390039708249346681830655825299,40567315194272303165123300609856917,40288013329350044784022,291120647708517916223070951805156005271,44715231907040337171869,2221522815901806024761582831198841428776353,446104105512724192085251490,42188184505795003966374198772864419,45191149905757299415808976963671460,4061289051753091269815409498289952742104626892177172287534580175147159621188621733,168165516615469024645467097897320977831,22068687843956943137421666868925866,986041800329973693180084281199480153837536173139868075205973225832702497635949279276298573227,47371563053654512604588,14117824871366348321472746102396333,13732465152881297704364014811889153839608921599601142273458,253903155390880393487114028083395925429,212696925777254228999785128522730083768,140912285378089370295122160470866695610,33103031854804450847416890883315131,89890825980938897882577792926749163330785217091005,8244528415484465594718361502663735221754415528274378583983570239698659468626209998464456058115518,3149755629781211201605147141876843766373607809560252213589440441912218074173150657,167497332071614554076065851949775328707,33103031852386599208192030580413893,29938936276057447151195979118974406,200727545178449033017939542416699200969,2308643074767632011754536439023543803712970,44541984052677983956524303715145163,28640545140307069604022170619483598,159521964027565905987051476491411920336,353584464723875827563219733036420634067,2703769857682865580741826778581,46406691462432421990694970467534353372548278982103,18323766134575783319169258312012799157909080930721754469179817681964838188038324621250597521626586,136647972316,249905249059174630819870845113952114143,19472311680877639496387593195001312,362235156759580766863855809095406327265,3763488853013203693685460866532,34400759436557670040780546606634469,25963197755236404044468907309569510,3169281252668854067275066938856,2009142084206316353665429595411869469873641,28559851264043978941072362708145643,3288099322646693184499247093228,3723874771756449818464516478445,1219686991570862150468904830243320515007982,29856974723800044570442618154554863,30830530399284352705286530546439664,28559851261625537006028346532828657,34888131550802225155689387042215410,35537188440981190927180290747733492,279012482343945399715630473508258484488328261243528163000605814241003473352331463471142389,9991414488785381249325662952131198711021704694,1053712003611705592291315170503120633263531596153525751,8632008733587092212034502572815544652144685900650500855288,11329200885511681290461256644946670601798084175738814502393,2232809272576138240379711641777931023530686821565320537531086094721413642239006734629641557498,119759787833843151785595664995116615669102140827127171778384300922703861892054902483135895894408730107,673058171507924143443632959228128929236904449719048818646173783548,2060145019191591904061881325053,54885828152100092003988953573588042635777841097171031594433923147618588158,148883677931155638797698606565929522687]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1331954243666181259664281103040456123778639568791798645947660737142800292693678605657975778386162757405420130207121621894577851586975981228668725652099966815703349382634175063809266901659237361095278303322759206898097908126604079535004474787591597553428652171912079516609515395023421689234820701327296324684444116781495272459250557011320249028702492575534452126806794128207528429738035143467848361160858606396721267970017997127677281148171820005816892399184022112879695422559533406175520129335913351994643846863061616764046391416417922293309613665000316889628053268317572225681268940363437514073260160724411892528287905644500301450675682454235598438897683014928251838508525593350006254711883639317795504836809077645709154092145194460665373987210489243363880206637894910868178650810458658345357293604513434727335098455892924184852958086835079578840595332755161388819830413927297016673759227578972423926696203406423739807402436111818448861859437060369149260003966891598917955195872601449519939925687154609097214122792969104214808315779807017814143834691049565292645219764142302812280837887151111483782313081467719346934343924424400649410338147636506655743910526933766561919355703002782426775608430792887688088814498482308755207630193061326770561963381934025120502178946543074850442588539954819023218557504558612225901320609307864118531789056635849185733077877136660227002173199953316382959477108538794930699774146255564804882280127261731887009247871397654854916833065090950643251265436599756605284960217487374410942620396881408696290141448188379641556256333067352166217472142458465352206832114972261197945805280332896570022844926772271653848638010367349998593451701796070836996420670329355201909527382373780155202782769908611513743196998806401656985339251101753080884504945244464290985511130701876965057784203061096806780390491459629230664258966177190511181469526953951047666126951724314059235736448566749604188135643848017555543220029597689062454193554801971675907165922966797521974611679167981822344349523950550166648674164653682345125186717412409845105777549689472486313432551437686101956381754215108147211603337799374568116215870371400146950543025990490190820332518819403115992343391704681390908519093717898159633611863006277795954588577975794260054016539518309488712890749750482754351998338004678394984077309927137300508317555833726323228290822516415479120510591264160387890241627439252651101084773738187445213634675308799442718101798933136075967450690853582115161885573897537097990876462882430405380424335302585899114223776959816510888335154708454376063594335601258087384453126651902432727415027809236823710010180493914791791177016647416945157969207429732165251904442845024526829384998744998049904594602071810754082695202415900388901090662180074914637516690391211378299835899897039514483459536150053985513291305244134152351637900581896524374260315443835618905759034438426316041954416778040118943905085524412063397204424035805180048043080261369001611016073782329729105785838618631142091138258006180455157268825830793815019523314939356056683540244112851918540697236910586065213753036912441520854089728141710218026411919232272537345656115166714764059538050771319909969990344876902391991751788151570366649241709783090330035025022061143648289259013943357812411445102554379270882907300699417154771815259983379331825549795861810732940117079326315935287960177987949887408634266251006934021557694531048938765550626016527060706460293182914249623181697620148913032580413159971787789285316278498294940017564114717465516829667508145526296635761365860420018114595556809988153218211015537270238544239338765091001857630807662914270997060062742659425679213947208685816304207411776606935812293352248775049493972474759261572624388065377387812908862132235719151772125346040363678821075578197171482841179219835103868360351414306155758729768206930729674095267860877167538187294729806563281196726516505326327566704222258769046064266803215817022112010828254911820046430218348816294872204941967964106069164583261146799153180609527929319704995711692485094067864441903197837311197672592363564348585242247280262690705793208443309560792428659021301896679131191211249683417106)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [5664879328909639666899009550441019518992193024,1053712003611705592289367989842019877606408576895555073,14619114725810931614452595824599196248468582458393426648890579177173629244097007413679798321845762,270829785557470805865567747,28559851264043388645262002928752133,1125543340671128423985212530465956086749541596939687431,11419359161535729140109969975728502133705283102,25962742186043669632255315518952992,9456006026617632002532508992797327201161811491,191832214977065573252540195092024044698482881173030,348930787247542048227791371861170951719,15746111981151217004351306873393275298763609644,426761587546799704031467054,26694028038038880557350242817054257,220665883638975654828929671084488693303,220665883629064880959728941110247462456,290175255597014604755015225,26611719850481367213785215750379066,159524560086853817837866151363186267709,271179956122050645967460099145922778688,271179956122053063819099328404272191041,18198627795581744344045695164961554210323437122,13143681514011552953858130199951982725437948920181880723016,1165268402048490607071945251992753168586314,271844407573464186166708255270979114572,81849667535685986160247000994390117360796541490767,148890817963349795926055152640149034576,696981374021346674534600306441713573303890,167497575985475619003102206428257195603,1023782637246374174374468139226923248000974142375564886,249905167909731594173447424219434096215,271180037271498519054347108591663322712,25962742186043669560208717403035225,341258444614200913996833975057638725687079334980982362,26936109643867417779956117622101596,8762912169371864912962428359251550,1159803945433181406298580303081381951182433,3763488853012987520906568308323,26773830569671196034715811441645156,282480259840127418054408643319870985832,43243147167835614549198031103825513,66690969631197032296141588486259545276733544048763995127125614,1069699889406013868998261839473,20447045878908191852312442534663798,2204275848421087200622929669190624206470755559712638613070602027674401378518976884911131858552,9991414494102374362094068463009369012697044617,128626952999588363535025632936630347485101756389004,26936278010966315509361283783071373,370205900027974678770231356408006350478,364888988044835015278616128166884972175,30506011848043777960050192268564112,2911754666534079754208972740242,200727544861498903604052904536343156372,33573473688068169019021650869619446362189238867006536359607384365022291203767705802391,103856217867581424522463737713902342651320371877544287969547929,271177440786321753299694869087009904282,271179956122053063819099328406688110235,1644360053834293267722837348549924491826844,54885828152097279862405512567773240504376431555392772067769711812146534045,282478231539745929082918361568576804512,26531298953749901136938601457384190325610514075442530595069564379718763169898824996513,159522208010750405368408703335570085538,148888384044471078384890016477175617189,271180037271498519054347108594079241894,30506011845625926320794541882087079,289791501119667565757524818067067639465,148888465094892210810188331483708135082,1219694306057356990957063261885500487243436,56210963450678858324570867864118461770248519592823479834253899776317101742,25962752021862662169265993107379887,28559851265248772635991076624144049,3831672420585703273945420019742591548696688969573855614466540440085778290398533306,233962301535236399153582388585734084285,233962301555014424824607952337401550526,2015865205591647052364411136091317628068429446899275917414993097274631425255118555,291121297022968533017237208294028416733,36663600013810268202193022739620569511224959097976106096450075137488819939,5713813910018623999567271124901235586113266572514198722276,212686783750385253642010752775200610024,128626952999618272787523561836642186912851334895340,3169243775968500065764688533230,289791906777763158809924318839562704624,27720648905758522120134832933673708002714172490416228562273051895692105514,233962301555014424234150003593870055213,2177945404801116462586411520497713007826735,28559851256786291736534893338335026,312388539069637331913352153700063975220,2373975297808347677849115158994580443404086,3723877189607836898926196856631,25962742157029450015573799938823992,1022711431843390665751586338613539238029683249947871648004912288095835399074801827203548714864,27423036036831769076487460338374514,356243407552692432836389369606797596532,26611719850481367339888204340008822,200728275761249002707384825279825778552,4745496987225780777079217940127560882214379240676041065312107825829755,233962301564951795799818077683256170365,233962301564917945434092967101806712702,233962301564917944548541147577282631551,28559851265248772581945682073786241,25962752060549764190503218990454659,233962301555014424086594065402703124356,120366430704342491732803576146362165999550022831359765921032347413532525952113186017023877,1017796326450663813898155357799849828476367701811500936,26936753373896624423361110571653002,26936753373896624423361113792878476,58310428936445423040154049608007468084591563497910186502351066922830075791,233962301535207383605547890398465103760,167499604147192101635728553459038295954,44945903644966468406768773568964820125790593193875,2341300876746955265890076960502016124557205,167493032161160870706969569493859604379,21371373725824522494926580266962631133649178872356023410763487682337571782849751783326,356242920626311558480870442357241288608,33103358709663842742498945082857378,1053712734362524211881893230594688601866209169718581157,25962742157029449979516414812231590,4745496987225780777079217940143894435826584286922283046468832699979687,27098557082746899278730761104463784,3307929331389984325761059297194,26936109630568790988305223232165803,22068687848796336359231651895089068,281811183622982010850828977440264820653,28559851264042208053669874430384048,50624703593718725881494525996776723926212225729630304794613700,92084996241123320824709824814320414237762834438098,227993396240497392373959272034953687095995626138279525311543352127886554077162,92084996241123320824709824814320414270748183271411,167493113290789612578928774942379382773,14619888882543782811709579986184084507576122827014044454856886847003521217907432310763994906892287]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2436032127582863602905454483704507508110555942459265614314524283028302345596383049727726699343640859585848492719190988273866433290902306154450422824224908590635874885249910481166165304672653103780567480604966117195300903779828515182096016562131673847975876118943491647192492897693965400083841410029112271230944663441083378352636937519164470995568290954861577036320464383890475922287475584512416203374701972590779586516369164127816592571336656090875700560764194752122117705756565680259426641560581255024395807012750709321563066935582311303868331853638110036129989755583059655009846983593565728456897311853027837520513089343481169200002179284910523041691067681967206715761086420393588600924372121226392363579530630597694872543132512787970186356514919226329407930762992845231433385209227198285732336977590851673808576038025195319495544630235004732325458462400249573457251167571693150263625652086665094883601843844573988891124214883885575230946828298549110417234059134301056924608317649036433213615605315946480020254695651794435008433843316419725758241590738207761788196294034877477622815529973862329415368467300040005103043761082301564556551774709826418699031678870503098045357489530766294136635099397112189241600669893567578880272891289443873001795286041657831074705634692860502665696107124765443049286827284626577800557217047817425231566364913955070808273654812746614287602500103139795017925468247514775821476194913611955952097856737739562987425877769026887611029248206570465103724765959301610187886462359251286268180554805567762419345339017509151756727888125220997582622632208127010205980459960296479400448309777873156670995092042908569160953408110785654253034198857029760743903867081318948504219542665754695613570656827148558551301530441902550526542726781895089873670992194172596714095311171873989169258043702933938943609460945561601309733389686084993167977950053406938705449494501817423915052348205319076714537461287240382521551201659596790495088025938902231341021222642190586910791191115159692626877694676107447502999406971212590550234459185473454385771701199983961010763494529543558505745508114371689980847029576505749268650502417300152466246082818456670647806066065799591505032769043345392559075338063873814404318700753245588474427479486457375126447752777774950578986254371078503789364562740663782941460204967980725777945431034181134345394943710532336692095107630791608755899290145160110716983999188227964438531043577217953745407902402025661175139237037570384142241598643022699827538706364262723125361835018443263643245316535942780844921304752279390318091393733289493378424235391976801155259062856477036592065011725886930295513346757462613685969374466866199410722748637509256511136036169254626617065687345820444564297347444365274749598853036668307857211805057086437359386571771711329348948750060203812933682675320380424973416152583770560932651517204874614883049883137700208213222054634742222864154081453908850349399556115838412144351705221621858838094540500893492232788019560133459610984068606658084116173844702066913848952167540593560010318137996110917780705867178108984333558915608814769714348673441684304573519676825900988694648746232731258399078380622000358134414130160828175742240117020887924792810111792873370714217665217195452330928281929440527655673250350915090911925568902703263317567954074677179953209255668367800916261772122409103847348062)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25963197756447100751516811624716307,921570136329438242433468261916099306944085352131808833627187746839,281811183622982011441178835392545429528,244591987919674398055266631612733233179,43486684641930401233451228752943133,13070103765463135331502226614322835946057890073998031689759,26611719851690145459447255248672801,6228326964411946942894307098279573652865583629965914606152915885660303,25962603507745049944881226211432592,32453915510861569230414072198469787,28559851265248772509883690526349469,233962301564954213651403263746077137057,30994037522091017821628415673833634,233962301564954213651349200759338047651,353584464723875827563219691251489118372,220665883688493256400344882080453662885,233962301564954213651349196348943276199,3307929335227231365466130159785,200727545634010967032489831789606672555,121319354978374359577964099074269142554329829447853,993848155982842754993451378339457099041064668012583086,5268819102129108300886286178481,75535210475469678515751717315075185519604527886080279947385017,180786691055414826935007816193742936251,5486522377953713192277177360387315661870831877,15421802053943726655018771232507157376143852108986147016138375558485864275976241912098,29856964820278696837386727805327652,579284300198148260720368032480215871863141414602268146634802174248,2608810269265688781118967317744457423132746733817864549264316566679858344934611241,26936258217225494326579274665302315,5405852754324312023911573141648756324232433429432641134636131025328429,18057427750265546340109535241815334526047239250584800150227706260832061927134866412427493421881646,265862394705648344612942549387177662767,5405852754324312023911573141648760976854986747898194439954993992079665,3724005336630466009931435383091,43893491632933786918156010427717940,29856905399157844463046439606851894,180786690887019920381739585985157634359,233962301564954213651421278145123621176,3268310416200443119517873314106,1023782637470007749238303405431001148991433017665886523,26611551483380846044780974320130365,2177973983284185192088931761632634967267647,2177973983284185192088931905767614252423488,3248500954916242623680628398402,579284300198148260720368032480215871863141414602268146636144351555,22068776980479164906611444632033604,233962301555014422905876326294680803653,289791501119667565757524826864502839623,153394307943753394890344984554276116672710654756232084927142202244801183132395646401886609055397976395,8141604117560938647612656664960098464539896412902682368333,3248480405686282557185776163150,26936278010965872715395334322428239,271180036964472463021806510518880180560,26611551483382321892399853842045268,265859879706664532434231938141869578582,25962682697221200165817739172125016,1916619174420104952083103929555010114066777,281811264772426257750606972362654226779,4605867143503707039680489300365779974415296202751072543797474870642696237993908100325551343367943305564789133,309094511735458767424284542125610094623356637445111079926329995138317415664656186557803114088215656354981171670653390,26936109651122743585088175274858959,233962301535236399153384214796618799571,65898872235249736052664634705607384341053698497125098876095488954813395215889337510333059057662302698,993848156205877428237341806108847068824440280237316589,28559851305147899529860511980493294,25962603507745049890820435007543792,29856974740725743986936139547646449,1268721549100712327449203290713694937815545,1227449572301972094692884172328930257497422302535658915835895921576811230641627964032791815017350696114682,976598161178058023112271970522024242254556244323416048445305741278863246046409932133003531391810219907579,999812545012223927210835572253728060613262038123256316,126335341643400809089190778063902809315392896060370624629630109628537630268361006873942525,271180036964453118732862966391112767999]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 33566335235143373795956763672887723817306837062897480166783368326844667728754167378007645451098383656906691158246105427607884252475974162043902153657399017679485905558117809379642033684545999553816009395455260157980215785583249237568402151831040100185506743506857262899846174814037053445036404329459867295461153614741285144738102655183152986450926809649795081475455309869097289315097888845055824309580315345927524024403067873024696536357271320313583092847467619468782014028387638638523628341751516237746197535443101068610111489752031487145724512271879631096835518001692989453947394387468424990154006686539844958262969506290331456972209876720587163409443239592232664135057809384990878503214137347717160664275020328027395260858447121968657749432298610861184118715954337612238917698465903189364075048269861324314732002870465367019235892292251663703787838936419627956668542112859156649080804307628796594642944788195661630389781776844315749168123004931114475541515384407983940947394558087633310198675123307074919911292460461706979291286496308554082251455618604755356313252735511678055384333181868454638031514805245238399167611459364330331830306497341635069739816220751095972475122150261170744252147277112551100231111534130400035374457076687739561760227286384142203700618203481686666596476224733547381982114369713978562536994826329435413009072776030057305713716329665701094553218633160503054248110386676011721990230481099763723958646208927276850918425723850790408238192728607217778509742439897658559634163759535525233712407093795712965799121280953599428040647761309236006008092187472609873750345283167259841386768373502529795358907178780868179219323804791784294161779936030276822131997925798382152629828433106827304062785360529388645656675560888154852763621824521382622188198963623824275776429547833442432242020819583645973383286941946712775278138768831096626136872510090763109780648304986546585248078515761427930049807346865746643452751063102927882405373382363344645445166502818641736741880523104767888215876702111164790785769312019650726584080240306561780083421127196500606751393571477787407022229810761600893299122013219611852720063574104310267543967076840931410662450183115353887660929357224222565536636626618789012899515257613061296834788390314901105830448942107345973742174687123191708147231783393387294862081750077119837253305742372687251729637765112133631535318991337048158359420791571181866763025098154987284639081452819352804562803070244229319207480857985657538792901664086840339107261684678216300285707566775162379625300777657887807826468659820258871801111142618368271184486087236893483915468551122599834737926223836948485678352269876291933037178605523326479997885492664104133947792225366966522982685221256293991957620469110298246786257534001294231401185521384790919244406362435825234231776481910524754660560772729076233509931792623652084355995866104595975451184419445542461641332015461836930617354445798276132451722961523688666157666924779624225113340627385635240435979643091323270331522973615926695274301445883989907590416587937598341027282230166498859711363363291138755220)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [25962752060549764136460023461878520,21905774882800077508576728863316729,212690516020800142246590349681066220283,30505942512518736718875538816244477,25962603507745049926866827702442751,4421602405372923588672865255180349637180554896725846792688532956748545,3169263123504034410500541160194,29856945013238510939116907483536131,8478221256761328352616019958955601797832793045385546213052662888847484084939208484926444554787595,233962301555014424824607958922659928845,1400961865891750084465633453931906459156453945992715024,23550953588049850164918197493755388321010621201,28559851264039846654222670534548243,11539956786120633464941440394418430261799105820277112622900310831876875359451046623485182172590157407044811829294081978365132609100552983,281811183622982011441178769421579328285,1034939119228465936664772627534578999281891238825379369232568849831193088254380951997555776286,30506001937267399695828636403505952,34400779243598298606864944455752482,86383317050105543427655255800926496277708888801446628089404195,271179793575574144163236001569347214116,26611551472500956390102677898500902,4745496987225780777079217940116668523240541618810548701288535402060583,1921983935365441812475122746504782826019625,200602340649638467309850074452056441200032125426477,23773814068625296171525812109820845224703204146,659894135049354495106393205767670125197042562793980179739384912691,659894135049354495106393205767671017672582725038894044414406466357,1069691426925276478632840239926,60127351070437464000262172141801534718965269531630965038277813906920931209826630751706641498828309732557955636023,40888090232354222197391534659215261861776706214571234506353629436464463428615721750552528572816608767615283862328,7339764534965510742219503435278507656123690128372920316204822082300245960548268863724239261125008545353407289,4991221952191677514330021320704988020236414332833402649701375896921574921580319988778266011900108968833424186,4991221952191677514330021320704988020236414332833402649701370780773814455478881370033009212349475760942193467,74375002863879166757017691741958082023805593443414608384689253280827249456863720598084389857038277436,3169272790188116745079097400125,334955235183445788241031451928291425171674777309767553076048932343516884407219994574774035172168973388544378767776574,492563259969023705090147714185638354572623051193415394907816484029089742071496322238386472537118394542269143808318271,492563259969023705090147714185638354572623050641248709117354099861248142369586258280768562808970407587407605459426112,492563259969023705090147714185638354572623051193415394908218316619869105057268747695681500807536696890018661767682881,334955235183445788241031451928291425171674777309767553076048932343516884407219994574774035172168973388548777888029506,492563259969023705090147612330358093038590668085748769388439644705120240512593082193381942647979724051806507092777795,4991221952191677514330021320704988020236414332833402649701370780684589691294984730599406439734079979432024900,7339764534965510742219503435278507656123690128372920487844322659279798096683135904558867826423790229916851013,492563259969023705090147714197574537220103111902395445578797559901259935587359347989660367273731320601798949566782279,60127351070437464000262172143258610498691174857325701100238811540128004336761504745374690643394597642947197508424,7339764534965510742219503374570104774069656662139735899609356826704584376303775865439730022083031317254085449,492563259969041624688623369795977975401391357027642572773413931252742139273457903655395095906300532555196453487745866,40888090232354222197391534659215261861776706214571234506353629442675845387272059396356631629396860717880435645259,492563259969023705090147612329860769817010411822474038740794423705369127257883742782521880387154103365506186197703500,40888090232354222197391534659215261861776706214571234506353671351236277214378380528491553622852110908385317198669,40888090232354222197391534659215261861776706214571234506353629435368158751088514913070337554301583204703646358350,33184131783868959159153752777825103,25962742157029449907472015451134800,60127351070437464000262172143258610498691174924728861388504375359739049748364096184866746270057160902471277714257,289791906470745566143690815281185594194,60127351070437464000262172141801556954665899736480555312176999175980320936678460744925817024333031459434109442899,28559851264039846546127481236921172,334955235183445788241031451928291425171674777309767553076048932343516884407219994574774035172168973388544378499341141,40888090232354222197391534659215261861776706214571234506353629442675845387272059396356631629396860717882046258006,28559851264043978941092154455792471,454392566466266553353252292231851754518322736973365938288267196725136728527103592646529342464083813618534057479609176,28559851264043388645290591843031897,45191318283739038639238790670097242,5659071313056837047311782991421086860112554588233720842124362500870380614961406680909855175734435341693495316080406666076,142244677984425215823666354387680893789,23417018429817574859929215950000493104684178270,14693167810588683072851999041303975341741946108293265885782182219881609343868702464863,993848158881901505218739533760214541955515054213405536,33103031852387927499872723498965857,291109219538546921698188740408483823468429041885307802032873415357487736006759800569148336837213576159491809204330908199990434660,291109219538546921698188740408484657899481001377509718332636105265289173778687473109660726605052413844729225702957461553260108645,137395427328017941342563295300609867774393012198246,128627042768862818833238919750180588479811298990951,19536142123488637568841849596355895190674302767654999899226105493821985331459520234539200385832221902656576302544931807147533241763863402,94535325991900229344800279711075780704658274879710106606799346334735362944622973939590612357858569478512427977050958663433948168097812814699,1073202298179179419056062973713623027082983098850644412047792435470526213559321883741786695326787606604962976318920698844785641976217519242976110,837608627240044747659129877483863979735178036282406804981034687344,5308433183386240469683058154353,5516497791230301218431796681586,669741501215052879916647627000404743658355,60127351070437464000262159708234957251242783379344895489291900675455136459146403222069210489917510076269118724980,28559851264043978941089954895534965,195846304571209691234776208689040940844425784269686,12677760970163748110652309704244770722722909933247838624631,112496354532402129203304231190930091179697918961329848215575416,357441889324419372432174355180507397840819450548366648785285741162600269680351182996630799564183106366689519744675367549722008441,1508504272357963303311556163759670881964077197917982033784156313815279372375192113313524062863282693416154673323352817741023125019514,1073202298179179419056062973713623027082983098850644412047792435470526213559321880450777580684375521849004262715736491033184131262376052718148475,1921986594145951935965295767297415696194432,2009098880077712182611919666799948358327171,492563259969041624688623369795977975386566350108558556529156914081865961365822948407050102687253362849302961945942917,3288119874385482509203531799430,1921983935365441807631302846595244159507336,33573473688068169019021650869619440373320815247764160530856679497137952949282224216970,6770976878199973007340018335459407486294548764427988801721739720182668097720606827378415046108230016720542605,6770976878199973007340018335459407486294548764427988801721744836285827073424984199840600409113566504015731599,1034939119228465936664773031937070015656130570914915612892143655398324898094235328278406732688,383165177276809993276484897764767451085621018440604566,28559851305147899529840717818272663,36186334459216355144953926714760093,18724210731922233149290854132501206857945843409616277409436496847906835037076709721399030656277406,29856964820279730287382827313306528,1137860329527738853598422910896185234893619227904728472739900905855632935905778893368855969393115851234209,1916619174420104947247400488944913374550947,13070103765463135331502226938910752933639117512372444568491,44707944967666227746315371195790795136069389073513979671116632986071661661159289847520237627868388046370873522180946401532845,30506011840787271275027462660725678,4287251065323166859057075931294486801874898385793195850933074717757201423072668239730323186673172012618971407879759829937,503645074211777571967076849824143366791480727408649216155882931813242274624300773158456354389012200455679757906975670,26936109630568790988305232090536955,1307903432148324170878085669100788572976861744579425309339044206521084365314909614643448224764,21905774932366479032794878293679101,1595471651815824086181754016966977393485680878293195774,121319355060043456867103959883122723962839407631359]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 642880660890036625370187297205517652007149510883980598365114875543985336661725738810477770575232713230795549629535479492824042717313892160679924941620428374190751623107354549760206999848742741385919602223426481635672417876364821431660986038434578671340728829305147682911221427614775297686084225074336495076342869614369522937837584725441331936710934567256879696692649606682602074710181661369163445596035394522567652876668018694098492704321504832524135594698558232870442050557426495234688390906225801501221518245858852534512113007646424044742043155537278464286786050001648171703927812045647372602117175942250395119427630230402661663487530772179882410431781764096812368154092102336247290278334729055322205078474927624963003318479209580540514549933012353089748969650269972358989283659375016218767484482732957735421493842587911259688083409711144391612258517988006638912798021220604978757833500634511416444543851289158024355232492429401086741970310301515773230038543503249843170832449354476458809996869482813581216681351372710536502159068010216074629594536704146258081632055841347277881601034212451320152530389150828441419719137786533433648753462140813926656374788635068182704476812642136800520844306727751193507693615894675478180545152411305618712490985869306116510719501505098070793391416770657529021035686290920168631885134736967869587205928874627374650036417589094476499989717314485828432817251745119640396779660501866277822795831409464099362916065209617711290514296712509357948185187631488756741218585280910362107634529501623569810584748420211878249733746282911313691293658319036738133365703540686155594607656265575060793508759596721418030338181202560491114400310654127867174440378089979306976781644127456860011521932579667985842537602427740445699043774019351895840173537536382112034079208068550254805805984766209787447542539669647067826675678849192282647078225381751073063367338218792772928024745682710940408263870219539080887170530861987719398840540456137695658712706484931878592636384807918079996655611610429461425148030731562143070322669530007767738772428178937492797688934291864812107591753921862120449261876583280290436559620944690760179928120628115642748067194310483775210482705159585777737249141070204414041525084845844828694590351739717933226214189786825359727894659202166677767860822604519029555647348828100074259742647466463158553763960454690799058197979505560181248552637900309534589277761344550197003597769135255015313997511846607204710015659609976839049009533898546204822773679953246995498996140835912909279945897265268382899502005096262428941076054575046822968035480589345838635446280711352312280304007601934966746379072330887789250241037182631035361279251077718583299267607965376984342279271538295507423311672852800047639075755297947266907894983025845583188099824086477468550540292114091888921542780473306487304511427657889287857821838232320868517677612783025433335430465617613307576910476447710364151056662566169659705387752264325630399953881461350164685612623136063009635731654314461216019902165529017433125067860857964194428944747530260242993286483028234470441547042392999280161299878159526119275439241682996478819214438695036584624955647093381677036909920450062182168393221390895435131855155603058594962432501211333691620969290588271906079208329366909050719480420919368232348248854515745)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [159656180682168477890391317028904855099714568430105613958133449438391742115431950407801865,28559851261621994870869425868545035,1480973334888853484232439091458458029136909,28559851264043978941072362707917839,87784704481557362380855968791471556000418449021057487401819159,5810251954331571626819351200530524604026363827745951322322540355132442,3149755629781211249324980416658613811209091289877784576075681958915396735049931810,69453588535387307405802577422461762456506770990966641947391282805368728826142183021395346621647133752,233962301564954213651295157563810946341,289791906777763158809924283651164085556,3032763288989582612308928919636215999601973,3031199005407313394093437559440926480554968344652764264197902128854225176061287736,273044603507032483138265212331750401538270360052657474371857991651296384209915330679283002,1340496007769675950976785572024749729811354358788694447429966608789137137400717501848661105979,454392566466266552531664863000626144554516161218336349859346638035231188596159386822937614802344709744257120065396128,233962301564917944548451068987665456606,503935376389254117158660619957613433702992144778888598935172299940976945896953,270008128769659998713156817083138493800074604152760958678555033395869177912755650737513098826181320900149883230933053393547106511907209932383055523989810913327169109931505779580415]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 23361445402063446662395941596337418462708600536483215706873131167355181195201411096951721320432753244534552606045509506072434671168342416482496433339576238824282493645861736259696286048738479306900011693803031258191325514133144081716786406486104368076149654284911149684659574937092095779602319297185873707943663300790495262757695470200896249202763112029245466238364078635768347196356960526734567702247149140161940472236735090216868825361524263759105818935671026848063660681826872567341790040877537848444258045107014144253932127901981067039717646037567963635999547188207495654623477113110951479996919686036107811021600081984782608538345098933811368491832808886504493286052033713921964600068998991378987758608672822356866933759752108542488441564011658163650527201647928635044226935274890579211365677589751314672769943325957376624099560623425664707277681712027446757000991225283952021336030031591768442735123204819111785503853786898323049110276477328332118486969164117583897508618852270142683850137867393172491328645300511591979103298482447807604275786730424963345706592069335321108846868639636037581098885761767934003889339258039455135557092275024558452765872547620896419376603291887584612455450079194704851320041496331877769143677640565080957964852580658804702565262900933943766640714606372536963506485428751042121470401071391352225112300670486584490651193818349720698310909361289437463580493556301451484173684097121511326088328694819692209143212761340047024617499883961705185655179131364197853032399203443422356726249176357675972859436245527244112210444025748446217685376667885526343830777788994476547135020369223536499511476493849709746731135890068892647693340529914383516570451639395613795371861810614831503051428996030628208762609615408644189459734915534191339879428099167535249515092034400234415656717066181974148516162247341872560676349670044110169405355330308303196562029064849764140977486312025431483489896970481364983126411703283809470535273059036536371320527263286833673274560703474097354767395625999347314490307633703875909140512484639845236383427624438160219797493747783110891281685435132961206382628398656497274381225137405210444270848490334046420495120052707238488318383869231052895932092970983642912063602970893885279573129508351522841430397426232960942419202160737859445818553557075878550453535620932958387972451346329920401201693111048113850800186977827266561397707260557662191469824218912835385246037097628335062797178012993170308758352471533480310143070663333313715558768832393401814183451027513670701546152971203654413171990824816049630647012977469011701241127989426674458702916685124302910126217502738847291882736106425102559112061638118909949361103358226749342027420895261607260370964690338911798909884530212148730066543811881256001269341359842419129146818430644111782601378581084473267293696131672838625024940600651845052576671331244477926306)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4660951427333366291456430306482889220824227928966038854617700443960458424726402792726843547652113220386266719,402582038136814802204466788,568963797281905064876813145440973790748624805062855177270792807720512499080787314861538175153915555847797,281811183622982011441178789212788629114,4660951427333366291456430306482889220824227928966038437763943532319894057192556951807236038230340817773502093,195846616803424530073866037025320843347672884649614,44045416305795738995246415851747402178613801968078514180180557770371823699238193841197369173900586841405111059340805214936720,6969725488917879891946051526122237013166875979385220009308354517474962,8478221256761328352616019958955601797832474274338963104391293821723396075932229257880161990319828,45191338093197813866350240122248917,25802931519796998573357038131422011462742279007949622540187550932105583988788637900503,126335341584103494406239610742694149450508857211606858678913248886464142007994276559036120,1034939118985543388669176252975730828466041302726717925590151005739580086554429859243560640217,4287430837427688362001049710609816291327822408512195067320462091625073979096449507848537445196701398993250888237648551643,568963797281892822268334714244806758043705114266613624300026098346735755572369625398286831918975499214561,7339764534965510742219503435278507656123622725212632001589171079561183251299150405137820083995353031305699042,69453588535387307405802577422461762456506770990966641947391282805368485348092837783149772067087425252,60127351070437464000262172141801556954665899803883715198609972216228380575855594889389602232693246969439424978674,1034939118256998089918947748895947485086971957316767837275693989532982965455510029348362100467,32534797560062344927824392198823669,29856974723799454148540271345180406,1882543289645508338881560021486540978275355991928092351135145680187801020154355448,1882543290528931871270752186278189728646815249841834299572955159248604120800665337,568963797281905064875052579525313090213394524196406910734770738425498371517095001135233101027991984644040,29171657008016348082725365636167463842199379895582553997046564596939035869968195489582700691414265385366330583154072947367914,2562385146628653972102669421788273110119108159892650768631934318902317460070674803872111697164696180157087335867914231807]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 34654964390593333917068692156598303006075993312439002748715715257507671579826719978868510567261841255086805703449955114932382115300786646970120814293551681106576792745977502621035375573406963273114880615815113316502129867287043661323424539346540288414758345999032246891100269605410558951575418137444280308002828448025371305475745836886160258958742781257689556131277620386991300975717423874453946552069050233744787467296751865824119897779407342127540636850303015870451337637165540131478169288147713353953166731919085660582453941018334073121635047872444723375519548974205291416647575667213356587326159716156216508455024788986609956806817824216132739301844030360811161120362714818572375358386131219261628139936654068256315051329897623578267090669195607853746088457300195621308061362264174328473798608652069318213744152535157691206272988805901875954133208172919635230341981932419323177313998023558336483783172666303170386965863086244083436059584212725943776462198678951726495109722544418876672761020241650739095506065694994703101802486162348717368407749653453502605030687814494007872864534879880564787739130574611850893936232377643122853552831845111437260047947209257135316503818189778035204008643022226088497623373409688965227732998691172889024714525899269754404732379671861418532780697147554323077528692416287688188886270033129695519559850256765558054577332488904883102532173545973754893687429325360587667066859512871465280858841267446100483288784318909164401520034378601426392498915295004855879864280318408595140769915287948599782119141937181872085397958739821824947434156008068827238175694030859995342088072936780940733927135668859120759758648049928448144861606757854659218019254525022174497180192856296247205063114620183535071369839397373644504475317266272951930145226865129906838085631117500061416029020141539342465625901954087842994378357363990408868733166610874200136897736205438890588479119777920025220384704009053091548441213010088552623011032335303714812739838916440081590961117126859232845152529935610409136158707360554684487397931908155972223119855172686066384053852573709706821868888955965005491726238903953556521553516546518419687652164374123726835634056494770446492635150400601798527840008021159504449783239474379871009765855385443902199254396477873345174576194350129889677214554565251337059169451874418041336727833083594516354121950165162385878299773233342214543910809219905944948483689060931705804606450231394279983896305627177057150043787009056553174560606059651168261244876206338742781262923431535575577048491091013044706849420884156058442976133792084729154247361936566842799033816083021921200076831175163035917247777837961524556356819862829819130981424416058668837735008434337410535598030534053190492572298524321440013492970814225663381855114406085836637285096948475703667349338804499942965091944975708912764194926305701667338163822289327602803120322662333831962558612)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [8018640125298571909656306420287925390599473365166731553351077032612996865604012801317911690745431703511212163,2562385146778960704120523067585432808005306065221914018259547050410392075655328037160865688223141868581909265989635252567,568963797281905064875052527646837063088918048727481769591547573983480591483885846723760957536568673935870,8444846459325246287469827914487439108791911920067599073377704626653565185816749100277718825542143]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1262752591344950898071105610418678083918795103039979199917204052540762448156958636314347920432985968251869770375182775710065599292584693879686842397596066084156405839879367552963275000538962034311977201140001069484895411447030771120165727357565717846961870505346758236312231317264599926191187770012357373361299834771594586645596583567155795079133729669529273430028101748673870844408723662431435238870942204366673646032450761026865717445269603647736832397718905125388214681569539660994831749415111080675638265000962628624116994324808024319900127707364681583221359769678271214546737527434347096376195143416462876734872103823688250895136233190765534624025826381248234165349987829345831665546469814699658040152915846733539428442283637323728051531799050297823588869744097866787096139431179037493922047098708190140288735358950958929530974948497752953209374648089363059043165323410961642246321196141941089025968475757388685686714249189254786355658476350183753166400472143018209023847023227673670536130337822488719654205381034159851204923334376509862136747650372190155283322335001957396278699212364624518829689257625709296299652542113220927768564961548208230833588712306662638743141364116692986479935087624944709714287077048049826822194022161371643660052963796448032836132654117706979284504781974771690242376683048633850244633047969205608005667887427632931087167421966632478619200775977001193287649965118961234707552934377862872573241918412385960867877840652023220234895463441975600496558779780778425667434886502431095831707097018527633564935873967575730336337531175850673666621039794450254252080003641276808928907139254892328238317615365958902777582450158583964745669209210885276227144966244924694363533455771599388630784863138111297314282686621703221180433709879312847141968523629117499720275426211272181914054290550214612742299936372245618996605287919676528039799993252435893001632135487946875366668920697629159947201104088020954280628857148312046937280880955647680877411518743300565948045236565513427481512164925004643917074345538333309316900164389701988577143089463958744000540938939698313265481637080278230314887747320066426718612575512028283023848777791619489427605676556035869037894778490111709772232873023072790618260571811660917968547375590241302308449246950556500015634504043866684042257892771637017581120624261949638671475037670727235684117012394506452228133813179016776487852784158651760195209740572524025213466558773367702987436632516801146638883578899545296816195028775853362305609459809250684701584095240695801888168021566507102491043323394178839935562110425018422590185699376813273360895904837244713388984959739869885029886170108911570758599985815262975776784712789482822284636177259305433665170086113087003433365953360949753819414893091387364546)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [69453588535388801864630435503764289927846441495053926952093209701487741084482131176332961217639457429,2562385145426145127996248375661987088412286100427643900350589991227184424015429441984794118340820423684999041561053471382,8478221256761145923560790006863017385267342960466440187939982256342638403585862681976732649628313,20991059111330529894878855692547277179616998058212926354751560183242727343603404642233976126571376374697377239888341252547227,492563259969023705090147714197574537220103111902395445579801994258636419926460009231583331520095449072217014839386781,568963797281905064875052527646837063088895010860161210720154558200476275301365965177406594728883753427622,568963797281892822268334714244806758043705114266613558442569889310734182452083975393193109957144643478183,568963797281892822268334714244806758043705114266613558442569889310732852899569636818893479366928342557352,69453588535387307405802577422461762456506971956373725395821519691251731216740198379884491487028814505,5070913132336810586925625680554,4660951427333366291456430306482889220824227928966038437763943532542917845390580615022440895455491183660343981,4660951427333366291456430306482889220824227928966038437763943532319894057192962798075761904895149356150268590,4660951427333366291456430306482889220824227928966038437763943532319894057192800538798932691531757778139980463,1137860329527738857577190994082987210782864605937069291318212681162266533848681929892723282393529590063792,568963797281892822268334714244806758043705114266613558442569889310734182452163207183222847016762169467569,126335341658218577014859711142503846813131915062859553750167515704369952597267392929833650,15421794636013009889450001909990930257074755258877754373539741780734388769041374356147,4660951427333366291456430306482889220824227928966038437763943532319894057192962827810502102240538460122358452,568963797281892822268334714244806758043705114266613624300026098346735755572379528918601114961174692209333,568963797281892822268334714244806758043703467958538175257032574763277350902098769746552309710480428081846,568963797281892822268334714244806758043703467958342015827801740989407483050610227235810057219173481816759,568963797281892822268334714244806758043705114266613624300026098346735756302595795879148138156295685513912,77713237930247927210698590416872066451027408406207453920645827853332214990459081326684142068384227183584576905914,78314464831438028517038297449650136730035583138727983807546894342044460500888421088210849011970727971560752259771,80569065710900908415812198822567900276316238385679970883425893674715381164998445193936000050420105926471409836732,79967838809710807109472491789789829997308063653159440996524827186003135654569105432409293106833605138495234482877,1408686131200933914738299115312792736304923237880211491711949450827290878347893389160955481017461716906269628951631290146705870267070,9853439018090629118944961618745412334725132088477795819675692694700065508150898033680453783723439628144976575,9706655106667264542201869081446078770514151929171025827756487008979302444081235005963972596324391584205480640,9633263150955582253830322812796411988408661849517640831796884166118920912046403492105732002624867562235732673,9780047062378946830573415350095745552619642008824410823716089851839683976116066519822213190023915606175228610,9559871195243899965458776544146745206303171769864255835837281323258539380011571978247491408925343540265984707,15421794636013009889450001909990930257074755258877754373539741780734388769041374356164,655096535529150931840798652741958287337947657446682143936348672093770466150664777419207902628941277303107221773722309,4660951427333366291456430306482889220824227928966038854617700443960442088513685360926995873027343482043343558,69453588535387307405802577422461762456506971956373725395821519691251487827828582075312126143995421383,4660951427333366291456430306482889220824227928966038437763943167167508512664851113643013542296209772035285704,1191613656427127228818423923697916120250643248158088937345602662595027882870830476880630073627339588215497,312791155447520761115533943363238531047359079990010525350529586419455762053854149451818591698556121220784563045901002,38182514092714936659611077070707828496992075194089786480452267204283438565816377223777065413970825022494526776011,15421794626965758567551722959052220247087065456312716399557408362487230714518144393932,8478221256761145923559884939265351862366549193241271007801963211999810610877272698241862030435021,4660951427333366291456430306482889220824227928966038437763946821010799376198398330864041966189159947241104078,4660951427333366291456430306482889220824227928966038437763942436193666059015774145312137367682884614200861391,2562385145426090075058454064031650046339965583277945044249330392827020369104614693762324514389755025279489603075588596432,245260739499398512666779906751748645585,11539956786120633464941440394418430261799105820277112622900310831876875359450845339384876006978988356812427317795889144818027584307700434,69453588535387307405802577422461762456506971956373725395821519691251568868331686337973720116281582291,69453588535387307405802577422461762456506971956373725395821519691251568957465787756174207303825859284,8478221256761145923559884939265351862366549193241271007801963211999790806255233785264858451780309,15421794636013009889450001909990930257074755258877754373539741780734388769041374356182,9780047062378946830573415350095745552619642008824410823716089851839683976116066519822214223185707719421174487,69453588535387307405802577422461762456506770991008546853087653119291005020012553834757639948946481880,69453588535387307405802577422461762456506971956373725395821519691251163279564362705736216390395863769,69453588535387307405802577422461762456506770991032492095913682632703016540720289457662454118477832922,2562385145426090075058454064031650046339965583277945044249330794659635096268544977424641439155886910218324943743345599195,9780047062378946830573415350095745552619642008824410823716089851839683976116066519822213190150025193176802012,8478221256761145923559884939265351862366549193238348004527301406163403250883984702997720020919005,568963797281892822268334714244806758043703468360321726179087852092235341335647145514798812819064933688030,69453588535387307405802577422461762456506770991032492095913682632702529673758118989024899591710024415,8478221256761145923559884939265351862366549193241271007801963211999711569628172514097026545328865,568963797281892822268334714244806758043703467958538175249724888127103111826128881502350179833975001948898,100622011561275309667058662332349848158108160370281010423589975196264001287184341794059394709087953635,9706655106667264542201869081446078770514151929171025827756487008979302444081235005963973629486183697451426532,15421794628776004312117739696017743694031761018048380331937206528268289768546803753701,69453588535387307405802577422461762456506770991032492096805734224032879748787726213264361438415266534,433471974654089477076861928241730638171924031302147047940390945966159345360722116406433617365636519099856854582403815,69453588535387307405802577422461762456506770991032492095913682632701799487199301090543782838398984936,69453588535387307405802577422461762456506770990966634639704646625146666432783166614381472303057838825,433471974654089477076861928241730638171924031302147046294082453729212876785431347330039483777950844802933218105991914,8478221256761145923559884939265351862366549199228312465128007016421126299937011823924796148785899,4660951427333366291456430306482889220824227928966038437763943532275292566795495705524164601685044094761542380,5406898473399912380353196300324669350408868862816176713539788956114914030515330470656262728957044571181710394166410846957,38483182627594637391303303178548135121738662151244791786505131073211964921951511532727616997111029632982013027054,56519989663296856061932483279117699683730318875739325713554561185960942820156075459798975774285867780956095619823,69453588535387307405802577422461762456506770991032492095913682632702773072576883123353029157918450416,2562385145426090075058454064031650046339965583277945044249330392827020369104525463554953029716203399290866090170470474481,636626845124591018888455423463789994137751373390544930625081747730326559199768771634832859681548046374936094607254258,568963797281892822268334714244806758043703467957998730833029388741582620710358129653850872211884203942643,184143587934321692298773945771444199458505517323972416233417518776279220260643568154163390420067100077749316874044702258022687476,69453588535387307405802577422461762456506770990966641947391282805368485407516378258501132657052721909,38182514092714936659611077070707828496992075194089790297003682109366347432514830160933445452226055013013139858166,568963797281892822268334714244806758043703467958342015827801740989407482726061963016440481309419882259191,69453588535387307405802577422461762456506971956373729050556867590633012456296420742223759774425654008,131006139914450612677742062220901248423215710308916554205052787533023219428628159234714060141769550173899351631628779803200676765559177716473,69453588535387307405802577422461762456506770990966641947391282805368809866646496209876555223108002554,38182514092714936659611077070707828496992075194089790297028202037654826244915837983816929190984884084054094357243,655096535529150931840798652741958287337947657446682140644937724827652848333601821759555992089040315382976498492351228,433472275267540072127515098095247027207063535389513306559025904262457232997389542794042739697565511053828867387138813,4660951427333366291456430306482889220824227928966038437763946820564751800467614237509859874900658651805098750,9633263150955582253830322812796411988408661849517640831796884166118920912046403492105732002750977149237306112,4660951427333366291456430306482889220824227928966038854602727724704562617600846843725115428296283307592753921,69453588535387307405802577422461762456506971956373725395821519691251487748596792045575066526469432066,568963797281905064875052527646837063088895010860112113984856789663279480433279924501155619197692367971075,4660951427333366291456430306482889220824227928966038437763946821010799376198398330864041966189159946435797764,312791155447520761115533943363238531047359079989983525906730716542554109148709251755182253580297198802489230047159045,1408686131118241389763359423146781037817273659701795974475135599594345136651714518967880371945677289487665508295506894291527494902534,568963797281892822268334714244806758043705114266613558449877575946908421528053863637395149757259475690248,568963797281892822268334714244806758043705114266613558449877575946908421771432875360900983864419382567689,568963797281892822268334714244806758043703467958342015827801740989407482644932324601833889705414902260490,69453588535387307405802577422461762456506770991008546853979704710621030576488502632270334033062372107,568963797281892822268334714244806758043705114266613558449877575946908421771442778881215230877821556597516,200602162134785855818984475857304608685577465373453,4660951427333366291456430306482889220824227928966038437763943532319894057192800538798932691531757777871545102,3551002427789667203109407395862466951693854074830353070025664595055445741686287423759537227104201463809549629871364350735,91052789640349632680358021223729944934623510035204306628345663976976385330773752295593309427713811216,660021786303700241742333532754476239063582624855490321478431187943397601992373771885325472156060116138599462178235153,5376637732641081420318165997527759055006567623056459250510321993453591760160912334129871992595725873434237415709617529618,102285091604,44217831929270890320183774146863894,44284745763431393700155232417858755028323701082967471766686890179611599665,285799435537612702230394084892914164530,362782404262427674994690818744341206554105030150446348017178834488454974546746,568963797281892826247527719207360261287150365947023473976381838787925404852865501353959635067591517643579,26471835570032491227523968288592500217482656532396290684186914003663453837489278985024,14552446621329456912163972304903274717845142686802103461373006732748557410352560374418812952486722,109644420801009212987688254911582652291292195119357518734831457435830472134755052417482849942836978644,60277657795739364028557679714520689504247381127105114830893301819775329622503608448761681156132636725518102799359]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 82246479815794495138394523825372273951401145106687650339739078059144250778124909193817924218981326046267206626629667926713336819765969823933906065530509702412906207087924531165695089851134815515997592945602489224169151085332125381546753723088478672327550277691554701665363375630371095546248990826779381906657229274961831768012765252995853211627396428046572119352196520219244503787397133177288859364816357600299435668769640825104069531243691689909469279142808542972357042054500665378136635845227596476655343967513513202093997891399807815633972130994017368484284367208306999266555408651681830838430804893410489514125143639656216880506140579204164832072824170639000567589155373757928982635495248459183512616432032327376404068564440349864941095578143193951083873019892633063233408189181573897001223202198308633404545154770139720671996667984054303578978624115530317073696603821667781991648895423967622388659924649152075263615410628418994269033911749682304308068700978577351520603185286057072406833950176833162414142227110116366214205656641450762212626015996575910193158484249669755717967322566527648080090454837366562392465846272069726441437204012059915722351342229557047313370649204078052427039676861079190237789968597327619755851283213954180571213686993511583430701561075118516465190187875897377464264290330522208751547028074068047353862967870027030222775530764251314839598910482329060453269571861264861025788232124418741892352524661208530942917558584795133229952074573110628885420364087365375479796732365322517133710267607693538134315740454484561480003503629664811046083245651115586209610978509240560678038464396238581957473491019301496523353046968046351289377915334946606909516857332119984016149820318194669899611462440951650874681812211433842360628225420594984222967760791201461361877776074268858958047954618017762463697812550595927517504328090813262839903788056198679806489711085469082820179876495692425177816472689735245234471951555990551076574330266532891601864249104762992022851301166700650148341607677055354907009716163244414645100920688859553413251647096933403987649640438517088067463801514236397189865616739453961574935443809117834189427119892749375031851081685948909374762212515040669558750652051448149055254275935224905665193148622853278786484038582357161625066080932694167730177059715233006642860214175042348687425222222883884588593622039687387918544945609114941136893592750990432028661929054940361194789153786586421232013983265238036724917338010484538627226597049191466365723233527694611678828417901797361619521948102638459650677275660826218955141353239906758640572779221222851209519413993569524364173451497579306050962263042364851328731942938660267446787258137140737337637216771401993935237691413328468146916105236818219537210118343716514899550844490403353711088043575686959282779963999811200338977088417842753793345320796078630838619632195415273976604363519907333098908914964572221973615866567225394025069561557926029803875234220920994602697671440218189809701440859468858253485921587611698139453025286724335087104661147765550952402969868897733982407439036630875340049590881244322790335619559906146948977439740567402241972048523958866171753548843350776358955982906250236641907797164014639830329526430129521922065266816667217735344027456609064411436785062391238839397432829283000)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5040534709200931849083262166487803765226316847,4660951427333366291456430306482889220824227928966038658458271213661940556565049998937696868055710112415851571,40242836246231324289216501672092753,52914059406016781869734122099820634542471195227312871862070612027491806248221600015873960422113140223735526171731,69453588535387307405802577422461762456506770991032492096805734224032879778498287156185565421509911637,43244315818292582022937685602608215,568963797281905064875052527646837063088895010860112113984856789619720678362173047576411151936400084018265,44997404164303305083321460570770432514618328326669479685760090,77465162623701252773719609223817031895139358483548,38182514092714936659611077070707828496992075194089786882162225416764661341285610689262946703239610828033410311262,1633829188361841947399441751155700185002765807476589267521570833496168044566637987539070329951,23594858167529844208449983543747379276386772065,699386244425063440118112466149047429792168385814099961134773085285,38182514092714936659611077070707828496992075194089790297028202037654826234024143137120144758724253013432296645757,4660951427333266000022197979093456961894018812807755580859087684339591920210278959072955511411342334761215402,233962301555014425119827921705714099628,1112347978420213509314719654922899375773589898698109587358718878461446431827223790756120602038,8478221256761145923559884939265351862366549193233231767542071121233694213175610858653121148724664,312791155447520761116301604446982277676062301239135382022588950305658891028791602103904056105334526577050730264372703,238297292897618857524914847805488803041248428952406334622283680552058877344409969834625415386726236852560297080818785254086125028,4660951427333366291467869348041412887719797190053901483995115743380292140428376765185139745017644406070683131,238297292897618857524914899322352070092951784266234968256861318188633744266835901062902200989263218344275080076797091131343087103]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3849588235752331355178406853714070969015354697744527842596608790720186644107162617713133844260038392386301448922735955650578191121401459143524396466024237630274881687303836321632803218141366096243090796454087711185595605305857025281763869555011966773152777426962632643387451896878497867859112574169982445224577332759932476459923475713402492691068847983100884287243328797410778294670926091679926562539624746080531871883696766116577947093628049659049667948285840037047561106866543871752938346690462566551978881739672821847872699651418100432292359578919989638107178166641803181350242431434273887394404048883435963475535266087553996337272985867679024781951616126723030855869878696437491958694154722749250911575878014976904785882458328699543620302921623332304176104159790334589644976509483392340163514441883845457771089791989085034321489811296606123461753247849112076271825306026822517378506082711613353514935207631271345921930800839572521223813911651878398466315261756049092677391880348213997461877500826034828431461435196114965204384362061885386328384070210255432457545065552012736931160494348393933495506705987456723456344016420418121864329793754176040382864138039629918159084734629950492070653617461293335485462471538217145747522981743091337636982515656679695567787432742552385590464262800628047775521716660959811065518554610935600367308056927195897755117240119372915901221195364298331630474194158984144000852126261499431582077100171004141436434742978492439650911174145287154986415040829438193093248162523046376619759055364060581951337179944191765291699445115733209762054140331528530687897480267473420000446632106388882890934183637898842396587408892417123981707961619597935959824508104383747467499015562562498673741695835004595784815648714167195589491604012998226405537114937284106242325668095186882710532852593908854514241344368349060998893527324574337723360448223641776319941108273500861325612056933450919966376612149462165196951773076801241318380654140050143420233817295680181143360914717448994342049929602758909568021403964430215213792382865566676573420668892234683055102356942721846604667818334796911258959472704706115485534350559494705406054439368626960734712798885294099991332418125319054493870046074910018386000107730824272538098440875094252125364286167383741480295422710292719538030067980196575340814706339928979667533715881254717649939634790693176207422500332954435746500921474429862514190502426726457228116863345250696964719481659330516067953305810039252438823027834690867379752771236902629645792187146796240946196647725587184409450079017549472106962649782844169640855402736545863191427301341122008423389691575798100458946156766441476323128811231617268947573532167067718856646958119443790510535747743629467632747604259468279800421228221652422388064830929738380575375402760545429043780266157589789767577781469645663928418236037792557658099421898192387034875718093373187225818682404606751279038)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8478221256761328352636827454323790468988230913211789242442809585644666961810221146803112952047221,69453588535387307891543911036054719395404097405642513913132548680166675357460599498142123946800162422,38182514092714936659611077070707828496993510811256398488438407428249349493704377752772005647190441688040850171511,38182514092714936659712933843182009126310312597311558462816476018219927781189595708144351056949032186293929485944,4660951427333366291468863994506818147796279577976348171165035696380166892654599035947140178230934940420253305,38182514092714936659712933843182009126310312597311558864649066797582913553615053003172621475251379935811888850554,4660951427333366291456430306482889220824403175202197081108204031768719420617966736456408934555185235359803003,38182514092714936659611077070707828496993510811256398488438407428249349493704377752772005647190441692439970424444,38182514092714936659611078562920475093927204930686039085977152048718368877949550703614461918278541723657213945469,568963797281905064875052527646837063088916403222924448377466178645512926441788239046068166446485489165950,35534320707622039927461657899202102585248400036611612029175255243657031304324942947868155937290867718625192517716909054076543,568963797281905064876570311829445574682163034420720244537796262092757065117477900179891172606348378613376,38182514092714936659712945779364656606371021577362229443892348188413443644215346982039087669875091716099687949953,2384782972571265371701130003696911609379243639763632984401655814287525738357307004680732591749554406825359028936781297488444025579138,312791155447520761116368354042849695526324294155020912907572128952908334494829754262755402618982941949364094273431171,38182514092714936659611077070707872962966023267368867358114099506050826919919593173933530329517346243412056188548,35534320707622039927461657900036533637207892238527911791865163045094803231997483460257923776128552956041691144270262323750534,568963797281905064876509603426563520648696801236303649072540666431172820624479615670652130629120279291527,38182514110634535135368544182802837894616146824489424060263699670617129742771012716767720239087045113603608913544,4660951427333366291456430306482889220824403175202197081108210243150678076955612540559465514807135500511585929,568963797281905064875052527646837063088916403222924448377466267870277110338427672648840781842266999334539,4660951427333366291456430306482889220824403175202197081108202935464041893411129254265390419529622323722299021,20991059111330529894878855692547277179617787297096788502859126089524039176241624165090014714081219719431771138996316254873230,4660951427333366291468865451582597873701672675872698397726488514498705430120032196051911407082104853742331535,43633043108258206937924381465873023397937761460213476437842439166751352131831064803970904300266577083754184166357372034459280,15991860620634469833474887132959246536817927208780699182905326887587564119698890791235173185794152104290750269095482197004394651873027729,8478221256761328352616019958955601797832793045385546213052662888847484084939208484941838254450323,8478221256761328352616019958955601797832474274338962122962485162091739099729491540700615464298132,38182514092714936659611077070707828496993510811256398488438407428249349493704377752772005647190441688040581736085,4660951427333366291468366671270408361154124195728804050171246976999584715655996245565980596455910167808157334,4660951427333366291468863994529053848426551830726508724008690660904209879115564302254365575257837380697171607,4660951427333366291456430306482889220824403175202197081108210243150678076955612540559465514807135502122198680,4660951427333366291456430427929350425310127291906799185251804230585416212427069398516131267431278651583342233,38182514110634535135368544182802823069609227740473179803246528794439222107815764371774501191917339220112067110554,38182514092714936659712945779364656606371021577362230448326705564897782744876588905003334034003562134164960552603,523346077309956891974740714269346533431994431859520977897103847361517327686975522455444060734206113834143070384400028,38182514092714936659611077070707828496992075194089785877776883951248810752287033044454950911801225944599879591581,568963797281905064876570311829445574614759874132405628886793523030047815999019313760714042950834330904222,6073753298938991267810328783287573056292392986328468527756146287390416608357075069981063208324062083704530591,636626845124591018888455423463789994137751373501026795358074184236318294570045142684767446747341988499129515359970977,299836184763583539072083619,6699930194347542734055589865825698596567016361714588613729104317294244,49906493750205741692195705918558926614640396831500052711059324995538072848504354607034110764968765220751205836454,1113222590450904079954454616019939267988917610709293601579896960016888040899910738906989080474853738391211,74707103424297420679000067189346502575126312473190710892167720525546180845751921261719926157416341857811856205487,38182514092714936659611077070707828496993510811256398488438407428249349493703713138774113189253989795505557841585,20991059111330529894910214853134728645078084048858146763573783560469131261263031832914388060104774303199774722282223952832178,5013508843535238349259587848534806402138646403750225054594283040565705616859006552729786291278174043759423097491725330105,54886043846486184885748345435815670352909594137633604709492029689097365210,3683332814986300913950290820320963170548247676750131889977444045719261957092550447,233962301564917944548451073385712035641,670513571998710104034163853632656226759287317595269015,135891429498401377129994316880524660399683475911044753466036866706658022490219394279492256693405984694,1113222590450936677008656643170255738269943630152621919872355941864314114447533110823273976920792656619476,9119519460974073258054915220850735007907378218207667395183724568632201543399542745657411760560958638731143164,135897304167564607262075917711602914433863805472384718450218440965427622608019152021718560924039915519]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2878149882795199722121766325066373113117697022960892000325934501899741465167265685993417041582947676972106238583113883903717663577811456378885593705946118072956760375304697710869856233201484810201197859212947822349358539207822078414751882964791748452804633346931625050547770444294424710718244916932215520404205820763414635224724752631808600335286340531004537160127101318229944028089226015916615007769717540002061985113078909207764309599340818033818312251139397459080251791326061778688917412318561580500801804514297520073839103803516028223363082070136465081593356042633260793264264382557618155621814928150472126255868868084256491934599478461150936801523822415213373503969122582662944051667948129436379268670879020740300568216526556261300710999444537355986254619236354414725723354918219255344042980074192555741663627613562515028538521665812352239672220709928371130162566744517696429534500608480616867893184841122376930216357173835858113923109896067720499657556262429435295169164536344576696363520332373461654443941743242334827442994011987459823630277976210101525973961667981698870790474354028991756379183724346998882333479422986920931107330511295837985886473651644408887933735924629881551704330223909980892733680739961878050170218795944522427136852806043790961459992907011148742814603946753501891794848450698454461856626026851521471571486417494139188712219983548294161993014349381197232737223929158661839552739629511411058828880218586068238326730993981349989828050824559053225743129567441660309027797185026541359909407382275217054388862392691035672297827287518895042143739525230655758751663746982485174558880496764827311685272359641808278975690018367154291037420812593718111493324395393994259278161628207391022441267480262013451067304661011912239622629602181383594107799229362564598620147931328606030915692898856215059476520727482125058972721826722991795586450793076300430659937546268931108174362586540800074065185079487701012768610018413819971125767355291703463076359070685022209441184380244132173187996045046783203438419976692763911813188645726829879643402761759275285577664485888030929596620144638081345694758984868590015060532485664062496899938471334636849311999486180347242907117858057714120405946612608181693016477606463563601245975052943628325846265162121237556528914635907388380261080977200452653607250452098617433438825877319577378655288874360348280489258938603981089270800481023538139987665786965293266588326696676950344186246730571906555133521428252142740423281595416616157954694154265558714666177994553752266239403688622419227770604073599054777886192207014824504079977843706559749006783930780048718411040410458868311728503578892444724622952265088082375026330590922160649360461241299362322747904070619957833494449963030890755208869318097850376827742429864424096751687409953850912572209336352466870681218329485733514457082322616994623738982394022950327894017623047172134596015984691457646686338225371289851933157372836253758559103954841149240452421856685429163173721182454358244967894275367240705528191247545244584806825790546947274146727961)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [38182514092714936659712933843121300723427706397156243003137797051854946637198416498296260420957738125463384074262,5709606070470958778609252674142918364102764675,16588309264941574356688759384721824087446714278383198479189444127525376302877029042765949585959144,670513572756935440783799372440921282776309748688071027,1113222590450904081448913443878020570516385655754900735533051150281393414374398439492668246095214556588411,16588309264941574356688761372559578281295258226551810607949467921604035662224127017597216447637887,9119519460974306881636969070390996963406490512970202090519765447442897302338394174957074798785616416564423127,2756205634712491396747641563649595238273722909593920156844444996584216495906303270147233561005939307572131474376303483432186740320767]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1533427604257429065512672668831982312875334593317072388695467023155787703865975270510776123475200730054060700828050465593697951485162447787328010352467323351061742364272273887659175874720995955894125020139823180361285963609698104935091133511933178833252857889436202906466672342348729702882075512125663973987795179831252165617235190329610308472092934398520226868360818818600257541848784914419151936307071526965064233662827465860372788959845193517665006685310686225801740633828068575779329018322136014910913839070447825232605386795869222215337110440956150901881837894342933753609442142341675268377808014033826092008964913378783594031200268959382341559426373742847680887340895609513373776667039935062879445148191960529179322625071251562914588533124851179588324936583841707811008779783201292583830126912098141215698259766106394325687893753104412247396433449727516812010529520335108336971278161984912376259281702676927634024085104173581644108428022212435695374320349845620762344564582966168887182209840927565167506642396715006624043595964508217250614322278289341548987341669259918016260158141183453202015608101865222926821667539293315804455955372167592085011390732313625766543220454559875154964087037674566866834386957276966799488779202866403505686743910492597417957653651527348548855392321831517010258192528202384550065430429281768687980766007003951729685191761756042506004846290850752676742806663558445274415275965452512814184753525825450664951823787954180428133257924920896626322051169944847236880135646110359480013286323733286466055712839255095476705419575424384180850626396312994016376571191126432733819169795035574757382943220363993876616559176984634308031706563371025219681879803492306593695459133181793685473763605027780338265754253374263199996502203374267290150023771158166545258912400544501542307966426924189990166022337200815450872132186255394752369754987672465553710060630992485496755647168876307932100708536737704229103609101242979478489471723412444314851711732123325508476159726918674335393056823368394017709683890891391500040268493902048217386644947419948652685365418456013146753411786841356999691742019353898190910114648192701379033023500042009522027853625046239946657292007808848148786325975943394127766545776046267288858593072126515889525025214134174052312903148261103857828930204681567891837870329171395654802177152289328670569935613990702601010558190405049855548896695724646584345303537261037177969616319770852218694958634436878256190538701587451198036459052919739717925062777119233959391199557440085763937915980120364854999750523467300532736400623387085125879700439894471608357730291855826497623122592519850301678717938060132428219649486317866556131204614712552197497728954046495712932430620118147295694562201237922099431634520198342997136456250237552447889372452512136270099693308292)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2024940095818063275962983323330300791924647739060449027643709799772209254121198635126282627628,312791155447527481444854538044676158253452893118608874554515379788474661134690516334392862170743079530661038832855597,568963797281892822268334714244806758043705114266613558449877575946908422095951429019327638570189887482414,128983095350493317943826121997978807315475684502065,4660951427333366291456430306482889220824403175202197081108210243150678076955531410921050908125439711506442803,4660951427333366291456430306482889220824403175202197081108210243284504331536570406463052547590052227814894134,18173989835920129835635436270299707,1219687656184691652853629874915757802433084,4660951427333366291456430306482889220824227928966038854602733936443365868874667223181997037395607735693847117,951960969014134773848520798969327750245185154351408382312972591881468258931886452003363523867654593030781,951960969014134773848520798995562999796373022167644911108081956933529006925468164650835795887910033664638,43962784309696957920377426438243305798635251382707979027769979962976513393705119321019970810044091834847332310409194227477189,951960969014134773848520798969327750245185154351408382313339037737467525240792907252085092024099128060819,951960969014134773848520798969327750245185154351408382312972591881462941695305516011821082143113810652101,2356941198758932650342551454569521694699763501296894921103143090087524023203622545450216522897321236223721704776006453391480957545467,9991414494101725126907881071909871288051674111]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 946538474549665519542575604868614727761679855080723586132479017791158107447319752446621152348055615204540708905893927268630197508703282050270584374391419391684311442086345251402764844274565817460833221084459259551842148483617825610100707071281734468214644899448873579666896331345033057547613893467679637181735269898911180660307023988547801829590018467821573806118406376841037190925361128116420766332617873415513026415379073414329797555453127345769188139861384791527963721422439497323701576102235274028518463658923351601740789045190393976480188700929531087717990905142430762538127698431197142159887077946276145180271406501993155873053354331560513384262258052794010037628621414579049738722952499008674649144136104475059797221302102168651871344435722581972759264971490795882445674668479630680232439916771774441248970269043448516095358092439278071360303245828489504782202583952767672820521744117101409159350942592881446742422707787013133421085779955804171527507275582434135634621225751096609473128963855897123785340401276124616656798959265530626888328702462615276180613223053412798097581209360556252443490676847760959695914733566170654493217286262751184843721443843360817019352140545525018089163733154359382299591491435847962699284367214388024985746876801343592639847460379903907909936447776484310069748973610295343215288577245811224547095820579343616832375972779639571344862428719144588082957620303907050535387847424576939072082022095790339139833273342342573229280537348910294875577625325510942779130650422183102764871078658335825944976662834250034730668079307478369981002643042242150720190593591733517162385721656391212722436626705712286428448081941304373728876442329354763389269963140084608818669214813148405035727980520426758024350716968484609876454491502673164870697327106905172009179877375178438754762061472399008131030472667173576312163994453554216435562951005188595610388220348337745480680716438522462178814689129578544893299632884503188498707808232825639883764855321013734194183101444746422524772731339636407418322990584176426605608563743290855520927556649058820222336951940988382081686672497394332326463616786957981346662691836380424305259091165869161521561023165140209059041681415521270733051298770781451525390291995104460305722792818860982588785136162754167046262145519702855014441764579296345122224251910618956105524279635857922149535946680658357316721064969471354636021395933034830148265460462566198749245012832102980955771603772935079175723068243322910327608669395382158726880585920365132985750300374624925502602799048202989171884523321877326693105438522942443263952161455623670313018444106601213594829655382641135049089599350335270859512313467791300422245496370325433986531797594408632024219745844004100847549940252588901703330418105876261244242986097613536930515034095123487334533066190446135933)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [14185323849531036225684297069450136277752893482914691899910160776564030724396980470865427005811768,38483182627596004523167354999298166543613869381281933549077698714917885807363273067097259348937883957665732865081,568963797281905064875052542471844534272211988653985959072569479894977149045205452409724886983064202357818,367550689291269701597603572995133189179,69453588535387307405802577422461762456506770990966641947391282805368809866646496209786478832514083900,568963797281905064875052527646837615255598904484097365294352451587615482983548858916815797494477641329725,281811183563557262187635827373723888704,19262901058287587892454664188097111647225098045199677342294505224425701694993572137359784219904660060352559475509980040840483152070814794,4660951427333366291468865451582599683394900094892850273897672921271995523426207110079265385212551268642434123,1952184223527710455709421965259027904871397263764830927890501190819212806298262699260057072729658441165238195250889717624225354853452,529502640778161448950134969889862613343653612593703929024615676998580388122232142205567880165987245990470811593583764,8478221256761328352616020732005135569175996204974759244703202752683233318785913366361069343321352,35534320707622039927461657900036505114725516217983206962798084696949032068618243281133131612436788599599934289754872810155275,4716002118273369611939752694610282272244839291741499735356887596476776841468875991858211519784057334399086001,4660951431434928684277218256416947954496913502320598650101298615132886247554568884937860040554037662976159221,233962301564954213651421258353375751673,2262736767695482544273510889110804269746313912658668859772209073812264106065825677543097850602438988403396097012846257875110185774591]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 19864740595125667441426547548919381939172231368693412686992184138334415876147069021392410837999940251206968740058935312609291052121989546006104418956197936780579534035129939823379040172160991174616542668053824123552587478139995779922238378916635908821690948604632263013010924394444164565466659037689147969911575149816067540155473776629924345191060296206521573115343776189253148253100693195368274348801460318665275808627482171984077791663473327855265965137415879491114497038197349483759887795454741531814505298320562534427148193770847743378157640719389611742129053939159639754375871510862096709521845230948197413199081965290968480130480278606331481492023211570945202830292356858195718837747698261760430428774989704134543376924909484522173875652544653188619377356949217804491874757267305595523403175690234396249328707965039287451104894971028849568693427117421611378731509978431725600550374864843899518629968255197523671075017130893549046385920882913433477834381347201056867804313799523326184887544800005788663199613107938871508106962442093003774858174526256934504395208635606679553750446377770240603376981393661810128134077989144320111261080061130434724930785793186541998182799320802276301406200199636421074090659593893056765392976092491836768906081507359230413086852472881202455673480638394364410033216654995921894901297182608989447142902181122308746633615437548824647771892655104501640815132985667508532485968619434696603285970068179373524668435004633066354140866639218867469386788372963113886713125758389990731043418720262315773828716759026914198856062558105065159906299506549982346329957796910332348317495195256362691317048940398370988254808803402234364069037511093081133124189655080550764738712634179733028018529928367898185907961834689745048810648566287165330329973002623198446925664063163297668783516791122480125014892839196708843684843014005893556310696163576058427944741913740067028477038183073888578986024414268631219769900150101352073732221282122230466119821653688003978651167611644509766756300162224706277021273661136121338857383111001173240151796163702533436740258240363438367398059295132056068316229024515819873581462428076915781890153192074501963347167817313871168241203748515902548666630413559664056626812909914260389686595137130082871242830760705783651009377948865087831567707124800704677444249991774388870671016971437115695187091207022533218401912829995746760331799057347178745866496739187005067950653066238162578200752115610976852596070107042986955938138906482544457958390775716547086181159259105980173171273776001641212134717210376081615782130963312661905954575660311176250252047420058223482625458044233807075462113617324740900229622459020767227444341235051454457801188115538910651409765725850740176920596620251560489268379547643662552473142609649345665951015148479216235450344416098978964646397516706869701065546796681197370347787164118)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [33103021987555305858137285286702623,233962301555014424234168026778808659491,2562385145426145127996248375661987088412286100427312576058046649339992673991853295567784871202122429744212471203359731310,16815981592607338740594136625472850876507270989,3496051482825508956677266288463,28559851264039846780327855999463254,8478221260740278516580777311881352964577395835245358944973616083786611801681314921712830631751511,568963797548927890291341322324414490002124903866005258912496920307028085510717112712977601262721276424025,916125053139257309425399702744229931509289983012784057557113149649596839698805074810453084050624287453018,568963797548927890291341129644568968623468681588468567662386145614756951929532579767866939390786042703709,100895417901880646552853114509607254505616545141665372182139300508636974789358575264585399162447703902,137331726460513985881422330996798528937070178092833371746626964461605378087868309199196028002300646672355801446678275792524062779871391231846,3644632099623214617723770679144,34400779250851853524535127854821225,568963797281905064876570311829445574614759874132405628886793523138940832518946375669541063200873031774058,976598161178058024604909687093203504070214938141749512086418503740729117638171058304263700958474724814699,65538393181148375757319537923481131792410715578521401193391957947281857457747459984325017342853993246503592898412,65538393181152750826177333976349321097405829750945482794074751649725747887176073680923890622357889179896340655981,8000292136371018525524847065140669951915486703942002596691447078726901278443833175374014285295844466440122222,285799435537611493009426565084386635631,34059140911124601286759744270944537864200367463558350477969286273020907700097962487664,46278316022432174433927853372290083591405169045556989038840212894040029527816820329049410751092492809747274363143069850775409,904031575804392245143645056591249485087679647024525171,171958756330819163057036161905997597657841742954604756466948267651953977231095410222829536211546036608191614509584282481451970420,722423308227560324708282034704849444386386525688056214546632060791,171958756240019700898847585833347294655428913537816891415421826122356584063929994991196334466025059771722962227402465711682072441,312791155447520761115533943363238531047359079989983562112652429301924876025090507499043624868034650012425443044601724,568963797281892822268334714244806758043705114266613558442569889310732852250502812895287468965756928110464,18198758464010560716127966094166574208167718785,568963797281905064876995389229766030732962062815302336156530135202986162751498356772850051277610377392008,568963797281905064875052527646837504827657356839707295118057813231932032644976440471072258466060515258249,568963797548952337707178990985221615116451639564848875253937276373238375128549108745849140586145145532298,4595523601084369654546985955212,568963797482178295418812986022803390779325769289926603231947255784812609251971849821945465053782841864077,568963797482178295418812882264045177172349342002857552243778076453869631286023301402367570213000471228302,568963797482178297408288064257768681139627727151940061108655584482690256317784535953287969332386628480911,568963797482186446546839875021687039233145860958225947183142549822388235760509907264806016704278113136528,5648984399470725219413189073133730980315845755582494195955597256598182089067017470596981596148017116521877074703573692305,11062487351322253089309488979098307658351161234,38839600551574485376023614643180296964001798277298164682305978920896562158891124299368871634842478052613590019888511220559763,4660951427333366291456430306482893744173866233763056306488852865016939079314774264679984673493689652593405844,38182514110634535135368532246438035554992247482496405318078577318712253619186120928002096568994670801997820702614,4660951427333366291468863994521643154715296191059111572107352013425201179327335922777104727994016601898856343,38483182627596004523167354999297988679727574376447472631995852021521607951444170716154860337668478458819273404312,529502640778161448950134969877926369987770669830623008961165740314311381963651055507875463260046421565213963756613529,529502640778161448950134969881408118324687239676995027644023210470590413732612034207518805270643929475209713856655258,4337685633254698589799505673244050873599824034398721918221964474046498978551395659642287139398617651481033973629183963036,1219657082399335387941845049010620176150432,19311102254584505124714181668843427,69453588535387307405802577422461762456506770991032492096805734224032879689366604327566123636688531364,35569520300631867633575,140912203941381378031011586011664854954,1807739457644716096147189714841412342034347,8587833173948599446988330359536568608230678501439210576854162122535105772435182553469421222593401620201385904,1952185577370334538138552618781578755986486832337621638738438837946632966056118991897552256371035787845073908346457277071447241633715,29856964820279139505201301306126261,4660951431434661661451801967814957460259766576057078080407328071278090783651615388993793647814578530559307703,18418250380649432011517205115318202,20991059111330529894878855692547277179616998058212928232188352522168425410868533654590884003363002693826481084664308341780412,171958756240019700898847585833347294655428913537816891417851564390344472823720785950740502859190847914089299740474585908659728325,4337685633254551792448792501831498502047426216055577648826834217802319862659645635609349164236786847634627850172582965190,36602664190497865641928,8000292136370651337563420156667530342790678594636120405425709225419924175077278520225022060821163660017774537,38182514092714936659733304202763199127609806759648235641687002568887239691163931870628335744484235135815803580363,312791155447520761116635474648974905597156665322960639725319978206123086286384321364800738005646017371902361789902798,568963797281905064875052542471844534272211986845886408163275763980982351077090026983769844746495578976209,38182514126312748330613161720400869572769887490250751278280501511841249498206380249062237174226875882625602531284,14185323849530550513994359965281077958518671690731964068337642225086047658732817947785403020980181,19310735824332876508031026382450646,38182514110634535135368532246559482011672831576880277331243584714447587324151490793532837363507128263443224834008,3551002416366300996213652916156257387904401664428624220407735067225917844450072456787069363581326609159088927215190126554,2384667895700302208026759450249075332342669356054246959299537087619409328828968266404870080496927041877810164056300305361007022288860,379111469063787780276452899508631345297542069389920827022780644641951323088314371516036782444702128362641913811837090924182220765,291121297052627109116717113934910173150,291121296498029971516866750780102520799,291121297052634362819298826292182233056,207379932694181875549610112120989167586,291121297082375147793082034157992652771,751371884492656922194650358681066602851423615590871012,38182514092714936659611077070707865552272311998245937426151113399725465060344587212423126935247517188240519049190,1306827860448346188870481253582537776443368,281705396882656462361800682,61480992308307888401933364133779607657335641689077945196239086080253913023941388668712286031964030181544390045689,921570538113046039921400946534959686607213923141083505703574679547,87986013161669904462960748023534154223814420970790928029593599]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 787876296277586519840996772018907965000453651376570233612301283163957808320988964667771347261650443885578544992145420008471325416817393894205572830480909196150413368906322103052934149603938664391218455985795032849921373549770847842823847699399399244906888862719912278442581106895937109000513798122561687223393302968107855975285694669714820714983447700013046914395369816168593969099989062544523662075799881384900203653090985913342087999081592672740929144965208423114800190881096412396796522272584615578110203521323098725240430723758640263310630194474051365240774131129459783554486653688239490697861579783256834844628497435563052047294171233790263239372670049938130897879478967438041288217001161280165986803951754183200652187781134552905044808141925441316965851017098018173825004510434278584759365654224115713243458569007697318593337019594404386352885873845356981450107452792128862218830818341387499169308158063081217017713154098126039647697411917132919645274183682461787295132597386350570937614934553067755807415741377679294556501087131517470280844819515429216773504226030346310933873372545362454317381342183400503199381469214507894221852943103162640543269629434476394684865048830746588919383886895064369629851232367707621688722693700331112480538012035987058170553465171577681016122190086492663967079829499906384516492607737617061603911435009152808773832336243409449462577600304448510406115923114620040283432666879419664240830203041950339324246667445073704829023786041999186115063156220417584676765868563440006846373110714242415406167653699406819290224462514979985517661033893906234416860401092959822903295443565586129406925462011056016187585045050297931379151783179234544475368067875635555404175721771111730735612806412994935620611666310794698263739572439548064902086974844357780015158853558940714471135873522472441598486162795097997155028982276602587617491862727462271630974229788676441504968385175436800727153630062261213848261099032090957068817372739792454218371164727159447029532360884072404970606147872550068908717440484226579309029278483954309091086762580999990922000168138024587324989698418668086237662968243664954604633649305433954393142343664901063467022606393117231311798684222789815890610751108088827734975612033447242443863766047879683182054723677826297409985990348187962508089569937541413495974335117070992586496334323131178571541801537716219401558488327238737342888494270744259817421025113091478222600923298861535604168328107875693377016125738999557387923504348249295945195026674551723463790621996435653947033556429716156330439060566791593574709214136934299076905675203121518052732598880912593392330701327384610077942132014486908256955361525123211728243288482602531683077068465082780827310281870959751199866819497182086479247796016962010085399225985711294717765579710810532725187216643529606338264436013241587968372884059558848003293058037258491621112538253985110138662310958962178167716901775537644659506399784852432694804443205270801971956952192624796977475548377787734685448437460142984647441587075413096988213093344386697652491375178349011786928884672632962020887467719251170386954646761068261845007522368156450090687602565797569569469330928426194168450732134559767030007880)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [312388295710432649036156140141184495624,208419097648800132337405291332360575393690407525054961238006811765218203294343273807031939450823962790981189165983194617918582468763912876043,312791155741122182595521528165299697874987316875580860251186264997253889867870793620568698537579848569600155555311633,43567527025056073283410555539173401,2562385147680947846536059111601634978545371738178230713203690160953263887288122746783029930460262438355280480618038800414,163016480751791288602106145655974124476598798575778223746388904034512567582827547103048589647125587742337512220196999330520045774542670508071,20991059121181933339465061614142663685756744183011747023789683627210843769489598333568254463944254812177406665127963570319418,69453588535387307405802577422461762456506770991032492095913682632702286294746395483262854423887589435,69453588535387307405802577422461762456506770990966641947391282805368241959177593963014592916046852164,148883840111212770781548192535361794123,233962301416365139686613460215491244109,20991059127338496807651698991094679243042148164133304636612802345742158774902098013501093182199008110018034516535947215089744,46900359244255235160497170754668575219599523168897403277068932004698952051070398305730669954570990724234673762387,238303903487589665300116286472360687986631693400588578947563334710282344489272337878119171920292454570931873577448398080010465399,568963797815926269781454889936709013507015291719224934513239864716268595492809733910526143243763618787530,164843744809091174352201835802027634892,1350389315782464351971843086915873174204808,568963797782579993832798771164119478117702906762673646890164644176638531363469497827518025399358078431650,2562385145426034939259675215960017865368425765784710932169205091431530752532220097195953748963179960477535087908263932324,148883840190440933295974690501817020886,568963797281905064875052527646837063088918048727481769588259195201484738244697263864849494469717409247709,63734712477580259289286212141009453417885524678374518658955625418413402848624506347432394947482755954922836046304,1408686132357862559123712098422954113469493422271352520746636295692935656783363813905024812786356151279083310454982277941155611128319]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1669985858053315919356433203572562050840117913151891515379681813529712585969184320431985838927784853439487597317630828889345540436338051871500023378768101664420170309644068704605257854781688871905515236026515918499556941503089754990237445493793482834301676710351540877512380398311009589148636315048984692483537833114484001000220677190565886586190285983993029608269925376120717749874472864283288974186053124633955350774041486106652602738622828135560912845759282815134719702282066775675019962972573070651156635246573157987865563621510428368690413557624317698238763959055242208106421195784612271275156838176737067222093434076014557019209330392979465273129987207432286641387619749727505563015975456979395377115917342805568496538078438964837432156144821651271258895789406282665143063080286560875125263819983925626577870398022644035567693571790127731992880144285510750043639479467074580195487647477991815303328458245264688305063311960206793268999297983503486117508909584086683653273598712257628494682463789378344698227242237457866470312808710977622391171710468930607635954069431325127096705281863504671939958017209529085513165111874554688804689408992309487264377476934932696624024395177211460502837097625645452825866477613686176709323024859883336674467720144987487706842964733937399901348310685817011672183572903359447210479137951998784976091092294906006769364716224825631231696109298297809755584453993132990136213029320222498429766796284253467829740941317654139687492336110405168746937145039570864582718999483335683299418578723432829319886805567320467884419104606950863790319579882661982211597824998119928759949258109492762778410466930829978668328341134598795920005363975822343192708423212747725159197693262739210391162431556634895331517351979850223207082363768618844854543316584702080895986121300407971612851441429839592812976787666555845848429527479805269826045309799687154658032946494426973013711471232126964424455869504134094525792894164675086844838519956090425797702317057300128745921172574436871574609284780703503005851246652278366236196937720037937615875276210172118757644846000307313893859191469999295765746172844093921601091079200511900849166974600174167853729894570151118052428720364193896893050398844908443052276313436868863055611167094606582468363778156841740779687557096352638739862826121450785236436977058783941811007234430066928647208752345931297712639610796823848148071155247055695325607468862759555103889358894204498893726954034344205429608653188021220241853418732860679082158084240618485807070921763077743379710562601354799294693103166570854626840844719594820291137348188193302971040706895944005492064124562981967459878723128846762126546614023005427183307194514915822926903538471256102259884218315128666696525212422910638643348114707177987097817196382311234262586072895564848059500732977216629057288732432164787524286607704133774203766845927471974285)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8478221256761328352616019958955601797832817565314200067345189976552025130361325732359124174353251,4660951427333366291456430306482889220824227928966038658458271213661896995104847537868709869003362744852919167,568963797281905064876873853843855844862974173677530978408138896365686872488260582602362486006779362784190,38182514092714936659611077070707828496992075194089788690090157782318617006713782366887520250628414940658998031330,2562385145426090075066656888427783590203676490511411445210981648151199472735401320162309877487246868002913233251164337127,86754067285401683616935242599646210152471476388490895329422572990812473757964516775148458964666469755410064202254489568068583216161587080577100210615295]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 741446663097093301477626227754421526271737131497065082441980107311931839102214044374040800891507911960484553889244921870481410534256568883871826396997190450426772555787535330099322136992538714312189486558261156494039758727798235618428012215637378478160616584935650166617380109020348315901132597058135402515331002244678535153872745891403040697162737639385614513729054311643878106569438626941335469200224366372859253860687279873517200094850436938598473978597678965830798361993543116487791917327088206444337890741761903574475231952059279707427403703080991031668520205711613014067873506986946414894689608476074835359340078980062442736797408837305763962660189455576713297851598912550993503368625953718662523022972489258173144001649717865084744651814729601938104136373881937276813570027475384888229964306337165001535352194927588389742127091195037854692980180113776935066175617204723110786354487471352617775531642309994710759295682742179081060183073052969834807349838536758840342418167314534668634409497864371203934473950418732681059196873989348668773151654762254308620305132215211405673816597366591650763914875554025676493771047172449717659542179778914043654979203630398562841420679342805090140882154078336940273575898480063528961282409395248232660891691410412975644692410425226392245795188457682593634304599560546022505038944181071104650454616683096441324945824414282773806528067353518366446067123951294620324176786198226638758937517169998898130378358805887539578353386370631205712839109420341449557476600746224179933103533538213235019139048109805494169500253219732603574887722460272641654584506278977232947489720859566773376147839697720192789277073241275782612538385898422427891834624129572243061902403154573723583849879611397350080440473302091221797679935502435074998599627854860963944721681570697922959727275381764347861467132378273888024979141241279845910893296353406042908726006987611544157338900972270279783421454469446351245667407923439001724157930228249967487183691230757047141124311802502232092539541085402950841850091327763212011586622613991466609764526523286045122696805635164281796815195399345547061024698946230408490177161923629668533605766668632029490255085330075409077544480501594946616279026547914115811918195742005141224865612325304375798331872793330051786436930173605203185871027716013848868745463874479244704706126298088637106270721047994782884640770772853512244466106252055660529562760685705242594001929061661450602634486373048204172962620236488373540940284953630823810624970905914138447544350802477695950043385718926032532530850639070308942689712131368901200941653420772542086348898181579265308080052519678979192754012547503926092071199398290137993057882071340692848219514883745056152776180792219750919828989735522541193344863173646171566061392663304549550800808932860522963903836432547165)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [126335341584106212148309051378899839488155756508394511386193113954242156441949179985638754]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 355 s18 13312 (Replay.Compact.unpack 355 13312 1769432316928667775908579713439596399952163301686624408165787329164414544967840900169340709484894255869062999487005579069278212851259338931801120488875463523164564407376913849832202117586266945302438909539415582779537089312133745906076321864715648802096932582409547240687671746284374170059472831510320276096054915671270574597770898189495044934082709374292455076655650333535809038202795711642257429858712286427825711530896029733019635809868066078137866478764991831853899080979159890569935280123462896141045576554972489438937401277372454891335396717495167022973900730869996757105409926732979000100614308831302197430337167877790401185751719570021388900978657085255950529154531159736984555280904509920467049802981316043426735823820647712974654939091165380678905312967217458005308941091066290772236162497825126514510844854985369629688543979404855413531456727551690420300812311134363112014422299674387191847493871919413780557831677654665116026181878409077177080276711111543820050525674782430401369137197266618854529927069975550310465806333115254960888351469706525152879185634435615262443832485256763726233841812095645477438857122147489438099474186805993721316387528398425581238751216262067439414206121858283318167388829648415769405909597494926723268603546113492009272222869370302223885821989537847176959416220900862848249308465237375401539050313859286296096173787619757524211127619111874658488691642509024007958159697492023151327799018952340875637459148533464985506356955574288956473665931836985443338562996179503236795536104703294786735761181879620641574659974529313850033490617377156925953602351118714758825856002134843477151609286050457545651761974521654129069055248107413957011575435402516902866389929043777759491970813570623646321415485027713192844987126446249703676499713027626302482241512170084357717616790835400913008345831171531181757148486851643108889035289903585817010602875043893226345184446094375870554832434601075752159544903991332)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566539144127393548374945240502602770616903311924052381643424223276139020296 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13666
  rw [show get s19 13666 = 32566539144127393548374945240502602770616903311924052381643424223276139020296 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566539144127393548374945240502602770616903311924052381643424223276139020296)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b116 : f 116 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566539144127393548374945240502602770616903311924052381643424223276139020296 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566539144127393548374945240502602770616903311924052381643424223276139020296 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=233 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b38,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b116,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b116 : total t p u 116 = true := by
    have eq : total t p u 116 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b38 b49 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b116 b125 b127
