import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 21441080778755)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 13745036271623))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 44535120011273)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 43433863667727))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 79720028971023) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 31339638366229)) (.fork (leaf 64327134912533) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 31339772583959) (leaf 4260119)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325655) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 66526426636313) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 17044242358287) (.fork (leaf 18144022437905) (leaf 18143888220177)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 28, 44, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 29140078338053)) (.fork (leaf 727958917284696616160911966214) (leaf 4260135))) (.fork (.fork (leaf 4358439) (leaf 4374823)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 95111044505643))))) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 62125695672337))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4374835) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (.fork (leaf 30239992635415) (leaf 66528439902263))))) (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 66524279136281) (.fork (leaf 66524279119897) (leaf 772530199529286403885239795752)))) (.fork (.fork (leaf 772530197463219540782976663576) (leaf 4276537)) (.fork (leaf 4325689) (.fork (leaf 4399639) (leaf 54430456635395)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 60, 92] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 12, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4243781) (leaf 4342085))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (.fork (leaf 48934106505287) (leaf 4391239)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933166964745) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 66527500640329))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4342089) (leaf 817101480593356629586108497930)))) (.fork (.fork (leaf 4211019) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438225999) (leaf 4211023)) (.fork (leaf 62127843434569) (leaf 44535523123217))) (.fork (.fork (leaf 62127843434513) (leaf 62128917192777)) (.fork (leaf 62127843385361) (.fork (leaf 831958574674898568059919368208) (leaf 4292945))))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 836910939368709853920291733522)) (.fork (leaf 4243795) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 47834326425623) (.fork (leaf 65426780905495) (leaf 48934106603593)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 51133398278171) (leaf 52232909840411)) (.fork (leaf 861672762837928402911926779932) (.fork (leaf 4227421) (leaf 69825364418639)))) (.fork (.fork (leaf 4366867) (leaf 876496006111077417330701516834)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (.fork (leaf 56631493189671) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 66527500755017) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 70926621089897))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574799)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438324271) (leaf 69826438094895))) (.fork (.fork (leaf 70927023743087) (leaf 70926084202601)) (.fork (leaf 70926084153425) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 66528306159701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 64329148440629)) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 69827109511283) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 70927023808631))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4301323)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 137997233119347))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 4268551) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023808625)) (.fork (leaf 107211310260227) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 92918464454791) (.fork (leaf 110512261111943) (leaf 92918464454789)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153))) (.fork (.fork (leaf 4456841) (leaf 4473225)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4407695) (leaf 4456847))) (.fork (.fork (leaf 88520417992841) (leaf 88520417976457)) (.fork (leaf 114909770817673) (.fork (leaf 88520417943569) (leaf 114909770817553))))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4456849) (leaf 4489617)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 134704470073493) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4522389) (leaf 4571541)) (.fork (leaf 1005271995260933923337441165334) (.fork (leaf 4522391) (leaf 102814874558491)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 88521223397525) (leaf 121506840682651))) (.fork (.fork (leaf 105014166282395) (leaf 105014032031887)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (.fork (leaf 123708011454497) (leaf 141302345244833)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [96, 112, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 101717107876007)) (.fork (leaf 105015642808487) (.fork (leaf 92919941079177) (leaf 128104447402121)))) (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)) (.fork (leaf 4506027) (leaf 4555179))) (.fork (.fork (leaf 4571563) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 105015105904807) (.fork (leaf 105015105872015) (leaf 131404458746023)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015105871919) (leaf 131404458745999)) (.fork (leaf 105015105675311) (leaf 131404458745903))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 4407727) (leaf 4489647))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 101717107974323) (leaf 134702322573365))))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4473269)))) (.fork (.fork (leaf 4571573) (leaf 105015642841255)) (.fork (leaf 105015642841143) (.fork (leaf 135802505322663) (leaf 1084509830362490931463398277174)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 106115691389111) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 136901614297257) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 105015911211163) (leaf 138001528610971))) (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 139100906021037) (leaf 106115557138605)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 139100905906333))) (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 106115691421857) (.fork (leaf 106115557171361) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 125907840344261)) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4538821)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587973) (leaf 1124119076801860423673539772486)) (.fork (leaf 122609976598727) (leaf 4587975))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4440523))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890896077) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 131406606491851) (leaf 122609439694991))))) (.fork (.fork (.fork (leaf 131405532717199) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 4456911)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (leaf 132506252353743))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (.fork (leaf 132506252353741) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 132506252353681) (.fork (leaf 134704738771141) (leaf 1158785629363652716749034520660)))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614550) (leaf 123710025179351)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 136904298930391) (leaf 136904298930389)) (.fork (leaf 136904298930377) (.fork (leaf 1168690358493065901385463300184) (leaf 4424153))))) (.fork (.fork (.fork (leaf 4473305) (leaf 4587993)) (.fork (leaf 138003542139035) (leaf 122610245001371))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 123709890978005) (.fork (leaf 123709890977997) (leaf 139103053766861)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103053717709) (leaf 123710025195727)) (.fork (leaf 123710025162959) (.fork (leaf 123710025097375) (leaf 123710025212065))))) (.fork (.fork (.fork (leaf 123710025113761) (leaf 123709890961569)) (.fork (leaf 123709890896033) (leaf 123709622460577))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))))) (.fork (.fork (.fork (leaf 129207986053219) (leaf 133606435217507)) (.fork (leaf 133605898084451) (leaf 133605897822307))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 136905372803303) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899561)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1208304440598833875863278780520) (leaf 141303956250857))) (.fork (.fork (leaf 4424169) (leaf 4456937)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411962027)) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (.fork (leaf 129207851638955) (leaf 132507057873069)) (.fork (leaf 139104127639725) (.fork (leaf 130307900154029) (leaf 132507057823917)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 132507192090831) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 131407411798191))))) (.fork (.fork (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)) (.fork (leaf 1223161534459014884902751813742) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4588015) (leaf 141303419363561)) (.fork (leaf 141303419347177) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (leaf 138005152948451))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320629) (leaf 139104664576213)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092)) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 141304224751861) (leaf 4424181)))) (.fork (.fork (leaf 4473333) (leaf 4522485)) (.fork (leaf 4588021) (.fork (leaf 136905775538359) (leaf 136905775440087)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 136905641238745) (leaf 136905641107641))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4588025))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163835)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 138005018534011))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4588029) (.fork (leaf 4432411) (leaf 141304224751857)))) (.fork (.fork (leaf 141304224751841) (leaf 141304224751809)) (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1597507)) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1892455)))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2105473) (leaf 137998441078801))) (.fork (.fork (leaf 100617058443311) (leaf 138000454344751)) (.fork (leaf 99517815234611) (.fork (leaf 138000991215671) (leaf 138003138699351))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 12885426187) (leaf 12886040640)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 26 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (leaf 131951059927056))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 10201751576) (.fork (leaf 1204259) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 1204291) (leaf 13691412556))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 1 11 0 (by decide)),⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912638076) (leaf 10200834072)) (.fork (leaf 10939990040) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 131951596797976) (leaf 136349643374616)))) (.fork (.fork (leaf 138548666662936) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12885426211)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩,⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩,⟨(jointC h 11 0 32 0 (by decide)),⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩,⟨(jointC h 11 0 42 0 (by decide)),⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886237248) (leaf 1335363)) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 116559910174766)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩,⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 105565196386356))) (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 131953475846196) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856)))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (.fork (leaf 136353133035596) (leaf 138552156323916)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 131955220676686)) (.fork (leaf 136353267253326) (leaf 138552290541646))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 138552827412566) (leaf 136355548954736))))) (.fork (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963)))) (.fork (.fork (leaf 2482187) (leaf 3022859)) (.fork (leaf 3088395) (.fork (leaf 3481739) (leaf 3514507)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (leaf 3776651))) (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 18858770448) (.fork (leaf 20335165456) (leaf 22079995920))))) (.fork (.fork (.fork (leaf 24764350480) (leaf 25301221392)) (.fork (leaf 28522446864) (leaf 29327753232))) (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 31609454608) (.fork (leaf 32280543248) (leaf 33354285072)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩,⟨(endpointC h 7 0 42 1 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891155984) (leaf 34159591440)) (.fork (leaf 2236563) (leaf 2302099))) (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2695315) (.fork (leaf 3022995) (leaf 3088531))))) (.fork (.fork (.fork (leaf 3285139) (leaf 3481747)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4137107)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 35 0 (by decide)),⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4169875) (leaf 18321965080)) (.fork (leaf 20335231000) (leaf 22080061464))) (.fork (.fork (leaf 22482714648) (leaf 24764416024)) (.fork (leaf 25301286936) (.fork (leaf 25703940120) (leaf 26911899672))))) (.fork (.fork (.fork (leaf 28522512408) (leaf 28790947864)) (.fork (leaf 28925165592) (leaf 29462036504))) (.fork (.fork (leaf 30133125144) (leaf 30938431512)) (.fork (leaf 31072649240) (.fork (leaf 32280608792) (leaf 33354350616)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩,⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 55 0 (by decide))⟩,⟨(endpointC h 11 0 59 0 (by decide)),⟨(endpointC h 11 0 62 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 21 1 (by decide))⟩,⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩,⟨(endpointC h 11 0 38 1 (by decide)),⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891221528) (leaf 34159656984)) (.fork (leaf 2236451) (leaf 2236579))) (.fork (.fork (leaf 2301987) (leaf 2482339)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3088547))))) (.fork (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3514531) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 61 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 1 22 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 21 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4169763) (leaf 4169891)) (.fork (leaf 18322145326) (leaf 18859016238))) (.fork (.fork (leaf 22080241710) (leaf 22482894894)) (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 28522692654))))) (.fork (.fork (.fork (leaf 29327999022) (leaf 30133305390)) (.fork (leaf 30938611758) (leaf 32280789038))) (.fork (.fork (leaf 33354530862) (leaf 34159837230)) (.fork (leaf 18322194484) (.fork (leaf 25301516340) (leaf 28522741812)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 61 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 38 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 32280838196) (leaf 33354580020))) (.fork (.fork (leaf 34159886388) (leaf 17516986432)) (.fork (leaf 18322292800) (.fork (leaf 18859163712) (leaf 20335558720))))) (.fork (.fork (.fork (leaf 20738211904) (leaf 22080389184)) (.fork (leaf 22483042368) (.fork (leaf 22885695552) (leaf 24764743744)))) (.fork (.fork (leaf 25301614656) (leaf 26912227392)) (.fork (leaf 28522840128) (.fork (leaf 28791275584) (leaf 28925493312)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 19 1 (by decide)),⟨(endpointC h 31 0 21 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328146496) (leaf 29462364224)) (.fork (leaf 30133452864) (leaf 30938759232))) (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 33891549248) (.fork (leaf 34159984704) (leaf 2236483))))) (.fork (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2482243) (leaf 2482371))) (.fork (.fork (leaf 2695235) (leaf 2744387)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3088579)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 59 1 (by decide)),⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 1 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285059) (leaf 3481667)) (.fork (leaf 3678275) (leaf 3678403))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3793091) (.fork (leaf 3940419) (leaf 3940547))))) (.fork (.fork (.fork (leaf 4071619) (leaf 4169923)) (.fork (leaf 18322391116) (.fork (leaf 18859262028) (leaf 20335657036)))) (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 28522938444) (.fork (leaf 28791373900) (leaf 29328244812)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 1 38 1 (by decide)),⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 37 0 7 0 (by decide)),⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩,⟨(endpointC h 37 0 19 1 (by decide)),⟨(endpointC h 37 0 21 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133551180) (leaf 31073075276)) (.fork (leaf 32281034828) (leaf 33354776652))) (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18322407502) (.fork (leaf 18859278414) (leaf 20335673422))))) (.fork (.fork (.fork (leaf 20738326606) (leaf 24764858446)) (.fork (leaf 25301729358) (leaf 28522954830))) (.fork (.fork (leaf 29328261198) (leaf 30133567566)) (.fork (leaf 30938873934) (.fork (leaf 32281051214) (leaf 33354793038)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 38 1 (by decide))⟩,⟨(endpointC h 37 0 47 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34160099406) (leaf 18322456660)) (.fork (leaf 24764907604) (leaf 25301778516))) (.fork (.fork (leaf 28523003988) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 33354842196) (leaf 34160148564))))) (.fork (.fork (.fork (leaf 18322473046) (leaf 30133633110)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 20335951984)))) (.fork (.fork (leaf 22080782448) (leaf 22886088816)) (.fork (leaf 25302007920) (.fork (leaf 28523233392) (leaf 28791668848)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 30133846128) (leaf 30939152496))) (.fork (.fork (leaf 31073370224) (leaf 32281329776)) (.fork (leaf 33891942512) (.fork (leaf 34160377968) (leaf 18322751608))))) (.fork (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 30133911672) (leaf 30939218040))) (.fork (.fork (leaf 32281395320) (leaf 33355137144)) (.fork (leaf 34160443512) (.fork (leaf 18322784380) (leaf 18859655292)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 59 1 (by decide)),⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩,⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩,⟨(endpointC h 59 0 61 1 (by decide)),⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 22080880764) (leaf 22886187132))) (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 25704759420) (.fork (leaf 26912718972) (leaf 28523331708))))) (.fork (.fork (.fork (leaf 28791767164) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30133944444)))) (.fork (.fork (leaf 30939250812) (leaf 31073468540)) (.fork (leaf 31476121724) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩,⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 62 0 (by decide)),⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 21 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩,⟨(endpointC h 61 0 41 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 21441080778755)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))))) (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 13745036271623))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 44535120011273)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 25839664226311) (leaf 43431850270727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 43433863667727))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 79720028971023) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 31339638366229)) (.fork (leaf 64327134912533) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 31339772583959) (leaf 4260119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325655) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 66526426636313) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 17044242358287) (.fork (leaf 18144022437905) (leaf 18143888220177)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 29140078338053)) (.fork (leaf 727958917284696616160911966214) (leaf 4260135))) (.fork (.fork (leaf 4358439) (leaf 4374823)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 95111044505643))))) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 62125695672337))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4374835) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (.fork (leaf 30239992635415) (leaf 66528439902263))))) (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 66524279136281) (.fork (leaf 66524279119897) (leaf 772530199529286403885239795752)))) (.fork (.fork (leaf 772530197463219540782976663576) (leaf 4276537)) (.fork (leaf 4325689) (.fork (leaf 4399639) (leaf 54430456635395))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4243781) (leaf 4342085))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (.fork (leaf 48934106505287) (leaf 4391239)))))) (.fork (.fork (.fork (.fork (leaf 48933166964745) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 66527500640329))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4342089) (leaf 817101480593356629586108497930)))) (.fork (.fork (leaf 4211019) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826438225999) (leaf 4211023)) (.fork (leaf 62127843434569) (leaf 44535523123217))) (.fork (.fork (leaf 62127843434513) (leaf 62128917192777)) (.fork (leaf 62127843385361) (.fork (leaf 831958574674898568059919368208) (leaf 4292945))))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 836910939368709853920291733522)) (.fork (leaf 4243795) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 47834326425623) (.fork (leaf 65426780905495) (leaf 48934106603593)))))) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 51133398278171) (leaf 52232909840411)) (.fork (leaf 861672762837928402911926779932) (.fork (leaf 4227421) (leaf 69825364418639)))) (.fork (.fork (leaf 4366867) (leaf 876496006111077417330701516834)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (.fork (leaf 56631493189671) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 66527500755017) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 70926621089897))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574799)))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438324271) (leaf 69826438094895))) (.fork (.fork (leaf 70927023743087) (leaf 70926084202601)) (.fork (leaf 70926084153425) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 66528306159701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 64329148440629)) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 69827109511283) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 70927023808631))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 137997233119347))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 4268551) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023808625)) (.fork (leaf 107211310260227) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 92918464454791) (.fork (leaf 110512261111943) (leaf 92918464454789)))))) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153))) (.fork (.fork (leaf 4456841) (leaf 4473225)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))))))) (.fork (.fork (.fork (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4407695) (leaf 4456847))) (.fork (.fork (leaf 88520417992841) (leaf 88520417976457)) (.fork (leaf 114909770817673) (.fork (leaf 88520417943569) (leaf 114909770817553))))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4456849) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 134704470073493) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4522389) (leaf 4571541)) (.fork (leaf 1005271995260933923337441165334) (.fork (leaf 4522391) (leaf 102814874558491)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 88521223397525) (leaf 121506840682651))) (.fork (.fork (leaf 105014166282395) (leaf 105014032031887)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (.fork (leaf 123708011454497) (leaf 141302345244833)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 101717107876007)) (.fork (leaf 105015642808487) (.fork (leaf 92919941079177) (leaf 128104447402121)))) (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)) (.fork (leaf 4506027) (leaf 4555179))) (.fork (.fork (leaf 4571563) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))))) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 105015105904807) (.fork (leaf 105015105872015) (leaf 131404458746023))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015105871919) (leaf 131404458745999)) (.fork (leaf 105015105675311) (leaf 131404458745903))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 4407727) (leaf 4489647))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697)))))) (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 101717107974323) (leaf 134702322573365))))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4473269)))) (.fork (.fork (leaf 4571573) (leaf 105015642841255)) (.fork (leaf 105015642841143) (.fork (leaf 135802505322663) (leaf 1084509830362490931463398277174))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 106115691389111) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 136901614297257) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 105015911211163) (leaf 138001528610971))) (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 139100906021037) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 139100905906333))) (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 106115691421857) (.fork (leaf 106115557171361) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 125907840344261)) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4538821)))))) (.fork (.fork (.fork (.fork (leaf 4587973) (leaf 1124119076801860423673539772486)) (.fork (leaf 122609976598727) (leaf 4587975))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4440523))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890896077) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 131406606491851) (leaf 122609439694991))))) (.fork (.fork (.fork (leaf 131405532717199) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 4456911)))))) (.fork (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (leaf 132506252353743))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (.fork (leaf 132506252353741) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 132506252353681) (.fork (leaf 134704738771141) (leaf 1158785629363652716749034520660)))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614550) (leaf 123710025179351)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 136904298930391) (leaf 136904298930389)) (.fork (leaf 136904298930377) (.fork (leaf 1168690358493065901385463300184) (leaf 4424153))))) (.fork (.fork (.fork (leaf 4473305) (leaf 4587993)) (.fork (leaf 138003542139035) (leaf 122610245001371))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 123709890978005) (.fork (leaf 123709890977997) (leaf 139103053766861)))))) (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103053717709) (leaf 123710025195727)) (.fork (leaf 123710025162959) (.fork (leaf 123710025097375) (leaf 123710025212065))))) (.fork (.fork (.fork (leaf 123710025113761) (leaf 123709890961569)) (.fork (leaf 123709890896033) (leaf 123709622460577))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))))) (.fork (.fork (.fork (leaf 129207986053219) (leaf 133606435217507)) (.fork (leaf 133605898084451) (leaf 133605897822307))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 136905372803303) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899561)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1208304440598833875863278780520) (leaf 141303956250857))) (.fork (.fork (leaf 4424169) (leaf 4456937)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411962027)) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (.fork (leaf 129207851638955) (leaf 132507057873069)) (.fork (leaf 139104127639725) (.fork (leaf 130307900154029) (leaf 132507057823917)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 132507192090831) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 131407411798191))))) (.fork (.fork (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)) (.fork (leaf 1223161534459014884902751813742) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4588015) (leaf 141303419363561)) (.fork (leaf 141303419347177) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (leaf 138005152948451))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320629) (leaf 139104664576213)))))) (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092)) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 141304224751861) (leaf 4424181)))) (.fork (.fork (leaf 4473333) (leaf 4522485)) (.fork (leaf 4588021) (.fork (leaf 136905775538359) (leaf 136905775440087))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 136905641238745) (leaf 136905641107641))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4588025))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163835)))))) (.fork (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 138005018534011))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4588029) (.fork (leaf 4432411) (leaf 141304224751857)))) (.fork (.fork (leaf 141304224751841) (leaf 141304224751809)) (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1597507)) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1892455)))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2105473) (leaf 137998441078801))) (.fork (.fork (leaf 100617058443311) (leaf 138000454344751)) (.fork (leaf 99517815234611) (.fork (leaf 138000991215671) (leaf 138003138699351))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 12885426187) (leaf 12886040640)))))) (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (leaf 131951059927056))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 10201751576) (.fork (leaf 1204259) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 1204291) (leaf 13691412556))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616)))))) (.fork (.fork (.fork (.fork (leaf 16912638076) (leaf 10200834072)) (.fork (leaf 10939990040) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 131951596797976) (leaf 136349643374616)))) (.fork (.fork (leaf 138548666662936) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12885426211)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12886237248) (leaf 1335363)) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 105565196386356))) (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 131953475846196) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856)))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (.fork (leaf 136353133035596) (leaf 138552156323916)))))) (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 131955220676686)) (.fork (leaf 136353267253326) (leaf 138552290541646))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 138552827412566) (leaf 136355548954736))))) (.fork (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963)))) (.fork (.fork (leaf 2482187) (leaf 3022859)) (.fork (leaf 3088395) (.fork (leaf 3481739) (leaf 3514507)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (leaf 3776651))) (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 18858770448) (.fork (leaf 20335165456) (leaf 22079995920))))) (.fork (.fork (.fork (leaf 24764350480) (leaf 25301221392)) (.fork (leaf 28522446864) (leaf 29327753232))) (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 31609454608) (.fork (leaf 32280543248) (leaf 33354285072)))))) (.fork (.fork (.fork (.fork (leaf 33891155984) (leaf 34159591440)) (.fork (leaf 2236563) (leaf 2302099))) (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2695315) (.fork (leaf 3022995) (leaf 3088531))))) (.fork (.fork (.fork (leaf 3285139) (leaf 3481747)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4137107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4169875) (leaf 18321965080)) (.fork (leaf 20335231000) (leaf 22080061464))) (.fork (.fork (leaf 22482714648) (leaf 24764416024)) (.fork (leaf 25301286936) (.fork (leaf 25703940120) (leaf 26911899672))))) (.fork (.fork (.fork (leaf 28522512408) (leaf 28790947864)) (.fork (leaf 28925165592) (leaf 29462036504))) (.fork (.fork (leaf 30133125144) (leaf 30938431512)) (.fork (leaf 31072649240) (.fork (leaf 32280608792) (leaf 33354350616)))))) (.fork (.fork (.fork (.fork (leaf 33891221528) (leaf 34159656984)) (.fork (leaf 2236451) (leaf 2236579))) (.fork (.fork (leaf 2301987) (leaf 2482339)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3088547))))) (.fork (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3514531) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4169763) (leaf 4169891)) (.fork (leaf 18322145326) (leaf 18859016238))) (.fork (.fork (leaf 22080241710) (leaf 22482894894)) (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 28522692654))))) (.fork (.fork (.fork (leaf 29327999022) (leaf 30133305390)) (.fork (leaf 30938611758) (leaf 32280789038))) (.fork (.fork (leaf 33354530862) (leaf 34159837230)) (.fork (leaf 18322194484) (.fork (leaf 25301516340) (leaf 28522741812)))))) (.fork (.fork (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 32280838196) (leaf 33354580020))) (.fork (.fork (leaf 34159886388) (leaf 17516986432)) (.fork (leaf 18322292800) (.fork (leaf 18859163712) (leaf 20335558720))))) (.fork (.fork (.fork (leaf 20738211904) (leaf 22080389184)) (.fork (leaf 22483042368) (.fork (leaf 22885695552) (leaf 24764743744)))) (.fork (.fork (leaf 25301614656) (leaf 26912227392)) (.fork (leaf 28522840128) (.fork (leaf 28791275584) (leaf 28925493312))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29328146496) (leaf 29462364224)) (.fork (leaf 30133452864) (leaf 30938759232))) (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 33891549248) (.fork (leaf 34159984704) (leaf 2236483))))) (.fork (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2482243) (leaf 2482371))) (.fork (.fork (leaf 2695235) (leaf 2744387)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3088579)))))) (.fork (.fork (.fork (.fork (leaf 3285059) (leaf 3481667)) (.fork (leaf 3678275) (leaf 3678403))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3793091) (.fork (leaf 3940419) (leaf 3940547))))) (.fork (.fork (.fork (leaf 4071619) (leaf 4169923)) (.fork (leaf 18322391116) (.fork (leaf 18859262028) (leaf 20335657036)))) (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 28522938444) (.fork (leaf 28791373900) (leaf 29328244812)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30133551180) (leaf 31073075276)) (.fork (leaf 32281034828) (leaf 33354776652))) (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18322407502) (.fork (leaf 18859278414) (leaf 20335673422))))) (.fork (.fork (.fork (leaf 20738326606) (leaf 24764858446)) (.fork (leaf 25301729358) (leaf 28522954830))) (.fork (.fork (leaf 29328261198) (leaf 30133567566)) (.fork (leaf 30938873934) (.fork (leaf 32281051214) (leaf 33354793038)))))) (.fork (.fork (.fork (.fork (leaf 34160099406) (leaf 18322456660)) (.fork (leaf 24764907604) (leaf 25301778516))) (.fork (.fork (leaf 28523003988) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 33354842196) (leaf 34160148564))))) (.fork (.fork (.fork (leaf 18322473046) (leaf 30133633110)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 20335951984)))) (.fork (.fork (leaf 22080782448) (leaf 22886088816)) (.fork (leaf 25302007920) (.fork (leaf 28523233392) (leaf 28791668848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 30133846128) (leaf 30939152496))) (.fork (.fork (leaf 31073370224) (leaf 32281329776)) (.fork (leaf 33891942512) (.fork (leaf 34160377968) (leaf 18322751608))))) (.fork (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 30133911672) (leaf 30939218040))) (.fork (.fork (leaf 32281395320) (leaf 33355137144)) (.fork (leaf 34160443512) (.fork (leaf 18322784380) (leaf 18859655292)))))) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 22080880764) (leaf 22886187132))) (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 25704759420) (.fork (leaf 26912718972) (leaf 28523331708))))) (.fork (.fork (.fork (leaf 28791767164) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30133944444)))) (.fork (.fork (leaf 30939250812) (leaf 31073468540)) (.fork (leaf 31476121724) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159094112616011870430550123876353,43893531317140859200334999466348547,244597423605448176702958263867608043529,421297380333118209837242343229279501720921424997936060725465452567,244597423605448176703030374238472605736,297767599082865471574570125482344321083,337644682622688423273183280481670402123,337644439144631823594504201035474407539,1644360053834124907879560590187592116539509,20771693305280312827445610525757568,297767842154853557047076814216054706318,200727545178449032575217684647669960849,1911588589766211018007340781720,2535586541190792238241093783705,90988825694780253452124697431485980123169988546722,186104251986539797038821883895200616636,43974660955555465882030788471492797,22717804197570936019325552790081750,2795589178279578608743152335584827031729545696354209435926,38944762041267400733681391961641247,180786690887057399296261342489443832104,1667580697987551971836221926562681492698284076467861816764264778746735321732452656,16227383606804815303860664960028977,24502874215652749248897149037777202,2341300876828104719811335405163223560130867,253903156014803383098821574527422271797,24502874215658210349864882114203958,180786690887057399296261375476134842680,4536095224758256227553485590841,32886730854116157514563312765433374896712696566077,297767599241321796603098800669432222015,249914984625687904231195323970551976256,329669314529127012267222960764056244545,40161567950068951842328705229721924,334986226631124635566015799560618381637,90622379675425510653713573200652956527684616982864,123847146798284240951572033470467436925552767494674700678726744726461318763286533811310937,33207904784008811516292,123847146687114787922443462118580790653841737645943873130602931115421985054099396922282477,8544864905867547177851495560853412182736906180532406212833483372648424130603721453781905628566015]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 6470778398686250194079015380866760178945277122736024129824793917502874810497995828515804651870331182681887298911585826967019670468240072244530363785625765287833773775783946053678239590341491046405326628083287591336506169961555950025444082182316189862873802921421948104091840739997959817620917678471211708956376270401416486872623709818565659246361676064800119370553235327315057307093777483947221744221180053802151099892589594921001508267228798535588235842634574561443524999472897419071852853772450836336184274738813345104515589004820337808400805638286645536951029730232938025536024158921376554493569086536692059286117448908355023445227714987799224761468689762786383017949608337418901555082377463171145878568487030392600262338176129177638488039319376944358578205835957398592764201952937710836666900053464929340382667284849802286160160238631761289364731408889001186357706437342207187344683500144288205085713264507203212656895201953011639264762982895779369609339690767993758692674871737762431226925907939048785955604565368365107670544452302268818648867467583573934746582704370636083235715218889904991653874284763026445229964545156086708874082415029857561983482774840613333689565475361686973343426016309038180181962720622361133916400545106796746938394229999090437759829266016381699784629009273855019980145825905263144379257609304625639858274527500865203460201407263857119248421019613963278611452643291364504705749654732201094175708669910665588874712189186223540892823981391751341865781978121387569943452722827854939211595205530886220716697238393645631653255635907948334632646562809483178919183097300001954583054163927196995534625000097149395100938822617364811294041295361346230482745766316397405020831265729307494160747549904443023230939517617277545068992241113790009492389822663911281637248919812817666743934355912249353248814168033476271800085769079888224229334581494575849611407856442698452190709071078869857365918369093077878284982952173254045008381341969069503509738929629332917803427249802149961219919218908803337197131324798466885337863057396983994045349604002089089062808888659719449411081998899992983394188253237043631968582307223705612866027224736601450982271705802711616793075305706844998350793687722715861137081143698937523072206711747570928813292112785729319421327806312250600266806149499218033112603399176856870259863665406647667333649144949526837931215678521210827042051158326652199965454711853607550221385957171238495728565044251616419979593316235042759303799819692907128492631074756849727455873374119647342088478953214342504365734104901630772948402985022161793096331891397112744830612137971327150891625264706448257845601441792711493012172363622421049207611159483137729103478636992069424506885228645761252823963318942242265036025625206513355211741314310256326811550557141382003442634868431575795218240331504813800777890207525263888269190119487512119044244425619653182678273355624583342073044169528214306095843511333536891542473199390411737174779856284989372014976567210)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [36754123136655471211105567013671615,38944762046103104174287087970194135,22717804196366732980586534314742512,2308629783299049774904388932634775343338333,40891873363221060489675871935042399,43567269502090665129625028923593569,4753999269073820604872522732386,281811994949073091083036218040371123043,34400878286054996355003299541554022,140940972904,145237709673,3644650234838908657026756776812,19982861662626053416401790695795479808386798446,281815159004971260743622292214492959601,337644439194149424428049649083057312628,3644650234838908665822849799029,41216362200273177183272971102196600,337644682622678749505226878858565653370,24989711405599679413259709092336508,147387618173,310727143257405572244050815,146314007426,139865002883,136650199941,3347527697054309484932488565638,272040336582231908244263815,334985983202574757716887362800646361994,281811264772426257750606996552715342732,223676219365146526047015822,3644632100508856551023087981455,307069679975166045274083553777692382096,10495804634269127348596318098328572739365297089535712498578,3723878398533872701730916635541,310722420152270789985178519,30506011848043778176203174583112601,2991094064391856910206391096219,2206991148294064896001969964121238533673771585601999573919,39674790119581311752153971198858145,22068687928586473165191941049291683,34401264525765547754731697400452007,265862476172014914599720371987679810472,43162096766047774152942870219264937,751328401830199965595201289394025873053751355124290476,2341300877964058310528334680080217579885485,319035490404372015081148708399950599086,43242750948432238402841872903017392,61873980822817709363727590869100337615408095113630253840602034,144701559731,40242836255903469238386607994999733,29858083935000943687662457752916919,337644439144637868223602263186231661497,281816538773338266188432059822844941242,13551084531750907365556908286539472692707200027504680681939737150492222748260952702554059728589755,13684583723485439390664946703315832132165426359125090857484866251379675616541196151783386704352188,13484334935883732452662490353055026595132399082145880111090424196741203858067192378037994120123325,12883588573079158236612731601965608885942246139157236652189892359771978589162311304951042049938366,265862476172014914599720371986606068671,334986226591504507318584238012697940932,297767842154862020708585894520412967879,16120943936332727453396768336915477512884136204938147923205710585301894991259739279153327834764232,2441321249624072579178322065227543569243336926759727354778013172700507355289018779108332435143918760880651467911361303497,1644360053834124907879560590187592115753930,265862395022569459364472591800288678859,32454242362093741088905258800255950,319032975336058724851748547628803036111,337644439114907962696301496089840587728,36378521466613897370969075920992848893562329364670662098680100342261240237264772586492134739160851893604248032210,4912455596463784758257670165460,148459852757,37321971159045143031472553543996375,36348583891762914624395108503524312,297766625527204496884829701561064100825,4128785826182962016169777964162623013499474903969405358567109051408754782521565043294268194996613128130761691,13684583725973330471415530881191955020134390013476781510296843504073786980771036225100778783740893,2504627776457083889428273678758212391048161,38944762046103104066176506045404131,149533594596,337644439194159096572332202881644893157,34887794776707811614253449079100391,244597423595537402833829644264231375848,244597423605431251003163465779297948650,1312278361954264455983296472381983234986991,1481023850744702943302068360190755915174896,7405832655303098032860190200639126858159774909499028280305,4952060006904763897976056321010,6848563715030308347416606549744180157605932550714477125975616679580664,40242806545342526425218438690804729,281815158995077412869076037362729096186,41657524977320113908159717963498964063937754141694,2308633109533035717869213978804436392481791]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 17454091361558250866692891758720264244780531433071654516432121847468339625516851634951843845479883395459486353331427315286746527180173455499599592950496259886543551780512987749061435513604504196376841080814546453404001510556739265907575602141290253203385010248068203480506471296287059334913104436382440910071639574132230279010414455159657254477228396513283777947335500063690635199202147262882543995771789345028871054823766594991757421881416715535391644603384055287035397913324813651928123384772452581301368859925877757681593746702995703373710659703794732467761022023642182555313289996685232995171790796975321415356979023984238472851417968808742109796753344547863615710978381606038038332760454263393499202141172287180446058301178261257680803708623569023492888817789301888264756345800930277618392828329192636679897630949571406695616462940861697332436498549660000861684459767248894830261025568401134287828485788989162500191924268631787959755098287416668242563610222209811873158636921463359494477607099136491929621876675028408465851877145867531699350964119997235933743200728626052196917265187987687844130114203024823544805064250172917316649971407022773128943574875667578103214245794206628115164728397196340172988817381490050201427101493542269508699549145851053305151090922023466739452208545667958438242686417709307440347198777492927626469487139780878585153636870558906076640052287036767256701393807498473784878929739565271134621463968165376872267867968542232715201862878796731299059287914919214034019104892464990709644516463924309240796540666780664412032278868096710650291535476415870065384319929609560397790777551250884240172940502158088156853065387228263464860054714274063019432247231572449446320790198120177302252021191939897437821207972365992865275640602712116458081788267747822209090036229276491008187465242694389828490481836857333873897895418582698503023016493711078430620955916895512126768514091516456288286570619924304810561247531669111073219637225735130255327613696231735846090378101608240223146166413453803286890988436295391771238056681016679450215992827402284652371934054538930279870094653749345706716104348426329533630931449300000113353301268304767130151573576113166862965718510274721251172016758014786559233257573729700507282040472602644675277445418730280910164463007569253359954883913260088086075366092977217693463048599013951698980039187882208696073554453467251041665308186689628232702619146335159580546717186934590935220026306576917488732239220392824013300817248535608831183123003729381981632927815196507451757217062225865075650042729046157613072353203418110573803608324253406247368456330557493202852989704375329322409687641393856069485911598832734288753279859745537654480924624908434537926759349611697423232962357867875018558534552321682347907314629436403036242812193845608500854348276319688368799366691074119972306380293713030120363836266557805400205582300280499746330814465774364932950944076918684857402991388694897492756445156960737088086913488758225268265614472652395685597110423739267625544283390252163954964538352374606844819799581929552815463510703309989827702248845979387652797098244069204700247250333224452166145048289897397693470366873724961190570880357676222251445)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [281815565128544398711162796566763541504,35374632025900666463176820036080642,1646036979477994684162901654425662426163622934832260755748342797453760236580467819584178721795,4575714140242945341170752361476,4912455596463820795857493038085,160190797628335943406293205826944111628,329669314529129430118844100839923422222,11106996269626630678731362891016902063950140435,1377612573726014577452667119676556716020758,44542568424457712653901311507502104,200727545010123037155373195676716569625,38944613459447729001544549563110428,4219182569978255863180027040803,305891440483350203073303588,27099339509208760423651869536490539,291384330431801868715562028,334986226591504507170974256626002564143,171281835018764403150128945828493413859857627469097920571287804179094408301838559665752345940100042298190445002569633660313637936,2693952182760441666778899551283,3268289863133308068728265839668,34400779250852148744550678072136759,200727545010068633427437175704557556793,159519692467025821451053476076013229116,18323680555190226102712552509866186927821009219534336675648763954694194453259880205790773615105086,159519692467025821451359720850674422873,297767599241321796455470796088134341724,11280364530980378038400388012060403033425221266563219854457,1393946127743897531169916802525623562802299,305741587804222453912633502745214981264,503997254733581866523311754503832908140424477322069009324200506011838108541882212541206316713804981965971,319032975336057515630781027820275504290,2911758290802529200292499756299,249061151540734055212946772,2373977959347879584934389398718513078211966,21404249374730626321497341448360072529937387902353467661467491470993203018710207241391644762092692708996945289784495796491746,4642576559828034625489459609738107035297800031520610529730042501777823651118253906917317789751878201179739628,257349264863531138998080449058795230053093597349921339230375876164563022403839539221993754941217058349181856484450263678069760710418926157462123102583339423619917098781882269668863]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 107318710228818881949877047878188067364694119678518292560700100694021142278481690420644881115222409332461153169290890135049543542911111385301977295970014099478087931967664154462217665496698954831090932010031864531504278484582980291472424411102160951871456809806339202799804123175825900236110631433898759669199661085667650127306925195940615771044814387016820303544398955749364565031535207857325979187311356366172869371483998065903958073257233859354195432447619967960952601693950229707309050770514334369235714432504552099540134393121281146583271897507551214792214127764295062730176595894614101878851883841500030988879017149109073839043843899212695636833084623159070632637441604357804999004086548530501876426259579891972347997817675260375458215871814555036605131911563060706884048652161640223059661196011130764226892027561253114018995528983519538276577853932377347217336248317100293414947085208448064617103458865427011180175075905027902540900215094251006160233391032778673541620746663191386497768601091650624502565223461418460951768970626406233894573565279935714150259155887948193106566391560599632600558682501579501175275944787881720560111958100254775562876578802268124691046730026045911478744355630774897149732830277536400925903906506254840903889439887992618591311072217020121051180636906548918888725382921858909694016549422310002583771036091929349739691601827815824491117267907463311454131994262133152928309331595086774168062278496058704829816924929887414802495032086015100421661031921945354445137971890273151357856800892204895547333422901651308025294803518463410962400294810293755208639558653521752182424835228498466160621870812934941404832278129535173858888498703151861471351590843166027304697236554079520500196063457909345035223644325056856325946908746333173754537713411713840026874073683680037348101669719572533352055971289834640289530603714018146487649270265196675290127442267424552395362976799440693160113101703685421540928970723253893939185750752691093516506124380157395526701414080014873317155712583184845896992653550739157535586179258803403847032607108707922884145219456531930143282361592466336668232218655077707366261031818061460998790991330007988939073158090136823104426930051321579483267966974545701521940016757316107535835455617863865146277204222713037582610507582917101408332833944666528514182586994349180647029812626292589578034070806100436064031266109688043959747751033826998753082629811672040987575128578528395161560460625506924242833097124685967366133427585313064453086352966960290934185447012762579468474097408618038347430713893861402624312707125239226548381392127909882584027401291674371315428194395950116063250720516662807091508196536473167592223512721936287524217063264645963703034831008331355265925639024700754267019695419667848844004157657935996958811067594028944577797168042079402284163161830262154953514973100620352256482904018419777821914675705301968562742615526945666806086671379516353223593192)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4476666848432088471460024292900,10705495700562775471179582074432016441997530666,10036473344606775171871714891953122484259395148,1101580559825538042718301262144090851154053820150191695,156866754083247740392089544685880350295,24502874109260193320881697697502809,148460836467,5556157812406466560071081203331,396611798547628343559492244930119443369459572005562530381465130642,2461084926501417490259390084888629520799485,1419776810555810883664545734440493242384413566790240336602170802459211503850086711483211715109135687758265940079392542525297774401318,41216362196644038415060470910031696,244597423595537402833757533893366814547,1481023850745307100354381416260042962179929,1101580559825538042718301262144090851154053824177018716,310729505017107743263954809,231610794641893441585203541858073757817809937411916268781101244323607771387797,51427927392623747471666210020920650319784971006824799380707243,580163341812562233907390575821400950589604052830102690536595543834644724669079862209892007733802267940802,17956557795327259555454990115654936361370835403838396397378949467024115068102477251829310878226377,272040927094215050137442250,171476334573531860769539999293702772685,4183845476101700412051248071993874867327929889466513601751672275119486516083339793581646041691545817202137041,522111457391241386216001050435411625349706319055542213656591047892077814864119043469247422424809165043343207340021716,265862475865002157194043504385235359703,38944454997077333451023074685097944,310729505017107759370082265,180786690877146625427060612515202602970,33822793312222869270202735887764638700201328302662196261865645864880651127126699067952590641211883667972964849630,6670192880547115185896748330582545196911612726114772948966,1430870874765285264981332201505142530923521980439510851029298058546632589877925522515735301404152132810050311721927713838973147256831]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2344386916668016008636545599021119947027500251506901000739480377256365566883214034694855604194242685654522871490881831312857763740801426038497375567289341106561188708966611469978709568965655956689930333450776361921599147551924198491579943732447140624428455535258909067251865701071483744466137394432292165663057456540483618210493701809762416507981247578340941161714899396813967716214329384784204191248365735910914556441839819861890263769741616080019117762310524689132770154268823377150688247497497313367026774399426567039030440938078821603560429639711064646427009867110420310843290609251463422308870721259164117698213181362343438070379638702013410421466718825805106968371715347177150895045658464634861701407522430151254569571902741158660279874495090761245222777006014507571494453947070731126870371514199182738562942834810078138829415325060478398157823781037340290302852713164950525068462966087171630025269966532569675661801993345078477676276230365896532575064391171156450581969605610094638444007567165730378427073217362812120331470479576296255302284532469394416793004782870446989806260549684318621214569164892780365726389190364759805883210420142051453836888382069037408469941801822297286760701804672347833461418140400614828723142133025838807267746710105790489660914428125881557602946780120248474910578670245831907689854363113803765946574630217588023745111569521086405178029976066712254015616772761953857438722896542313627927047016831714885162448343916960814975966800175265371808406343123215040326981525236810651203590059835485461764352487780219830730928807165887443717136486522409966098959569185893732889118613009338065995863374164540254473758796548807526276827608127724643922585402320098354006490103968338643000893844616402006731906126762135699893300625699645508188364127744213912263430102043857858366614264304292186596193093508651235033008202891272269093467709028251100757568342141113101707905099123087220517442065575374105500010720048676633026489032441287495046567352878721598294302695172975045093215459904967740648102660207345180991864533383391921425015166529969336241229425136854362892564998852525281120358990166240940067488845146711102088831193540865937318129292415310433780971907099760614105260796798672664250265397348153521750286849713995145078806185542003411240471782126116010551726912483375651696486161787694797746610170437175763606461694266281172035074361732981199576427054350568056725437384705596802726716584654113866585308499346597632348816571011278547237141138371817746108929041079661556527373779357876876335298924067075717825029705899180184038628866736616619196771389038489619004713587665094789661453702716283162837217644243633386559135046407633279229495397412948196228875000267220636228530830043340086711629080620115490006239365603308559475047462145946377554742851050405553539595774226967846524629797307157038656965554143693654296194390694426863275595619504314890810283631489275162543033683700)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [289791419692923541869961864077247125511,18190181377381109095716945614767231123905506210971155294091907142879670350609734811988072356485200,69453588510943373013025154173882556097869046328460997498366685022630033418177356244736976456024955023,30506011848043778158188776342067347,34401264537855543892709526683785366,42837340469862738669863241236420762,43486615319706200879726026239842459,18290305769689901755829212257243928879277507985456623392683174718246336900255702337770398704310432,18423804959434958635978901113879525886440177018103914190804864818735225633116992372146833834743969,44461359499843887198057040104986788,45110396607160740651623352146139302,45110475893359959425771834543511721,45434994447018386152554990564087978,138791065771,138791983276,138792114349,41944676733798531495709248820713646,139865528496,139865987249,42269195287456958222492404841289906,145236662451,145238759604,145239808181,18056682175700112342413174796594992913495671154239755079405383753716416987537300137037903354239158,18056682187636052215567256758131634116742837178323864495970217042390781617748444777611637226051767,146312173753,146312370362,146312435899,18190181365445169222562863653230589920658340186887045877527073854205305720398590171414338484672700,44218049870799285927118155486927037,140937828542,140938877119,140939401408,142011308225,142014453954,42918232394773811676058716882442435,143085312196,143086885061,143085050054,143086753991,144159971528,144159905993,144159512778,147385391307,147384998092,147386570957,147385915598,147387488463,147383949520,147384342737,147387095250,148457953491,148461099220,148459919573,18457179744935282982862241366501783934983678252181627473770454055183083186121170240167208745539798,44867086978116139380684467528079575,44867007691916920606535985130707160,149534316761,149533399258,149533661403,18590678946616279736166012184674022145393513308913027688456977444346336549193604915117377747785948,150607010013,150606616798,150605437151,150606223584,150605568225,18724178124425396743161619079772977949309016317476209070013834256160860651843750308920079006406883,18724178136361336616315701041309619152556182341560318486578667544835225282054894949493812878219492,45516044799233774060102297171859685,42269848960903835281478738002483430,127616597381139409817474135336864094439,43812342201985809133755960339601640,44461379309302662587322272380754153,19148456740462739700920832449976554,45110416416619516040888584421906667,19148456740462739700920826275928300,44217990394058842542234905365321965,45516064608692549449367529447626990,159526507950930367488157768059916392687,156864482255270293048355539223127791856,167501875925639862725580610421598853361,156865455810931268328535888691189913843,40242836246231619887554211526121716,1654185123504749434272083531071712975183984378357504966057096820128445159699823327947419392245,37159692081219635016118158491752694,4912451970867007620265117260023,3723878398533908730527935633656,3723878398533872701730916669689,3723878398533908756916214700282,4952064843050818288247934425339,3723869935610413541557664487676,3723878398533908756920510716157,2674044787859293618926168250622,216680227991626147812073671582868936959,4753961791930654664802058639616,4753999269073784576075503769857,4912455596463784758257938602242,29856974740725743914825768683084035,3941811461496542637806823086340,3941850147122770305940413683973,3307908778618033211142551574790,4674761433972263605541853206791,2753282622960706511864854681864,4991683760158784831759117457673,4991683760158820860556136421642,4952064842608042356492755147019,3723878398533908756920509667596,3882421770796710636236935665933,3248480404358026903089242708238,3248480404358026903088705837327,3446574990340905884939637889296,4991683760158820886948710455570,4991683760158820886944415488275,4575694797429831507103957063956,4575714142308998702820923480341,215350837716757361802056450171237144854,4753999269073820613670764812567,4753999269073820613670763239704,4575714142308998702820921645337,4575714142308998702819847903514,4753999269073820613668615756059,4912455596463820795851050588444,4912437462133768681051288770845,4892646137688395506226247964958,4833217762395335503453115128095,4892646137836059539611007260960,3090043418600422826864725465377,3644650234838908665829293300002,3644650234838908665829292251427,3307908780684086572791647115556,3307908780684086572792722692389,3248480404358026903089244674342,3248461060364195340917863094567,3248480403177309174984658393384,3248480404357900795702069696809,4496476307207441694694159096106,3644649025913053013600563108139,281816538773338265745710202053815703852,305740695368295163999969028906449017133,29856964829951874714095794441853230,3307929330356966659838521579823,34401264525766285732600836907079984,40891843652658051479112226904381745,40891873368057206489992163032308018,29856964829951874786206165306415411,244597423605431251003163463579737823540,4183849959145867705225006562340347067389667919678605832179265887131940296353886531858073825858928415697115445,40891873363220765035519318435797302,4128758949245955721460294908174394372583169958820265361557289803905267790274841038154011658411732601084680503,16414829489969283978913743081716961672618580280,26611551472501989533895802172479801,35374939035030261663501614721931580,2896650335649181557428597256690425469671741,281815240302981611722361493741374806334,30506011848043778176203183173146943,285803330275256584802972368094839118147,2308629782974481707271758689476028361087300,1341088527779806512478786399002533896846022052727232840,3308021213146746178520291154249,297762730888598233683335595109912680778,22068687928594885456985493307169099,81323718452948943092358282042798472697547297369096589007558729135559509437281794239552307423619050273616345274703,265862395022569459069324686621476657490,265862395022569459364706811967606888787,310727142518753644598008148,305740289611161948329642283204863236438,29856974740725743986936147869997400,265863855375867962913309200399693519193,305740289611161949215212099532488087899,503997254733581866523311754503832908140432705045796430672746627965697357494355666376623558313835642329436,372203474579307724337596985681841822046,244591987919657472651178308204752181599,38944762012251852933385782236813664,40242836246231324307301269732039009,337644439134734347909319220987038669160,353584951541336113086410922290035366250,11285402225230104497348141876320419456633018732,297767842154855974898752072271423084910,1341088528850242282008256309796248373500797840786725234,297767842154862020560867822343540447603,163707363415856723432928767806787417432286672886134,297767842154864438117377160821046516088,1227449298895598885342489290416879170759211653558844051340335198633516726788907307131136436681369079355769,149835119494100614994292425768757797712878670519855306167028448889699327729505517247521580583686871420,297767842154855975636639858414407653758,37240900967143111301280301044537727,307072032922867508349105476205824907667,1227449298027825635982567090925137599507176217499070322200522842450419707337809576764753974094449722104216,2552266215454572080856672983674272029788423511156918367993276711428099912855014791207225490848813302676085010035061660061,18724178124425396743161619079772977950715185200883217744268431903574848235853167649060591727909279,337644439194149425165919412031439378848,149553079122500066426289952981408029091,26611551471292768548348385963547044,337644682622694467902191211262225815974,265862395022569459364706811967602956711,305742967057593103798700479629672978857,281816538684205374434173162794622654891,37159860451945310204367207345002925,11280538137644487117459915507465246349910508161107757504942,4183849959145867705225006562340347067389667919680012001062672895806194894001300519442083243199068928418617776,18457179744935282982862241366501783936389847135588636148025051702597070770130587580307721467042226,4128785826182962016169777964162623013499474903970811527450516060083009380168979030878277612336753640852265395,9024237765232896053315179748509155954620885464126855879123,18423804960928081827104147899377955102755437164735111701533070992529340770756636037081060534753749,8377990913712325817368818377542815567801181486892172398961936301613429373029911583459472882899414,2308629786381926529147720057935600102414807,281815159004974888111430989679873497560,38944732330706457938591391767599577,372204042546194121397460360335843203547,32453905642403350847595833979312604,372203474559489802933572223882201471454,11285227984708559791997264020156791589606005215,4991680133381362016668612303329,265862476172013705378482625205320030690,285800814810803691075644055784470813155,7780066987741610202431694424657812904640797409763227572001264912695905329521118313576757184088390015054354918,1749133610096437824868691901052028479127625206576953405380926498058853339131288054,7414752508648150509695289972002124399301267517093396325883000793831227554577930007237031549818448562290407254348459488198373977702108064652670555666712847555071]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 74556554621416502419037931932776609166412165703330806878978281949534501268049006143504678830926910923275703892954968437674125127866570841737225939469148504683095546016924497751489610574805688519294109724625301906097264684340609267926603251811827787989332237717644704361585219281781855270905790511441984670031850367614863426071449903930232782478825973049858948926975287816816589285330530869912821736521421560494756328505917438843741477169846264888658524060889423654026171867928404860159447052373436114413685644733725772766106080734160888225794505259621674242528301672021547964743928128057987392892059178174103504726299769794392608612205035827868850407996130582663409928387667523960159258608497564100540487652135232342413787955813768406592762815213888677518449422065254594633171339558085971372893732026288126484972150720797864199295208011646160071462218335260900886874109221587456999100515916527364289141752863941327278468321527445542059910855141269345306761478760287088088638046523375105112372725368190081592960373853891529069731847951444994882025209127461902238651336183100187544483594804852781010957468658860906178840281211825958867561748860083779164365158832778829410147671263875529179775981348534106733088987970945419605601690462015715254635118475121402705642446041269767055816528297403102598347752978052767665668255065618624765398133414348674088835674058006377841094573932113805662918723096458712152504596866263252843235892008541161302578761496441019730924729273268337139171527873383843502292032761539760012595929163067951751198053940305090813542725410089229715980983941881674006907033851479166964992907263533671027685505493869705797498749920373968081026070191506423444303566013177027092290208520206697738250234760776481407191961356770774775456521219438520023734962049222416397480097831178869917112887758068569506805946349069593923141272516973697510700606183587952359005306294936566989141475677891267450780465643896548983726811523882337013638811311563517314337838276458601449574600307951162705554025104665641464093894240026428519073939984275436678186911786530480632101993941370959071463294728175944374905060124568851251284390054245158347881355011205119630075846855008915538659335257770531404850926714568687979807213650249423736097598461584433076633918214140912578410998553834554777761896607559922878184358729741545718427637831391946035546849964818695053497578157147527410552392732919477770400890083561524209670129989295648282778356427927417990478512426490122212502282226437507616520503398817148209308307413407666858913197548070986700739379794197971899942460701970099781645705522003985364040369938696965761098430599946363517285587889436756762498691326987881622523083786820669107761977108579111363879566616185892618869647698088972391285126330197273169533332941208940836994040903493416356448204117123309760542551410462914017218500446063874869096428881681125996561601314078043964505542275421394366939844944497128571648492263075484592487596121031818470193669244327218150899030118885840570202037425927105547213703400546125002115635297232001715507032061571268041331663710975568523193458400351017334926475529146305427994144960466633875272633529723789306078049424185311827285731304159914281535949604139519233956339324263715234026728555568942904759514219003914789189494856590507247511092671085470224223136196956134903022770756421038174171082394817915652866857021683403989475361015820030513100102318004552281246359096076211337430702138640421744163344156425703622786177048603839184503341271099088972316842307203879613977205360042587000262519691645047886158190681694261393280406018416840470824434293235678151075588622759900536523050587056712393720925880027381273952154159391020113760023737896868938103466248728977681665943040401301611738521786730498434862096900528389380509930066763916672349428813652820692)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [15119700013244800852274101912148499959164118460083466937293034831635229494800064021330064356514313,281815159173344405303593612030386641480,41216362206313673940457628393937484,7405832655303098032860191661279645585153106096633852205647,40891873368057206490011954241608273,269408099156990343750078204944663368059641247310125650,200728924837970407901520284693912001111,353595011675925481313622101479824366277,168821191800840131848027118312841203506587338119896,1646036979477994684162901721825529094040222421499798473297419481546621292931899022343204346597,285803329839493228493781202322612230886,16414992826172372786782687032019830715854658354,8378052046676995194697882592084680199474110162602082814897067512783719119717764449546297766157212,297767842749079284194486322639906282398,297767842749079285079930038177964759968,36348613544294680262263128614476705,8378052046676995194697882592084680199474159211439222092315406426245317312242971828609340204489636,4660955911744598662436403727115878674458685051430525406885166937086167291573746978386766444576158039146601431,12688249568059048251726109162350758832836531140563825415209605585869130418118101889506652204938591993168727070871477212707719112948803851288456567807]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 74140299475397673530254537616278068236256045583650121891028324188188269115424384779870225932216517541105242675252353563822307548972483146065551124374787686849341471921572908471191547576891465261762441959680824963410170676213499643030624997154538138598960344974493447057699469045348080804072358445376427928285049387098428831247511793486327713851504079445564421126120860774334426386920580468077927117674601575580530015008406967773070937303206616008702005209067995752987570666720694642983972454259171758241412686720970882477210335203295882280230312701915779757839664754039162149074665970797021537368871657953281170093191539347702402269834550144182995536620508810072435337155203679586909889784548762374755777401485881305971791424678107387264136233768748990884934973550766297121893084016639939787278055667251457972111510063192597398754269649879262296936226467274086358928574201478733115509508011891146257454573856726471493509110130473713288704780659969853432213303791017258027868039628895950346421368039893436817831289308081449033244641877940427727273249233320527095831291857229382507927539567655313317676666993451355567425196970509273115993149468242251210813677895362100009608898786765494994948360368481953824240611312046973827895025294849385148535689581944677911402627354331266905951545915509447536178228035355035959056718152994738810834447533805498942982373976699855289697027182234099301036569990384005324115323061606102175898243264961707568305634328744078106787497412662813935817004265383918185196273319242862517741977148958282507583635903277266955368757095811637076205771852845950907655261549436026092166291609199856147219648369504491775308175360304868390986936446023163187016811125490892128205182213565282204269882373181441760558668967593665737373693905197690201942323509979768834930160563227474062933364071687237860624503163829443874911716943243384496554848490383449071971473597219773073997789156258523358446114236104964291863113770695667089296935153093523494616914293474390473587366447233059823532791097424344750491461690357645011245153260935447933368484934150303063438923311654871143159079297629000370159831042718758740429720386662599017162333668141694777532950942741945977459773401959961533927885768616783445994175203924165425747776141636398363775566751893082536585374696981672325996985187809322736294692545904291956251886929720491687124062388775822856532830353889876117834218848814681779926100087162929828181190407178094923925117562413463812342274021220268882306678114438447042749719824484958452114833574845309875523697744363337401020056518461963949724495729040802262522216723900641381301047127364192519829355181455633135823358946254065814612592975110758266749037568454864709037276060507001898490316077338432514485554279803672627021597204908959980059687120956414085410420132470668579949789515415326444834598274377115060774855719743624049222972)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [297767842154862020560975913133717593101,5467043063247482092334092000271,10986197228342924286786952164920946239588656634132868373522,337644682622678750243096641806947720211,337644682622688421649509459045432302613,134470283546630348015702813886870229444198434118681,297767842154860811782766282090261519387,163707095806940261822744489964713272613484205710367,40242836246231619437187652528806948,2373934754001716723890069369864713362086951,2765985240045063563448456260643141984328744,180786690877146625427060645501893614633,4912455596463820727671933410348,3248480403915305045320213470254,40242836246230734317731287641005104,20897938819384759859463270175318873029470563712379454915372837183734969302034122898953478820366725029376593037562340570528026283781233720,40891873363220765053538114991791161,341258444614200919313745958197302217302307576102362171,7405832655303098032860191580090586048660726147649689099324,40242836246231324307301269463538749,40242836260739172444787531461336138,4575694797429831507103952903246,11330096293040006539402480719477573655202962556,38944762012252443247225932884712627,3248480404358008888690196356277,88431287059663199562113333663126607758584455470262,1034939117892732814148443254439272822407916878587916336343911723554058297199688596152637299897,5476929649892202222477537254586,1101591521132577405905987367026640840396003506485927099,33823013517209693835664193849628613812292394649480229919512736555574519631389423343618999564663808630617062612157,156864157617870762744337563727712853182,44867176101329992963947236874853567,44866938387828230500183356050054336,19148842992262549350840910433328322,446096283949101959950212293,36429713539850698912568583945592008,26611551472501694385977413647637706,11683460271360928952060639893888205,1101591521132577405905500351510456731693201362649291984,26530045435023261973509337843342545,19148843016445345784024781799431380,26449272401930184010181749831212245,446104400660633770826767576,18290305769690205297845432220665639012019353371621590786020220884132911642986553245362705840315610,29856974740725743914823576639249628,180791640716103037802978328794078911710,615378959296248039395663073,3262541932809333280468878842346434647481969729459209328532790415006950,249905249059174629048298761330619096298,2765985240045132897769147393483157471632619,3836087548218650282393803440915119821295820013,297762730957922875883280852911151652081,297767599320549959117363138262976175347,7405832655303098032862185503273322958962461807224272723188,200727545634048443732645679314963471606,29856964829951874155576872342691066,157129178440825475785569305188822543174088672091388,281815159094115033863545688613008448766,10794834846150292915268020629002363708123716863,10985832063388087851360011336770990854341955244258541903104,281816538773349146078086733716388060417,34400957516636542958292661924273410,904032306555553959085484315401121974477038676600954116,42090544034732784305110724669764953647381375540956958471485076443233012783366441899560684902731989803958265814278,354244615769565360657607717522465987853,2955855452891219284331233380767997587309713190639300010023236460441869389047153088702746821931369972220497855653074831828509385661711,42090544034732784305110724669764953647381375540956958470945605084850821577171661306009811556966109912008348507408,297767842154853557047076814216054709522,1041742300027648121659454734575142978405582151581572373,3723877189608053087101741964567,372203474579310141894088338353777876249,3723869935610413561348873788699,29856964829951874786206165037915420,305742967166545125882749791263095397662,11240925983341441521007394059237973753093758241,3723878398533908730527935536419,27098388727737259745465289083919653,30506011848043778176200975827377446,186104251956814728986137381747525164327,12163153803728328577565910284213938512085850501961129139498,30505942512518736502702754286443820,305741506674584039602324779197553581361,63734308763582551654444281892743079689875350852990085484246364667948095317933530313884691974936267905530631134523,24503042582760059558288850816507196,32453885800303577860326058170490177,42090544034732784305110724669764953647381375540956958470945605084850821577164350146305568238750462291746962382146,29856974740725743986867969826725187,350936555684355638941192705867319156037,27098557110553226165562959485934918,29856974740725743986942745207381319,297767842709465203527830141179799805256,337644682622688419878622027969315347785,36348613544294975356118543554846026,354245183993957794326849152608494525772,180789044280397931634582743388680101198,24502874167286566609022247913332048,43484089617517742749910672974078077134029203807572,297767599241321796603224905860534771032,180786690887050145888953636101090942298,37321971167507476194809173950995804,18290305769690326773943983023815795797470847352564507751562723165702561204716911037932548112096606,30506011840789780536692823468318048,244588337076025294150126596262206152033,2552298233192628668995632914035488583293063852365012053074039063443099748293393642211550028061878784865212378583427816804,281811994919364948582176132473665363305,305742966938749651101484358611524525420,265862476172014913714006429475520650606,354245183993957793293813470082250153328,180786690570106061398862620982075694449,41468604950067456089462,455767690506018993347861881,2703702151933648721566110948730,170161630516349590461506159492251131262,4912455596463262281318677257599,167502038204720104756529083238304882049,281816538674303064078745417750848740739,7552976174660364912564403182263224806568370985550567710130,36348583901434320983144962203852217,18256189194777061749956703007579588,4660955911744899035613331380120902538492275121076180113916910749440061617884811939521506776995136772698643922,42090544034732784305110724669764953647381375540956958470945602094983980860954186134583838272264110083572741807571,780531672995944629613613683145354954591426156901389012266290026398015513402283297460964119858473189342509578072419179440834589012645686867500543]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 16413660947224388726810991473380403925296317307515745656714969877153258261280307518938792128419287810304199255489622809213307258584355377236197167639902482409698297826373151632782847947065829892376769966559064448783848222963119303503023671540649629875387243938841489367907921675927718912138561306026485146742196255672605145731459364530001707179350164831980499450199650019123444303620203604208528855581341333370447007147086280022243080641205484053926863697234755323882822953651784073717266174077000767871235226719946551815567782922242682198652737389439972829351976065937634682520243175247437851795952667055942824551503765704858822647759201374560175413190806283523065999873218546273387940932995050425980961470687632807439901388132382125280368732306778097037611551723764585831187339826588125361998671080160642915573533020563263414055434172211561342533406690280846195273378665327742304395049377843667802735641711227517274777424985845561004708372698047433181314797537385888739158455990409710306586605765065345900590076322839336345670503241003939310377928244981097880075362769290593329122506389743210524029125655145583646321463982730813576959738103092951599379637490132544215101045322883673478546151954693785070771971435224689598107598790849794055452886384434352138213473856540449863338315488586352533165860992000041229198328174051658718110562737276481072514682411673040388044692907068604289837872901215534239302328306748219919879314753711459899454619162841531091371305357573652625673181313388822339125220559415513311317283358460612924027440887564165044284829882839591020347585575102500739567306777066696376244567264685409833098365676225062098729524494751419323540046484242845787392201234641173777239819632511493960306005292651933589174325166515657791244458800689881923813985619467533277651888336628022924911838577719719059295636278205261437097872037446974161823048530565778776684219481939112296905413677984271345423568805927273320332617192257073236652326196946056838742003996681516391714054701356748148786608544701185190531086514162192919817339352834226461160469608694740095277926757421596219824897487339335377664353656926706612185367995617299118381270264721300828272956089733093227961544992372945405898988597985056186261513369081279953924762083148538466843361166397438179899502323336557185255900769332179700243580600109132972059596348482636044739937952592686582361396491966700059213719378997771881250131498985425080597688206386109830982459248096421100604984664846779074048441208500136898601477766651293756249005614770679295790153408627641791200824207118196890803764289810532719378766446159765014518193924986892921233152842713735192430469680389721582115836677519153467671048600730984180564006607083742832049392976817295135229200961707006159535875693124001360622558503385474977373858352464334112519743625554342211996256434963050270612257447971526193359107287422009426785683552714203389938144369922800172455595773883625561959080401227662937193254366318918744640362579574860562588393034302744388603772557522819004563509738060530948366038393270752689211605785987210388177043258756956765621246955593115563482961620487482435007597177235325279384620616309920138663854310436389815594473542524327658014692631814221362590170970089953260306683859483944837156583313137126026653021005591958806535817556094962955235020536534780979524138437045)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [180789044280474099126541025832138448393,4152116482333012315984299498422194794631201527742987324631148590079516,35537218124944732582975341588061725,29857420400348812579478538015907358,40242836246231324739686423089126949,22068687851210498055109441380163110,40891873363218994166107038874836519,297767842154864438560044946779058642481,26286993318060046896767398479765042,503998895171625454279821155783007125559468989113801924018223853015779759555034306415284626270963451928116,4128758949245955721460294908174394372583169962113082404102131138535131150914904922125320396595061855094939189,180786690877146625427060645504041393724,180786691213873569667601768049503641149,30506011848043778176238367545794170,65541145361567417353206176399880951590795578144981306297046582924237602656222561387334791133744606130498409963140,4991683760158820860555331116817,904040344814216246511890287541567807235314452946591521,38944762012252295673268945161789231,2308629781919647840565619933301245562068784,4912455596463658604682418626359,40242836246231324739686415571918649,119857585710319015125355296985217002404918193135418,281815889647099267244372945263656181566,4912447133983083493446827646786,34888101777375073651259213396516675,265862475835275876673440246468148993861,11062503686205093260427672151650747025093369670,298012246590901639013241663512709711149239518597539653317079099062156505637460099943526837832979103984817460150902599,1034939117892732833146687228294878625513994714007816244761659681153950282709825289918515093320,30506011848043777960030401059364681,3248491284690277327364642053963,38944762046103104066176495039061837,297767842749079284046912370050229870422,2814868249599003307948738246077946802577239,200727545178482882498184913062997466968,42090544034732784305110724669764953647381375540956958470945596105384761816103467897658941480756170771710997536609,199140794345482287699605245233434311203093951684452,4753995645838190642141626113896,133427142506,69145754588289803814383645336050527677976175996420344539979515196126209613659080017974134875919776727209290604399,69145754592773394393848224391443334744132391036966079384299714013957387299482834186895460486046263787964302729072,367551906770712188408509281501363380081,265862476172035466043487901105787510644,133426356085,4536115777825355249546074103670,54455112777958980427639,27422946905149826026989546490666872,19148456740462739592814643741040505,1426203646406363384273394835322,21905774902143333542426947486850939,32291319492581300620417374741438332,23853123972658047144816119916896125,36835133924361464071286379633549182,36672854840491326993900825301065599,36348613544293942338454814940209025,36347989618887069755918813199605635,36348613544293647046421249882333060,36348583891762914606380709994045319,36672854840491326993900826643242888,5159836853209985630387390553993,42090544034732784305110724669764953647381375540956958470945605084850821577171661306009811556966073883211329544074,42090544034732784305110724669764953647381375540956958470945605084850821577169667464016134183156754201417927991179,32453915507237153225034192329908108,297767842154855974751142090884727709582,5159816296010221388152397012879,4991680133381109799695511461776,281815159094115033715935707226313072529,305742966998171982208312261200453181330,29856974740725743968868964479967123,29856974740725743986867969558224788,3723877189607998975727633211285,34401432943640363051731204000980886,34400957528725801118401359754043287,281816538684205374286563181407927279512,265863855375866753692341680591165988761,15577564092362419610404890259660698,163707095806914341065451069378168037565557275631515,163707095676245912167810699408232620657322510000028,510723871966048302367654732899171827179054519211363329494004936356691504223332370109150941375604581310365,30506011848043777959997407119581086,180786690887050145741343654714395565983,42090544034732784305110724669764953647381375540956958470945596105384761816104132511656833938692622675241137708960,265862476172011286936547585587996532641,16414829489969284127477428128339126327112671138,1341088528850454624851922841979053470536624866415878051,4128785829737511454548851788284742897008348956235379628828810301395801448897402137709779860619795000094465956,5308116408388396331776202835703656451886129062,1484759985806680734566151157740958848232116842340294567,204621648525601571337586618223614160771671452458920,82974010016123580848222049093351818510564160959655443806620095702851163037773089941112606941330076482682350575529,9927211725213494029828891850920135433307927866276320470564427722931707355632848923325966754744536077648895914,41657524977319448158416254658033963592196535984043,134471621232004077869323773377741300253318184116140,134471621232004077869383223513994243210203210653613,32886730854124797821054468377034102546341315059630,7798462018418515790941149365349224468534802172844772918248614831565300429657761833085601195613723997484720047,904032306555553959089378686600246694100966922827079601,949715208464552026664025198322486926836034840058987740720252852000433541865053044470101887120828100878258,1676260544721728074391595157167801099542558120644517812,904032306555553959086863776766251526758219632680902581,55635704398676391731127,330041766593454182076882872,26773830569670458128924066040618937,44867007741484650152229848714682298,44866938387828230500183354170777531,44867176101329992963947234995576764,45110396607160740651623356712460221,45516044799233774060102301738180542,10794834846150292915268020629002363706244439999,168090530201500326967235255770181145508164921728960,110355506171332270396682402819027104447519955099585,360820050377071305671531074153025505301692746704463155547740039372405783503348195119728443484219886954859918700371110305533632450,311403554966818688205827328194959026413840680643080168539774617789231611897856739281434465986400701389586714728115515300952252355,69145754588289803814383651304293518664643261742574040437843685273097891302860904454154230098550916463456929554372,2373971973440353332822661843203198518173638,297767842471780716280275107762575253447,37403754382630836803292421624897480,244588255886965757657746647278043045833,79971636850143042208563972763486761979297694679326724297093760161884597134799388135313319257303114839069552648158,41216362200270815729815558637363168,69297052111712772907757668943569066792671093469659385958655167640423537096091317909333491801855089313375349481457,512346769227245858683143959569520440027866406267653075154947723560553950471472667263528637815162460656480515065774422426225429980651592405598839812936026065087607447551]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 61659557638357905762559508221235149624205918488561121252358389134235255358440984521791783750837944783772759860251617001370211229264825425919829590972308826031745794715641802418002644733402732145831597249741741082581964118348270996964977791190765780620270635895201172344991726696675229218707633012319452823556835866382501347423736473468621109339164285026619477581839692235363084945052913489227711391747267262510910808275589334896373363853636298715675364672600756611919939648983600111341458686393913465453442042053847167203056039958756888435398026276791130110961549057310050190340539391302920356131885604665021962150688609977674316777889886565062775332162959611175904580869036539352728925528753097632715064902932426779975759032717720902463745963953055047999321581029816272961347985794254972444393721204624705847803023853212110554620940375724761031551310778253910081669659718405804241321876088355062285733428634983704690518976119512983092304665125861248904937258237699547376943531743200020106193224222956915242235604117624966283170101487249837018449795802710726871801228427138225537792094566724142051539539582159552340939505682198668438528093092508720025450348758990747513497770024467511383422116777499628528537810160532090625569965616636581792804475705779616061717497235616099444818661967198474013557561051573976966590944599298389048908373908003144042379626499672267750152432126146266766571616805537458402149794933302122420355212257874788688135927372525570452899611447538392562089517886995181426591421993243559840736051366162058701390779560132551858483495328603073262382902217138682840795489176010775819882572731131727095852744371386908811859056179047315184610731479652847764453939848464825495857915668058232127498020396185359031746903048049352814953989127932871451049585864327513242612453509352788184119611646239327231428327819600130199521036096000510748977557563431366833768223209201818664262021235662845512246696412303452304914374449698178797054516999102017777260432516476263601080278034366626385296794473283039773295618766878196536675789276184069371670755938043800816836441039640494237954101601930041319219766107381076140814576289396310214865737353206099313398121897105072680589073748388574768808183864633971682144832055344711171387394496495666994873836085551967985415528916763244921982825404410567487151026477809848826528633597332504926235725002367727328736918953975419027691876950811016998097069622615338423198816565767475327226897980322981439496782659654055999425848957797854033943644683179496604606661812828338566021792283052134588033935858571264682400359376423227489091234330129669205134824094291162759320968001151251428807370361840614908930132157279141976013926079212771159335693221052884471468894755742435522171345173459854576232827350117691568956943003115051994635381575753716069344815742999239772214329757409897703173388175563281776924824849966251247832751701684836748914744112709894885589520961367673337187792375022095109234059864738954654649622828575140259242021509845066680350385122416785733410403996232787335903175187059348912157950345279249237189635349839534149899474842493487015213497394098311933119461782225676288313451075498455341793455798994051749676491853627823937054409764740266580180528163893557469103143943844645970056582635625765459980532130141752323705509215569880004951402318955303383658130851243684836739238930124841501138611311603715168605320347365754647757096066755355182477928165800776206192740568)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [5279133646005376947520297607202,40244866486030377999392624142131246,344805736732530969027467056494714500279348228431519403798405746231944306781098959570644570335389303346792163570720833,63583038065827956744964787890786264568128191340854,337644439134734347909319231982154948919,101210300728,20562681030476284770780272601142349350667854147,20562599330137431705798648225302366722628788569,40242836246231324613532849448198503,244591987919674398055284646012853330280,244591987919674398055284643804702351721,8478221260739914251328528179846584559601556099603951864781620408254254176288024769923287548535146,194750936535881156862761511874672274102826211320174,3723878398533908756912188170608,23059569502703561583224357057891538744301953405,76360514105272758267020817682276561537228075259296315235075624862854190544323384342195726619665719652853968118142,69453588510943374591695605360215518739551895262284667239477665788330245721003745109003259538456027519,289786876145961771415217476801295688065,8478221253777267213504047140366522963978139946800147658338355456365672234761859951550246017933699,492563259969010266074347867550361539771182945214118835110889707963992879288299520032765753291804255017708839132832132,1878262562831997623711443370316359720328415538177258101702582092451523714632630992737992286598,82955772295,69453588510943374834455109951319770239413547890579826462501767074859046703635680217803319326885912968,904040345572790037725815684016616482986428676125598089,72151925796941502243122447248986808283823111325498068213317551028205687445785254437408877633834853531054388650378,72151925796942049122553237875042776417424615921073041624090949489442562690240262022486190838101725665639427842443,8478221253777267406212842451198183439886705922728722212882639964241342051290500581376826571596172,69453588567981377546883324561424286067460080913978370237313783113182073412994204100135403747037782413,8478221253777267495152022493823019918510182189245599935555232248515699036472624247954851990970766,69453655358316969602102060311264142470629848945790578633754241563239401201433442864085904113690321295,8478229413857051953381595183549159071903368486326652527861344188283095165623517941896187893358992,8478221253777267495146594739640020721849702299323317689874610217984497135033274673704481063018897,8478221253777267495142976236851354590742715706041796192754195530963695867407041624204233777717650,8478221253777267406191130330132828235753703190907032733213112466189778040549662021840941074194835,8478221260740521350193210153712384430092470903500415810619040987139842635221571128526283911307668,8478229413857659052235421649048960549073323510378551982337520706106279821678365151998442400227733,69453588567981377546883302849303220712255947911246548547834113585684021848983463261575867861540381078,8478221253777267406207414697015184243226226032806439967202017933710140149851151007126455643644311,8440643870640544810857946681560525351228461413293667585596196044061389187969099092095619885828446600722227608,69145754588289803814383651304293615012708206061804721409359006196595470464153965463776572420659785431085773595033,69453588510943375198779652274374130090956767160772865733212352104934876874938237757920884303295783322,69453588543536945830854666520277772667402218908686355939620209132824165227276951699172850144957800859,8478221253777267213504047140366522963174474765241421686793504541775615693925255256051210099204508,69145754588289803814383651303929364595415881861007322301829596401600019181831689303541857593833740877609797001629,69145754588289803814383651304293659476870473191223764060617249532752086119828077069753163572372044469727555330462,8478221258750742737331007152823125572028481663371930605719887082497673774546498414404849107050911,8478221258751106987748299477023922971136011073166926057002209358657908489373324458958325083644320,69453588519092514114796363895035111988250369237935476776767637829048342656531785040179520658047345057,9321347339728346045440389003089810924089071475953021032874087232160050015607433596041704327838401440065364386,60127351070439651250991016791990552268961301617548949535121791846851126270066577524322651677573830554128652280227,1030352034990300880231622228701093982305716426620646482434402958873997791046944536421145894538377070485924,69145754588289803814383647823031004608363978103548027032871368829559030538394054986505325320255565381993926599077,38014753283664960828738017883016169520775325697054744501996257749818817253408073749292854199775591049487213111539643789189542,8440643870640544810857946681516054856581451828521579100814617224825772788155206713286122265732782526191215015,8440643871188158495342800525410066395926714059166942535478481822124940991418172282453967503947414375439114664,8807603649746570026831110505928510139024595628670606641030276732700152969933525870558691490789787664168100265,9321351819491303499389703042298954028869430942054255659757005806754279116587226323047472924066862172706283946,9321347339728346045431934386565114985658590039846737118877377401086156833787789678598474374501468572898927019,8478229413857051953381595183549159071903368486326652527861344188283095165623517941896187893359020,10128658852009237443404006848013583732658347642231924215929652143543033825901585205277343024489203066759913901,60127351070435823495399718353567865272794889692114813673089329284591587352678185163334710401319315803850298991022,9101175952356189843936488241801693868669977651832700374878168560182217018670332808167819314127882854418457007,9101175952356189843933504302383235149148383125920767388817005727199353121067092575828360503230139342885331376,74556833401701907201527711676839654037840555651413315977663310540005639585601371351075118635307782945343371583921,171196596302891517767242298690519449391383943889631375427232048964867663961675372117380078882301476432345734247893658658977689125837170909618,568963797382029457682686297288870092377832405407090487868417479056538914625610109700124690855482626253235,334955235183432349224397296469678596828087340312626915219689239527928602687211008383741070748125360577949234611986868,8238815992981032291951626923834307028017541611071878674715803711060516383860509992022467009537122438331081141,69145754592773394393848227375443543123365121073327379643663836055544724890690055038503500026257229063145797034422,60127351070435823495301937145319708610942913072827019402736473390966934854388703800533130271658519266963040084407,69145754588289530408043053427803149967560639429735630457153590661328045944897368830608756276808524062781912228280,69145754588289803814383651304232906609826152028338488224770771230762895250433586103737453282855444672173110829497,9101175952356189843931017564650987964917723083537061312817607217651539512147134504377437775403842537756139962,72151925796942049122553237874678281416481002638364421435911711419715749209928861523471676064264966546613371773371,81921826238579456574102425750099092785659848349798169073861768379687579777574845873757468267650085055746952765884,523346077346693185235974433724367380031812176846234664360772211256310683717454252604648887228038144116912852450779581,492563259969010266074314492752925275551145522999959935860304366850642286150509166740099130247922490020314491058758078,1137859782681682864387399245980472558763313403548037811841462610667942073937465193686296667491136648094143,69296061318070919954089334234818146296399212038110858035289423748720283616544439826338511052093731894128009126336,42594327971820173748910929312260552,15386816557235698170065789170506994348320013929478852399915588458140760271144531750552417704452553,2765985240045063563446242651354296838136266,297767842471780714951839303084682518987,281815159004974887521045105129060311501,36347989610424589054654002088649166,68034186465737565315535,105782948151346692138298502920256230087653898131130259808272688795577634461019451243928364760414415106124128889691933833111882239828862854391429404402175]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4623263826232848187346278116060824919665279064869716210673331486606571918215684473004925610287805961489665575653528549796536416774597372130786608715948027835905833923397622436070194998475132879918463923790863879926564767043604136003359793000122460777829951150097023199533657732657947484452423361052063725121939315022894987793062723143740654979899031137948868639513951796715785453545718331796217988466934887300822517118940298154793063200417694866634231923400701463329291794771559473292942317756077793738337202546694184173921459643769022591538741991965544812307246553181849598228807024383714895344582174595474279861808760318718776008970334100817418944868433102688830696437714026687041151062181362790133807972895689033941790155159028090020885257785070643683126305658057870481433359801840727122272921607445348387594036759538042467612449279768029891612636049545786381768580004784369327715935275913372696401326089368929626779227079711660695136988561163827811675475551239572416149588424267811723577231514393527778044642600594427821234204666318196428389052519384049651162350341951556415774186996409932397652971757922669441602673904295288148552627650577795667286705918481444498106952866097867590530773668551647588058612211032243390899767067738968891221156640978438567836845821427323660810853558355316445419711699554372346744895924943604615769852921748291782757825245112706060790289065606930098408470054287489966408341635044331953992785045456749657828690068633791033951600772912518269941254013733483012600531102967673488174523110275754897512723382905443027775256027895700272350048200884110083737484338971833068786548605777136620418875693713300360643304265611015346518464492904020276712243473632811502483847021882802061773092866537352682819120321380729272551531710694728827575671595347356596819311003122704107249892161070228989634838164012524377461945784551642329330212227414715137974496593006761260952858757378019427248564668489177661293859465339644164386087931753499851063098650732512162630648457780742270111198007802428547796266466622598264311663939479179868736164370050011480980504628579245827139164516203290250810948227258653196836138369337051234157300216930326155430990906824888336141857626532895168551340718622458367954226699939916757996025109412881362319133007040417193543528867601943891077335019492256437518261432880680074668419648355219309700480267912085828568275315630364319700832865783909856836585160342596298957832591563080420186922716984702981246862979928680121889562916132922417839478313712962851276331036839755486743989867133983061877619481325415176865621307863071787310355237952848105132489642008782850736235295864569657624881986413331319866068224164906083009382557061893521750961529515696821269206030183004726524177719498091565662331031917952093400115495141497031407792046641484414398976621590919478555933891891713257072770787339035384369122645281466317383995680543097617876773018360757980379710659573271408045764804526350377658073819083606369974027410132085646663259562828431419276159765197117303549843923311238458196110863061008223205902007171900119989528774471595099995944892750685723449894415992176964857759320)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [30506011848043777960030401059267198,3531181046468573891461032419660401913398901177104222757586,904032306555553959090758058831274533177857505946247902,171958756179495750593039165057711568278023577201476033799252265756671332170057214948533352551312819101466032706768520349191611123,343611197768401637835107399367546479348,4912451969686127687807693792012,297766625527204495851613866253631890207,30506011848043777960028193713595168,29856964829951874786137994779206448,40242806535669791468611287131792193,2439304196318859242107892850015081471157059,19807908104042751774766188175184172866321373056759952650316240841044295259965069355480608804520164622616266958901048126026658621652312900,1646036979477994684162901654425662426163637900609027024194225203186447251318589096333418800041,74556833401701907201503267245123647615499045491388910548273733475307750959872756266678964584995999411309467771818,13993198309677896478891597806954817356195290517238863800746623286470318469721430979610995364868995828992090326754258529036294376776639403,265863855375867962913309200400767263660,12677784910289846429638084923984327871943195912223305343933,1137859782681682866874015428020359291712676219216634331227752028988829465152294799634141763602410150929350,297767842471780715985055144992405726153,42269215117469833962630544577700810,11062487351322253089309488979098320861083542475,311559842698841707422751533734087092180244547603555545972988532650205557225422373148508092224122018303020267879900108,366309541181893057318069199,35569520300643413926864,73348596419527750460369,156867321842132405853503949265734345683,568963797081648130125786848845409097102253154393050241869115117513003963474998397951610383184074201211860,4660951428153585317336566572445592036081756559407546356868994217975914285007442402836363472186109949124912085,4660951428153585317342534815532926768111821943784415736359994687236764779892888205273908212194813825607902166,4660951428153585317342534451282509475787621146385308206950199691785482457616727970559081386150260349631308759,4660951428153585317342534815577390930378951362827066994603330843852420454004494181865059924453852467389637592,69453588510943375198779639609614369759497892707696380407972430653530304070501545942247633437797229529,4660951428153585317339053552922522423883863687090039248722627650796839019982410934026807807974764733760906202,4660951428153585317342534815436578703167502713103444221039071189657603486831878582931586103325846196763861979,4035078225666389002887671131834730642056426608574393128952021540484257320171364344474599491962170750718420100800686695388,568963797081648130125786804374914450092668382304565460290295881896604149582619588453990287519999670199261,568964344695332614979630698386453795354899027668000124154893181064807412548188756299228502151848918098910,11539956790182905065555456736621460414330620554225869735477253843498825207893215595562618195881471474945159185848432071619750265847129055,4660955911744164781918605965461037425026833466442650041189853636491191315982462932201513809638445885631341536,4660951427880178976744658325067881620545189874693463530944459419812245523296255037457764360933445521746535393,4660951428153585317342534754824523886057788477551231148125028854661551059513528166154770407854054912945136610,4660955911744164781915621965252658192296797105142390677067812049153600108761611324161973598673170704137036771,1897355630921260209928590377573521459020425485437194896835516461987524174890148844,168818069609390746951877400189018272220539120788461,38483182627596004222761575548951967885898808763066689565292633994604441083176171343550608496385968920640970925040,67943300785907413950979450247741550861808880652846964923420939961104702415156853737129694382076134502783328035825,4559597732152700545579697946860052671864760792368191242607220409906031687158570677616001586210295893980432467607502824435,72151925796941501508868752523511336287827756280413077986276049583072826831804782428119211913115621501711050449908,21156353386433832195066960533841302512961409382253275332696233553112624388141610821797401239528954072992532433482539784578044,684648040176453510484267861402467658604072567957089020452155609029735389693196856370931448845499435995849935955272702,88431287059663199562053905286800548102070016779263]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 56519636426577512693852599196789379546663559887632566209516170548872199651482214408371257399335087656285569831824038657842111989592729597591553671045909871888072001931946973408783844807349668354639718668467349636011255326363091852699824515210969779620076563687499631197522603393528303539109620625630003593301259392373901789638279166554996139977609075263503853510739405274405591070405625576462980554537579315514934564880407216808362076556413455892043546735911247039361636072174795844272654365860417217552948134793494637492779919325841378872057966318898915489528486797066512428804922913457824641962444160130904947252419112265318784994543941516759972220354044311094418243676095183297289286536362282557535610204012748719005258388833343610792665057026235703976432869265644565671190080665105863955666977676583498079089431572520451684861479300116527055178432959232097304939846085198254443815984862226182598130230895876756935226556365550805922874747825382047322202521192662428930704178111108763258070456141948890572995067374240178768659244021612204255829286692722148107326716060085041378614944380254879686862074277159465239796971594634470053470499468761668673781605570525686594656578524655867922173256930237274118953136599852362651177660073207119719645905981487191442340768376870977624510743559067055707181050063349310163144466885871240640497497157194679672742420855329206323086786362390213612482983495220753282545220601813912001343135248259127467283057112597552433070710833321670548658930367819923486833663383498995800844106078243745432677151269055187351051753002565434645173998127177278741627787233067301987215400324338834840911169857999419355269251116210222118262410106599408222202244108918872206890758477496248593189661557069486071429439055501978177602555260868376043162252785599685895622927134947691276484921946721528036650901330290545762413545912826969867471944015184904629296207013763602807307593505960979554336078457202629154193555621068405007766577824219772041617985791302274849091467876444788342960471582677201864475227090272632035642376317082875793903432742696288938336653544625664229934866389304573066633528326667345053128028811326011748888349927413140531722324499352604015918350730306146759677811009574305006846302756827107124309899275232911240708030242901682858246639951361955886492281570531725426557001383895669490820388951652538598152121419290802763950655186842745804168215028687575536203865916902545982050520112948432026502921538110804198500447488843934937772119109820814423389576023008695903795610172798334751365703030958946109478582691472041150554308035375725101674356518968827477960350337624458365923106434262248307247322484466877354241295378458187735530903452415437911422601910591237760566574186827096035316066763294179414632866678808847254355730044930315282063558279222060281450914840516708831841703499382746938664804910752544927539061162966171498734939719736426511066383292866295465802743293378987511184050932510531657613094057108584997259616283339443582267264074619228784925920065480706141085930900243319008597356584369)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [38944762012252443229207136328721434,250576191337165234797173398032475235360,2024925671440481754628989176652840214593930395294203687533919845508939487132779492786210710596,568963797382029457683414894462472986226501796033184314758093861320076975206594415235548774720203502232653,1005714842826345033913608225261610241780558247118397430594591750362648020389712856096129447593675008877656,1372155425592685787500090389076367903335742,49041648101805470216246954901808430552911119252748669475829726366849306134248567485893539612990770930192190236674323043274767057817390291326781875200801186789827961,269415041646639487052476478322663701749358368716334459,173312846941662259253564151434692410469184291904023382528416676362021084315353680651255874889093117602972657998862099682821252548,16458891953818143569227199245614054489710503371,11630828274860332677990353733125274885791257240208938798678992593837021293562018586259700164372110637438833368928266685181778498907383295]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 16687183170980423219022284277353892699368195680518840408946296173849679333322134771684453123361754811987465720762905551403439673231569713575100534400200224628018114927029530818311277235796592820451737668032548233925555575953264133662656397107732080061124056360473090974562728298561951696806027978575164416349253973914152419901752484177760191923077800058789325454674769318661366191532158446113444496569841722539527160199542832729953316625444826901979281624645156413109530049562743466466870666621544899555093481440480548200559604011621603628542269206069418695660532771380538699060794569542954804139744458316296987270771254699133835775016439801314061453594485017305871193641129699890070768186812237502279849009321432877657059089433566173128894921012851962933915579661105847599444829970056212627998933306172741001527221770931690684365346657907364512953000381360978176769475234049106919910853267660559344266803532718285562447775820195946177370331989543073700956961339875647729674178589179323001562138312429018895167761181007011434133430720754715264695803264650406144998704769925147401856161921348069903784538590557592955483353853431367479562451355900125950172917409158940708238983174286945880696111974270810459667890576823295258017642756853030543126157057693202681018187418713370259260414127788726713467139981879422342252065018674352390810729400981907122886144191206433256059010106516092746783696907575820337241979426939946625871810153108968649942955176825488642087098619737542817891833482133764151344757978431052981880254269436833615255387468872142939193426356798341550112871380101800574301251820788918826016347845170192641182868828422371137511809544518734235865493879679718595750950225437949699148344989838442427024412008727434345284095427323291037285470234415162801420718267878831123889866401824264964043272637431451551687400706205589669976234129535582469408580657529435130630810792747328063654159085848964635349172392589275135491729865844941229685954775704587230732302499854518794228216182588243289708903988012583948942771816431123314115398979547598061026499465450096757214570147755007398582324216450897922253985641916845339799521670012455821112112341323250530821570564730128564620989560447392378972934924114823210802741453607342508438995717820380608886528746116174552218244529378640452773780971874803252652354310155329622851826452001000794027533500050123379856715571400020989226619439792394672235194382964223838104517410388404182490471532732689477675569606733595914904621690311785077725281671752515836681437398664678845519213451063065917001349516410391962068578436846810614866873576322968230173453672641241758669262409061562477693847028323993656320104982493370650278334429068471627179800202181822491658048400831507384535871934972153290637859968099618615832033699564960102716924482483906152974)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5618723658711784146805758544751913010945304183958302449041670536612156688376415698850817063141602426405314627986950039049,40891873363220765215667701577131530,40242836246231324793692236832843420,122767925149708776139367230911071657197226248381128327228725067289571104521101436261982636958952826545,193909171178641409367149291331366931963752111183304665916246133467235300467699200722115595425405690524134217951234412736143181973147898455800,10055271368678174151532452288432073519220947217495903615302912416701839301144699461941100765656820928808593191,69453588510943375259495447756521075104624034128790275500782295589120492540983104614729158288417597225,1372178022468614138323484671484165569652523,76360514105272758266931187104367829310925359829194879197632065709368247420665225269811890381974357942067565537068,676028851321005657445354193301458160675393865573425903230578356780840310551489999455836107128680126065150500307838766,10293795224741141588737988307837570962143865780094277528432705631209862667937731434800046867749747066323183408,5546274849882225553863759472433,1419778842228910788348532011230746895194546370764941647195945630463986117073237847267474948133159247504913167294578902008158325155646,38182514079275920025455618457879484900509814946745453858301577365507949935090024813900271767922500375062545278792,244591987909753951450929009756028118858,89998927832279151373718771348941664244800561526217110967297868,24989711411647997950219589423769430,38182514092714936693026620199974039722485908774719064111871291013939826435315598012363534967600939895468958263127,38182514099435811491241349172466784327870690477497267643809013309424135881038617362422937577543511772725468309336,26611719862572986467047950613260123,26960946263388258379163166408302986595529223100137280187785806009695825087880553498416906516686773586640396568923427209850488328989192120936020919842728793408951036288004368228,1306821211143746760271351067943078090811238,1350377354109706111757177282031937965827944,2562385144524212935465091615066137461651150079488381940523564803054566537856031733220164966334069696445999097256255530869,40288013329350044788598,72151925796942049122553237874678518589438580532039135408018499138421008798638967261255377485990304605723154294647,2308629782568823608051042648757317378779005,171958756179495754952117687538032002598400428025542614381953615478536902217441420312012481283593694138497137963273308629480089471,517868495836880282232735589411899522508970460566366083,38182514079275920025455618458243757568882289722122285592814141016861173393922060673856015265156005196108014921605,69453588510943375259495458613133774461434846318861824548895934274958796307620648381539149161684903823,312791306084509859617805076431674262576151442670458334051853609385117802427588750374532233448011385678331328608708498,1256560238209762653663609768152833373100889041520223056145734068395403370558218676084308621693391426660250,312791155337428336848532426406948740304977309000733232453687763529789559784843354371019338791455361259273448115513251,38483182629838483195227502802370195340574314548360195218900129962853926455870682710364886566217233071208273127333,4697654129344914986046897305144928957424822027662048368890631323446730810465964882867177258542340299139688359,173312846941672110506683628517698171305147122493374072650891874845512943313899994756888238855986766756964987606882647573534975969,2562385144524213000425071776971596918533923998510932901395035978643582478089873182289249993004580752959796677548492040189,21156353386434433495360106346863293164770051466909023684985913320748768051783747957550691740474572201553782923587901636847615]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4648828005813395222955563648923440772928422807724487044962826625770162815251294449101686988362886875479031923957918636886598950177660034972844259875511337320730731736400645626470201050478804279842351985608478780432588473235218614244286149760118641788415773074713203303457960628439965184489316280863560527965824861797265327324190674120395647978566385886700619307258436409309083958005796288704758059011455821001691237449719613420770505692108439077966696892360232790608889056949494992270135234674121942275080748762661056905643956086958964260873204340095709204279135468659980471261313009559955950943403920373364654170629559753180016894695550058989327177012033638537225436190156679735826786083488195677579784939432307826281471907561543857958503459227355471227943020197272676665670361905659474415582639091701855648363676405218723200403155070945907716733729566274855911192321804929456897233094820526689311068029901268360746737179761325755930732250763566195130827173407692353047810377441098040464019547452212454189832880626817633650717185158522074104424473349300759642127542112920870423464910378159567820929291083000694308022428897119346148628402455609337524232743358373951495536385311793445847419307894626929661897257819986997816980870432183358081964121287577018857220742775781313684292219720545358781667629865089960937060705952134464809554658151245967845803478012336928003767445443915778250291381759701756572097222834291722416468107755007179090705396277457717473008751089088693585207795382655462088003365245883873133210783479102152317795865771987300434503176630231638849161028715482707017592005459757058226394209074664074596202766991755502992054828524744317131652533180062120498075669252294118913771567372115007587278474601202240801122876528122462092059599986573470393852637789827511175033756170851352401444037655533753832211425925184860035471724821780558461766817676851564677461123775047701668344678505990355665073256290433710989386500582920113102715688100942230995032716179819938371500444110988649598821282465200104382077807504124415126012740663867942906526403558762662095929837646013585150071658111757871673864670286608861692765064063618885997351880580015160724629731765399488565552591009941263319821450827920206773217195769679463113470897126282111202748117895826445840603275603198474838389798513754633744772523710058536499190689944326867561483349497706542527627647958826876487015076676197497768264760988303490306004429951516347625787761108952944991765766575890846532910233175936796439611082864608219618055062168683001751973351572257203847570897651210942256126690198848738924559119531280736082771186853579538877054334603970696315705815678235738767820279225736833373131129472472615572057994837990128204788321997268727906737042962945094299952479636034790798244751497084164363508700905366991335354355847508857700628375843011183893828573355298319549870730769787547831395928545052834648845416236950508784215032379348798346463453118848)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [281815159430835933474880638420690151487,2351395859370721287521168065782546950905565991625568787131243834736584605571377913027192615510587535803478206213792446906686783989878,315254232121984847911298947357585089482091280576868894757897011495225320588350615487336610210510042731793558592923927,287035627364585074915766453177707200374742664261578098258159924228694685187986328884495811408977188727409394420043736286769555746,38182514079275920826532245330892332239918608840461320604095023588622193839275792097033471575529714363586972854683,4660951428153585317342534754728175821113469246870862185518871453143299605774604105356364933633229901181069724,38483182627597918234027904961430487325725571668242684185946133145193311239041864840654275958138772347970729912734,315254232121984847911298947357585271644352490448357426362918703556670380859893253568231020634190954609026661083097506,9321351819491303499392189658480998438730866137533807989517993998044000522337217154237953560474848755315747235,1408686132357771769513258610143943769807483164270517484975935126735953774712391654878894737987841535086975516821510165236733492439510,413071463209373463175251540695404183859647853292214918422550653408,94535326075083705023304618264978942871657693853319817108872073704706461592833218890090685510458642061589352443855683884947358487327256193535]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 658249298105233352939603190942763856766985664761747610188131806232409874560142598074388258150658144166356153139274358357356961469396722045115279589294021640863568049962662988250645256534870271949342669372062155193817584921692091245018529952304704975714791250517774937794215604588193326174400704883011459868141388569544559386578459147960331033698360675516434534299384780712677621029043833633234673038002980784991610006100258870866435263996595825142303108221221145062113558973637694790156241517318491949122384659419072971947491853693862441377228603178817295713436280093390155113463553517350428806096355443950747967725278768941801176777055947870974486208538199273022243368513982654933975308638924831304370965153274650452341606451575780770242771713759759280969505428388464065301171743676088086234953748216055891191887886300379038122534671164607279039775486842152000091024179160987622784599159944869759816171725779394111220324461509560181941148696435616779465068469870727072638806786685760472502164716460541866813370444798829447825699325004572074077555653769097021142858025505759178339355532951811611733091192628061221298064875192226094910100504279411860840972192221725895486840695047925341711332913561402693168902288878726440372830701587502299658266105275740391878028970948314242471601815272449251406298745780198285931274568259306957783486524245476507472442984160241080721904976911138896951617056450758018090353361993247819060675948406953270947880190791856970457649984978577287832812102445575745890041023481626823307699439936492431884544296007038151008231010994741932435010510646828008238463342108466346557108459086877346948625075786973054200145954379337774125294688023572648832831677354639301131242043912724866815909854647688901183257782585902571242298689075203918764546577751751558541010080518872692257085819577856982913859161888170932049325327402160459386866596247028335846181127496873148766662542391080362850978730614776764527995815441706267631121510505516443950331689894176286052831594413534274908557973224482411270869413708428185108556645899891389572402007306816386616861201002965826263234356941287014251977470960142987929092283511047499708336326653567883851574303484763799167401644310828793605009494243668675176086571664509440470130175701898031371159460380097618942319543024034942728675655010709059377940737555237632063805254581844819563131232109871159658605594798530623627707260950696792832136774355445652293043684526983474114301013346880736985017223279234536328436513692654352769105569267679093192187374791032821338603011525433872253874592848334570647604982628504304471501116708616926868177254875598012410919437908115207596259003898624065980587088670336696893552415847190032691852344746020266590520115808141663554176710243416298210865906446239861640134802026877299076157919501121011953491440874413774680924036)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4660951425692861371978068302025305785389383414775282624230311044185626549802960295934747159209380887228689205,21806581507710352894408984988924953010200550040979891521521217689658644408967515869791172412499160422302972125376344940653112220104895294,45948514295815562727652747820488204783630813258009348213679010200213358123655678642044678631674575968260305404953328894454593,190364379786527528689797573576860951731489330015042,20398331479387779908847010601078861125096470922422032721839494895491682965958349827018588534915731800064782221090062641087721858146610017,92483874418582815299837389325408553544999554124633095218849668330552643371958260481607969177736587103719549309782664058381858803232013641485496508066658,39665940690084459236939731543635809684285969974861407489246906575277664227710908986439838957714302293336675475676420036996006,21806581507710435627268062768229318230704865361053076365265545571950151913488996012730996953799615763285337817350895078621172993810869218,804520856390443554711982518112856672215072064658222390933774020269305178080129737420558134782864238411976094818277515064467851383216716679704573673084136433,46826408343810957340045810685576522707461300697504187082835349078561827830,3925333733600400887511607362044660523897338441494638329261171900445980541280697421530557123101952111243114943776548166571277497262768720668245091771497552491426587292576767]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 42532550998074165861765559283815255959605784834456041008748951917914066020246571242415679530926742887627854200440545737507278539868918505763695460512934258328341043325927407277907492867332112846190032457012490362379198515724308075896969596985333896582660995939017323013262352476776885861966652196506381234415920642255547935737657686957722955763278446175850317280948396770557397093022992275779203535782396208104557546564212501782673952181755950158123328731421047634619911515592470264133625180468444369616189677243578940378272120677493720395569312681644946820022752881988266395571331045856423706847748989261374032735936493837188516705508150443083483519080989769846972758422232812789374882334055609210886433516555764689137961434905888938900787959715549757620535905626540507344252380526350355224870961365384845920508909438968042648787361349935828504456573722662251460526673925795807675135239476137936493486709517008207534367721871115089417131078916166500830975499596849701285491027315422903146299285178051058897038077530691389265353432745865125443515334489002283182082708577750143558418944614669332828797761185637523171411364795827317729456539178314022892210199972409301971955974158714822893462117428625310427067538922167303808444278291780032467410321748186002155330261522985724982238808374990791895588459976029393735294195535728861310373725296232267636678511100062001280829866146622119112066325444249265348595373217885812067222316063530436615404117488865122816918398705671427183918149264700792162142432697415612434799362268649233198703827413470843144303974091057081192328315605340674741477915308479290998190627871993719357342107241040560800137197620255220702898818566320890474752803733837500267700349835068352098229602961429114426346344459849854423373025432590779399453128265965216955370867276850345483385828626634802459421464887536244946118080988379315486320410553793270742508982522486730426215079058515752977283259527231730522294878186260082749573140543921551700507358122058576939471185383127505830788318239180391840043836811819585565382549531893278108159515022295965217100540881764411607224998381072182749440584284948159785150426683676806560627439842373648410879557784921987739874937232425805681640493854620022255265015986077999427478454144954571638895888355411651380160522020231390566633257342559782406600291751344775258767521276744346848514995822328635704740522040732498423587285531592115983953612216761283634238594002812585491677950118361766463774981577503715136807545992362606338126608536543812818236111025664886038607536589790369561147924945009294224675802764647347622356904316131110405041781964994803085176390966616533616189685853878617293984093653382058835874658601098023498575116168062142589902860489233945527720571704736933962953441295927725113856180127927333549471711121902720)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8807608129509460633406830324155378444712656637028888942149630747442284524034386480354406601992193082155707435,38944762012252443265240331392658486,8238815992433819035779769116280627923336844225842976457492895962621680126896105353121980568214294456493517942,297762730928215942750962290320453151946,568963797081648116696541540774572797522437589081255333523406479783488376315524953930447446102967484263631,9101175952356189843933504302383244196178350382089077999492902187517181008459168783880509380032092674164108496,11330145295695090796410666288185233365271653587,2418055008074203521659898898400273486482754295186622299360833061211372585080811398100084672447914845607562334502974032899220072148185,8478221253777267398780436618944591728645013030779083505273431046274175512342749246378771151432924,42269215117471162128203851665419598,1104551792654231762367536191689183026677373261674818931,30506001937269170889537469308251530,8220468003505497945729878630303454169275019461146743483342734014503867528642072296297277751668824458156682734,201351046410690404165296048141811195213772577258014328953656649190067514068112426995992077324140516927909344722166814715456608902793394236927]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2692999216391231309294526676386671457171000027866449299323927486719180321514281277135440107733947316418386958643450885585938829451366175989883714410983779457465290432898085625491900655242229887897033164978341015473517268484989419591053013275654575402337470279496677321530607300940758091057335572123000765329261554703834661420018630953627099891363057506401610007257758665018574554586013437877294002006721020648570347264421354061846432430640854449232165516264618852658170687006360152023775916931421300521173362857446333591552479639753702332246152195215792731914653670926197350132381601591671671909008349620524192261416543844902572153186554738192127539159349267467897896951552914053204281799064782947126503603013051323092021998684124744010529148030325063351015815825130901316496628110306722195714543321362918308242634326195946591473972007700171866989713786838206249382908447155295034830288149381758995915013260691286282834640062832288586292903118860388188098707421112194271578289012268776932771061594327463774865105929551172384310451497327967967074623958166183426629365694286960188885276887941489683276597933641220636268919734462986302125285818702079947509805830051911141657227359873655242598481336218230026954151531635908776320366899517915756403192411038752195835515415752722264289447403188598562659242834646381299309729546865585876044912088587941396116356417356983713980746030893867356898181332190640984177448641158942422203835510733941967002306692444006878101468707718111348337328235805974689624394921387731384578192601057821178743988980926918995979106373643233255277647802104409310709614923941143592737835976270986865869329283447100126939258551039147221355001861041370789915396502216996782286779251244995157948075271448254594845039949850140075223515407897241656784760527912109286246893225756582063613784940075912737846730758157289864889260869049637909031442780734336139115768729734934089390545180961785819855934971757697804053739922341359172631564494837405344643122653843489387105953827620851090755415287072960505219247078288205557655722680366474680690736718387116496510451623456822732378095755059133900934335712492433584686991889302217580659369837030642492260642556320444767571766258465023978422894329183199563093500062647905128596436679920805686668064493965458826879603543642329028766342997495376071017324348001440354646263205738710269993266468971676228190445840569666670094848327715275302546303558628755640379738082037149891898363758533916148017247682551026856841990457260119230362757197719345452808210372806023190890198609253995658233311130799014464180466892199769693983341518792226627781753414759035897444182025803754619342622602713272190629261071437727714531717985622331590326419994664704827048094576736957373888560285609616177889276133799937140525020224037024325333203569113627761466504684733099204114520352631570009678379562492609649999576630700230149308220484872)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [37930559479656249831049,37930559479656249568907,4753999269073784573876480519828,38944762041267400769710189517483703,72151889094243864628509955381298394623280517206749039516497149510272905319218376568471421284904007452148101131999,30506001937269170889504483959418721,69453588510943373620183293551583593447563182260895426455493955051695358436951311138094623831783223183,149835119494091660626210018006100189900788168742250021640280438909258124930479141037531602671852695440,22068687843956943137421666868932498,8478221253777267398791293231643948539457203102328131618912116884577942149886516056369644418740116,69453588596499881215373420973871694044715265490256206544171825676149310354521674995584069065343348634,297767842154860811782640174700135722907,18256159460038783658699160801521565,6848242816533027575343837897979105034150660520515766715980057996570528,226112709280880689287132487696027112700245859461753317774329672848444686509668179126583743067585692185400770955010211825252937640,45516044848801503605796160755838890,1110982845708758872300775971899641724329699988674816390525670214102346189144304085567171889499135623147435,297767842471780716280275101165505490860,3248500959786183054730361089965,8807608129509460633406830142030191510671621585305342620164427030088586605688110425283480307940102681045086126,3723878398533656487157964779440,315254081778509812093698934067978770985285236229582664069600073786828934616039579281607678355358819050252761603092402,287035627364590000918111336155096063342964598587105564835356913419993237984766389349719000486269824890000269638429123705091239859,29202409357918616344206252750048161795882010212786016817442557829605719248995193302964,69453588510943373620183293551583674332341304322822687573279665620351772025935308559706589525495099317,135618023157811458661170221112799613959244510105943338453715630301661189661288225304325479176995975094,14901702352332299249825190527684489703169826145819700449492821643067362859673685403728005343707084776877939135144844001847093647674290104,980554908393378670689491464124,40242806535669791468540917581393854,167497575985475619003102206428257202111,1257866775377427699580484562883,180781498580257865092398186884493488068,11240887863074984793343324156646982693093289931,760353910901306385837898070803620606136873871119298508,154206026214182859140728755763786559437,2911754666534079754208972746702,11196291818525428272729063875952736857623736271,43161948170923571590077688670433232,3836114778784994564571212357823830638083551185,72151889094237849622226466506451344195298103151738726675609215268919453194099236558237548298470129958734211952594,69453655358316969601916760400855005204354681407265011727217978816215262331156691191965206478913122260,289788985546274739647263435732494725078,3228691499240032483407235755993,60127351070435823495301937145319708615466372936858953114009008353180987884172851981136080057766572846798262611931,11196291815866810011968004041531986138970042332,40242836260739172444785331632648158,69453588510943373013032568487642645541445481553108025012604044905390762669858412611834026985852612577,297767842709465203823068113952579792867,492563259969010266074347867550361539771182945214118835112094911497187121994955991602021625243695907263045933759311844,2308641084819890700932639740295612485349349,148868110692522350124527617793145733331623920915996215896603858400454706862346379674395423990151746702208033596548644297579624433876948070382,69453655358316969601820412335910685973675316658336872925350832420116289324960127405116365937982943215,36348306535164199564146639957405685,36348306535165232581810368572043258,42090544034732784305110724669764998114259838802572951131305381416738590555701431578709011909630042582281974034427,69453588563907305594095759577387317551323454557203740471317484212867638360663161647242037179736764413,26611551490636024528170818059120638,26611551473710915353497235865481215]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 460618586142805170212677685902500202763012771766222939064548874844822549424124954846886238434012900041310042793084279018214435404702056927913893086754281487914177064909733036617697503003597939351131876468972648424064698572202667416908278688689331916815552323659909485805211028501541847471217141292197957005087295248997521556111695275068804688806620901421292430413835964367454109784699979928670445388011885068619149967040049443708097527011045744248433982730515958051332204326566061326711283773334497922044448644126562367814585221093736761652846529454487918891326261789004760505166601333551179849422838575506554696933430375607683977116381553490328136184053933560627343920865833534577288595283625615174533806599519032912628607582589830990975189884233399692963326890060134719595727549667888759544592700919100486473763400491908259033727589122105951936561001540374207003437529630841876514425651627466796077242713350384819999460645966192467374014988092143598080641851222022183269237797792115256567950533694367472720525388789848762936448649578688838263413900304137339881008388841564387605300134235869131921482284798474747386675133045475189077845144604895822845454901309899064635113972510284818362762236640221667287604749555361735391051074260017117794890966103339348913905646522217604720718597399921403648078293274719178653075294235155427139781524920237666509391760135561756462040118292728222722457906534877747075639078398772968750948033467205421073082846706387763192695819948442953227925470465661899528280358077807409766833886619363263281754028023996949496804138255607805474940492431955095024748349045171587915664690654158928830530065623749078479768019475170389571430450830697639276754096235565116909066496525841018121287452144546911916097470935681170599401358891518984586603366958581395750107858622780813040255166587604340967606272283630678384000135183188366978738701945248912126239610212264004075170443714428589689851018848304044696194812644546800655588581557212493219831521942657571286855334467091866316633138775470382267898204099421579328725540004230091063927360448192359028846469499089165017721644666739398737236421574186627618999734778130840381144779997859427742366754749573108391383766517276317578274745373473891695801629290551264888683543449490556212732051064116745035791368676928084667528595519385428278026170075349728278413967722154248093782740581182045076708396885685717449671680328883420647408313573376643649433834577075542280976043995631268851638623155553016594821313448195844137623339433964784431815467790958800550195111536625662382639460639328883193442793721460307504749154193164095994992729883661644641196294279932821292234179684463934245029496401500462125859440819592023134008633301576696268827844426302505713396811804043421559820920750016314315366422009859269921569378763258334814142147093988479599850311306686155163991414853132545967339059395698853193381203286654539622244072948851449304141317626705288384372588263364024608762357684974742553193966468998708915577064990560082157456733215598470753415431745719659610585629163805278170713193140662636793825565)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3248480404210452950499029430272,244591987919674398055284643812219465764,3307929331389984325761059303506,281811183622982011441178835392545435736,40891873363218994328236625460179033,289786876145964189709578563828674343002,26611551471292030678585439728971867,60127351070435823495342681346291208065260875066146400683632620429272866789829855154275609609457208346711127339286,29856964820278696837386727805333843,6039725808042236523245762800046583305777992250929845029986489897070936,1034939616672985752487188203836925731218169834485837272133625823755638571467763405534638747995,72151925796942049122553237874617573013598948604898188251323476453883173996208482163432556926460625787700709011805,297766625527204495851613866249605362014,3248500954916242623680628404576,26611640622318853075550610796065121,2661936219202944123446534710928404257807050222292057168193338649372765872677218472299202990722429405022387552483165429504056087392620,34401432941222511394496344577290606,38182514128556320928445566487734533812219626925508721674472880092656695321125545785641741680913551755230658539904,36348583901434320983144936433037697,38483182632078228504776863427901594071997568996456963898523142694882716506711596328766262097272100844847843357067,29857420399139886651724731830874508,568963797081648111722702062992445899728989463480087227516249925107121033117910349976906545092731003318701,1227449572301947650758491394905681678304543637943679882783254296696406052772924723411546276456142586622382,8478221260740521350193210153712384430092470903500415810619040987139842635221571128526283911311791,575683852328206625486275691260264062033382154198421152054687366098641902198069576883342606159601666732467,539841920646013855635114983388849359924290346754387632356241501566074752296045128200815846157871650812354,568963797081648120675127432052865934765495574255822054327056667520284756785889134152461576956108932755912,22658934741595568653552335087756095655355363838,312791155337428339582929596663326806237452706727063512955949923143661687795762574760911052319066037335818759456272895]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2327247966000229818148145365090634849196887298483364407795093398716123671202381071381772590574445172439339493933549355879139433375386626918921122392742069783693738651390505326920639836950071595719240838376314702796932314078225634526650559909627214730085450150294133404556978225057989219097237673193937718450279838637700856708669663668416712545434383395824132927730912749467468475098267605521307702030608837674516322356338608355334129220074577437896816313103443580172588035958895356860944311865752654915769958719122587603318156183786133563057933026486962494951256901385969627158940079615479089479957087309506802498297634652363676123548042325401601455057000953231086462512936389300240040383397561555549681496847406606190926504557489205757711806013771977089472062600233198442488806718860062088428041336921119479152495865813647271155062049726335753911412170247431845072791641005762752993850764794295559824114254833537000664043291701965453471034380642378864874463930727392248542684343395499248379047813198789096110642973045550327056473675736552153231069822760798504652241457002567922759838136071346987745825449824189282256308707994283895119465241687497021415804095762953004904834821529270960461533033370135480667448925761930958126227884227085657638408958137506697275141446682679911184744702342460827800848846162247381953658967270860807798495084132877032501126367506390841421252507615897667502555451582244149078662720029113297136474268704551406738205519890493051845563436485864227790752813728108475337364163179806981127878128792547382999553909150421065874900408494783850248530611164877439781911164794558117089895096476336810755950079273136116964137834427998792165499317709709370341349560967266248007160294538382589122460747683204055724135545105489187980517555702344660213981983639407551245686056311547829501568131807545672151206216007691913506174393200984569879166750572252129058318244551732760820058834494075103183297100891198719930295028399636914198359025001736582954399131907726582580600277778045063816983211355573038176004399623359520747230987091840094681577605399701067785756621156160767121407110844067680079495986357953191160174656645133872126444364685727184048817783777698702768200037802591784592329000020111842870470788386919602528629900051682125895751081598187663734708577863424190611957053004482200323922599803786593481242028006015148608407845407585480220593801258334850252960499352829115929530540715257344710206903065797524746199033585072325849378362117889169165721529105171700682415868867296442889251977540806875487176265943618981796733562263580255154763032750901483001013268314427072339929338920842551941469862896914540643714296297179027504006523285461221746895455647817582821261278947965012170686593354506294645496696134306337720274194154420650724792397873499076967124958223068293106356636410105601836089475190936797360191003411983205345633195728929446654254129808365872189)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [38944762031595994302880543442186822,8478221253777267213504047140366522963777027480007517747703343863861127697269989812334956143293329,8478221253777267213504047140366522963977894735539891532146089125403822563157165278416676283593618,8578357880237797282440704843396570728282786210778257478482210226785051550648453647850195610874786,9321347339181299687691192171235089230400484505102077903008763297768658707969794190302209342288677156396577699,1034939118499831702351789579927413000162040212373633482700597342743993749047495768223984497572,8478221253777267287620030951121044122016990022081961237242914435021406059198158097911941385270181,1034939117892732848525324080125935830207016160474179006524079519559337694200285665969477628838,8478221253777267287620030951121044122016990022081961237242914435021406059198158097911941385270183,60127351070435823495403792425399087788286290308950222536135498857930875370591009035336689167274318030251015386024,7339764534965777740599489354491034212519690138859147825887638505390000819746902979084263057476218429542347689,7339764534965310485278783255053599583531041297477467284019194537015946754869514247518593805730672467154940842,7339764534965310485278285931832014803807969933119483747662312394642417301747302137989167294421753031941010347,334955235183432349224397296469678596828090054189718414818019479472889743810051319399006671698845035365063424959689645,492563259969010266074347867550361539771178421754214369840200373120519150177320769016215810407300878027727532489552815,492563259969010266074347867550361539771182945214118830175179505022504247961162953406884819644857759613860645504660400,334955235183432349224397296469678596828090054189718414818019479472889743810051319399006671692799078029359377960514481,492563259969010266074347965331569787927840273178693923560340466176187950463360561681758910711215206517978295726879666,60127351070435823495403804361763875302902718400228042120628110090273931221078765163995281454304879938920433955763,40888090232352581692431310604208813089366461693080861183840268488881350814124516194111661973591777402877571609524,7339764534965310485266349749184534743098922477642107247138519426572845255062610310238246014042715291440493493,1366734840804053956537292051786639048029110,60127351070435823495301937145319708615466372936844142568558751142485372875567691431641157126119532354454729896887,40242836246231177039593454716761016,492563259969010266074347867550361539771182945214118826883166054102430294729010861984470583052809651475586673285379003,281816538674301853677060103835632284604,138898899244985975697796474722797064129521541530485155236783446399235722719802781540852157913000686525,69453588600582905108025860392519475678253540610932423111720971909361116171964501291574887887736517566,8478221253777267287620030951121053995647131875344566354160115432171847171134681220667308291240895,8578357880238647214931389044550900055940000327664137713656171071194001556638149567489831765914560,1110982845708758872300775971890594363024676243416266735189305974354270095665544511518149003214115624301505,8478221253777267287620030951121053995647131875344566354160115432171847171134681220667308291240898,38483182632078227770523155771900632704630449549224854193612831533840790062182177991560309629980320994661962462147,4697654129892361788393939913554669212791966177471762254328560097058042839364859367102664385034534481085707206,573444107586028821276325407126310766270411832075394536162928272910089189572909301137778628489776503829447,568963797548903444863096682502616567017164015735716070520237639739958950875952447327820578744704079868873,281815159004974888111431009471082804172,42090544034732784305110724669764953647381375540956958471485076444329139011364619088213448527269202068699409920974,69453588600573953168116509130219339950920387359433274337955071416270900602801413211354501664343176147,334955235183432349224397296469678596828090054189718414818019479460916025869302592144291999872248426454616566187275221,4536115777825301100790985241559,1340496007769631485000739367862828749017570294448029304424481772086749552751257936528899421144,30506001937268728167677502061065177,568963797081648111722702062992445899553743227522752440622979413648673600889881486010713862388986964718556,5308116416365143767824230666990231595281134558,8478221253777267257977256989845573413775884354006883585109756991661125365575024989045761759097823,4660951425692861433094121431537665072254972808768226904113216959304434452937787557373119056643347329881060325,38182514079275921360586046292296696225788364080866523442728934152028874968888562329981752350962246666025623991282,804555230638034868135425060905579032707411457558378377815503923168099086722212002674623693029596819271849038900463265309261048099849791779197394640596743167]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3809402153636864481810745802356482137572310981200338832829652166392017827626772788776092340737119850696954689477343008406417839158790686820504257083540116063902000545823490789387179841431935961344983683225058825247278473376269745215167021314326265508260118649051850961190406290089216428504855591176831032738648353076106322493712105775375384767133139912319041093885728889489361115722741910665517407969174935225401386883047634952741225483982708966612694223378777082057236181369382116992326851952167595564553694960781876291966900732003581795638596240576149621640854080734586899350153022915979481375200011798391272771036953799541257715768565506971680734148283824015910705729806833323517891840635458915296936408311697020156782115057058912630900792992564885963303277058483997128130838033943501684089722598585026090186370124904501605783428715356760638742682465255612433786994577910276511264739011732396684466004606984670770423263602585284750096042430744527090464789479299849607010018958191671649550255977192949360463619404945586244466193057886802801450610268747203359552463278400659963721023609774913505733780275859077244703107072776438398671614657940795920573965484830454321686414988224794461537626735262479590617496404560666538792608859042441792070228592544406816569635251391427720901112875893168821766541010029064387563713166702037942463982615447200183979317191602498323792429825284016319971411321222341090244117809873371452821596052096504906929859309502531818277994574364232968553745085128718579313791023311298465791384895088615685742862212826461199627899952809348429440551682169768468778642736454830720425190992973128363266704459131266688200438030680067965583219886518404101642351601551626357192781787929934196553796697620803442944422380810954996021570844923253753816330758566532820758827490934763958017696182331797195538130583231822771612876233565831186057627423110970041327120363256443173336962913900035533895745636610853120592799470479975517332726113068072856434626448805552763903455569049993020007213771241546438887153647299459021776309808735692994537494722390231051202822774152553481539329003391639441135073102634551996868269482072056267296013851675352335911026455649788876998825926157516289736304874982788823054926332598378500020487489952339102531940578848077968865535036697916681754768712676849420238332379038374042832021475788331775815150739459545122070103371369881990638391510029668733813852916556022703868246058402079406189296108679403119675234032587312032497981672464465782986923778719164652439699587752238393601015575542999172772350964831638327832333810450914305948503178633712854620179172706821325624263683203283059564898301885162649054233926719265344126387125700753494300230601904324299073155662896669380512957291753217298646360337523920748689008351961098815058631976801483083656171264482609852395530980444081727173886730393797861383134172496978154506345237352425181767934402992344058382336731115951413571553311295773787893428068750994702806516815512384993464160063646193238833158311943471011181674114)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [312791155392479034898135253737216580111653289455757591181361916819088236030781660980114788044587171916795475004601443,8578357880239132882154445476818629921416706207390798315365934106074314509740584293561133068039269,4660951425692861331232375300034116809144264519866387993583447356609934138490152522315011780735668583223374952,4660951425692861331232375300034116809144264519866387993583447356609934138489990263038182567372277005213086825,8478221253777267257980875713490122642180912145200592675094986157117413742653627803746784205976683,8478221261734560724128199698819685334806771516756495932214035064520775158130061991696994230449260,4660951425692861331232375300034116809144264519866387993583447356431511841354291079182276769854222797870576750,1137859782614925121370965467956759928176928598570325848042340676461576120355221825197661285080785242666095,79967838809709166604512267734783381224896383689750341346252325102885499187520587919020161013787684593988978979953,9780047062378746573620262999631091161456106857041073464042727609489695229820441705134266133288069381597803634,9486479239532017420134077925032424033034146538427533480204316238048169101681115649701303758489973293718811763,9247955383469784257010539413009712727586948915637630235093338995709918350425653389672835938664054472480765044,1137860329527738857576644559138928423841721329747329551704492545240497842771935592212808670088230579844214,1191613656427102783389572318416586238516813273575162013557350480347154419300276717920040048682663428600951,38182514079275920025455618457879484900509814946745450041725642532502116098516108986834985259306521049367119508600,4660951425692861331232375300034116809144264519866387993583447356565332648092929016755111130826980282201126009,9780047062378746573620262999631091161456106857041073464042727609489695229820441705134267166449861494843749498,4660951425692861331232375300034116809144264519866388214262805241119507444956262988826799210952656392309290109,4660951425692861331232375300034116809144264519866388410464142666028335621948890873211799132065265376259323010,10055266896298089159941573822968779994630298486353737264734862884117375582409853203818942353850654988305544324,8478221253777267309852112084685753643342643663678693399292485224376828759720952127257217213772934,4660951425692861331232375300034116809144264519866387993583446991234524805764260712116974388301522091229951112,38182514079275920025455618457879484900509814946745452251339013178960437053906345868565900336170897581155213751435,312791155337428336848532426406948740304976404043738754715192555912725947302734796571496512301589750000877729547924620,38182514079275920025455618457879484900509814946745452251240897543191911784195451907919260818265492344864747140265,38182514079275920025455618457879484900509814946745449438805059994025206149132752313646085220522085526069097641139,38182514079275920025455618457879484913175016459284673235854841637998755892183639918281227506620221815291751019701,8478221253777267287620030951121044122017014542010615091464648168573840464145095997737896322905270,38182514079275920859866298566367207686204333300746825825837469432725817447820764206491458796314103777795625825471,568963797081648124156390086921372982033332138967688058910250977793551386362861694534435778270270180144322,4660951425692861331233867512680710125439820774030712629824519742383811454727647862435913008440469345504703685,2562385144524212935463177637125724080578366701926307608996126360808805628648351122418631245267941914223301983174222001352,568963797081648111722884217856532549914512303607651178235140534692051579458924414186644090313094465696970,4660951429520617020313514365679227706466493334547309999881362525614918795187601041612784905740694976639120610,591068576128544784188408363084169696924595239768632595315269828630097539786880300518859749397659109965716939283215597,568963797081648111722823509453650495881046069418628576912991114657165298247584397829518380396726597039362,568963797081648129628463471611634005101697839637096352334326199111473948469388796238827314831131196634372,29857420399141067405472844320519430,8478221264719350075083031507089307348005390564167395317852704244103710926918064467662201566639367,38483182627596004589929172087745329348551784022855182341505836492587319525934478861458422197893021410764980860168,573444107586085864750929243012887589207774812960875887416045494907046351225089745985695386904130169713929,568963797081648111722823509453649943700886890051403529081159861000705816816168057652822835253583877879056,8478221253777267406191130330132828235753359899932161190133912530489615063398165830466775657067799,8478221260740217808178799883545053264169529728671252934550439090339647039532549424731720597484825,38182514079275920025455618457879484912270390762118140458985536801108752325029201985408528696475085477183223870750,154206026214179232362927631707512517921,9321351819491236721267872228703243846869404717973245754770128757319306655341099910030035151532536128849687843,4660951428153585317342534086935744118519101118305831714934247294815948682931115099360090035965945085958403364,8478221253777267213510379962147179452601000900514341399452345702126641704671439922524372343043371,171958756270280441808664169154777499600452611846563922916145889148164634414701963206834123883197778930869514360176759573567354156,568963797081648111722823509453649943700872078099882483143847130357678738540331183790932971395319699977518,65538393181146735252481528070125906992545347199615424397232041265414783297647027576528934475998733521421024212271,2384667895700191233506416737614295450013297049721710127793133558035462862065209747417033061285419446989312416158671087069809235572049,8478221260739914251305006807386896289914716780166630093472684301520652708232942162613342862161329,34401264526974030852446775298766258,4660951425692861433089147713506344149842903497093282478884602696511765130888190011242241605513073615609902516,379282492154376138338211245102833973927128782091463778091467224726681919101579046363383620384394658763809549847737781,65538393181146735252375600707326021973261240592141516350967751195868451061492291218788030950986006853645829780918,2562385144524212935465091615066137461651053737756259401949374061755094350567827428278263319774664787612899788840033695159,38182514081516212982215006514287538791827066197597754461021049000650719051698039902342227419618569692555298059705,1028158768691895400172386882762102220879776139971289803041856677014875783215357256890930717755558944945594,4660951425692861331233370189444304862257529415487749860546994972666376812469784175597907307459979875402757564,30507051717676777895601103960847805,568963797081648111722702062996064733909343067480588413721586557335112266140102256210490023959379151271358,4833217762395335503453110973887,568963797482153849992389642729917234862415715416039419957980754757313061262841282198633647828630562256320,568963797081648131617452875236370303555895666904040304504109279560498706058985084068269721755248698176961,568963797482153849991175326449355231556204822198333288520468639265266986968376653963657872256445574133186,510723871966048302367654732899171827179054517805194446086996262102093856809344786099733601235091859813827,5648984399470725219411822008047781097328610947262016004990703299306900519855958615139345540684336267005006331775981565381,115932032283267526520875981186297221940856740561155573573885211829110234668590223012921283985885214150,4660951427880178976744658324890015924777800042434900594892185731165292001682191443889821697652112890783708615,4660951425692861433089147592059882945357125468724475994357949909043502355369106775103191654040453041323357640,568963797081648126643795552318329503767809553545448769803467313976469399219362131802595114763224512312777,11062487351322253089309488979098307658351162826,35038528731029052846449137714245124911838250683127996144233111247182482552156593025323173611080006594041104565624126589482443,8807608129509460633406829959897550458677267594894546966396176945237587438097677584839649274790409451845301708,312791155392479034898135290403864154132402842287779982550168644094045027454107109294423752173385573216167235592238541,8478221260242591014895220165231514041767895940066173942746130602765173519706461405570520347424207,312791155594331550297425457785519996140217324146131553119005165963644114547393030199129428067955619590978980850808285,69453588600573953168109098437391629181505346298354810775648818077443543374274165276885979302050510302,15578148459308954308956952320292320,2562385144975188253885524298988455150652644086735370708550582674898027973726073080081666593250882247633997388974557083105,72151889094237849622246837861164526024448574764282801577139550431343680369467828817939037702988913950010164491746,127612784337651527384057209231939646950,72151889094237849622246837861164526024448574696877994177280532452252281839279664077231271362463160468707915970023,38483182627592176467072482473096569029517079407939473992266063682627458429946118421299900789272921682405752944114,171958756179495754350890786347930929918955526159189852442857776873030519793204432737490473435518683310974421593992222051504600575]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1867940303230789858117357640183826274048980081118139059337483871368929933650565247030807122450603005635187250689850614404788835211617571921418582572396965519609155349624779372176876579793647312672046620978105753300839585087913741848614479711778544625591256047044816422108328809497456327324132729112919654740980930474033039483707303781759140897162512806870905325633879727650788060011884850743986974366937094240916671346489146671769106716519822610878128459997906510746339588187547800917280590213750079903171814498214319033562097883689903244733701023702654877717892963395339506890837409883482745022753707899777128044832149274759522897671371469763768249134344644636228399061302768892808995317312472643377744906261401833365989086105865872572795632775717092537594634166726931653469527427518325036578011838630798540370516528380451816565705216568836725231438913416341489203328121090455249129511080881059843386841592668818940230945602509655976863704003662144819806793769775558454236589072752170843897020327101155959518109834369107942719841921453632212897656476928921745732241139008670088281469675239880686827327590418146833547347071523708164223068195554651115638549019999633724196692922161510234094774584198066667194156812475680526438899838751921274367163717956466538007776634226117801151622038234192095262866389453701274124615813250903315519522312524708498329483698518620052320479884331037003401691954934524539394581948883746419656476547254198636141758776383337434245249025742580039019312280462259672210572355625101160938617978736682613529201475091679337090741217689336230185692377754426972469308790020383390257349967837528529122409054297075480631182018217668846678790918699825299129004189096871632002404991743630279792930855347856222376822486502389336930590564926178013765177335304776122491974409897886246575321891765590676985947219401495957237812950149217043531058934846730012131278664066806071204536170810436888012383711186709245089531936455294789443666516303196760327903236194874860164662900712055582101027216253638763885523795925158900284766880300879327608479430745333480993691030329973939576185505272928921408000912825056671851029051280777445204006567448075775466519782079228524955308932082405750967647308099110487826131388409628251412419145283514706155808016598619300410093573151788817838151077666400141994162745071487916713039990281842585631384088224229476466686505009571079106625000597500816286059125927858637460486885492019168825088767198073132653890068931647680029185867724464436450989722687865058500426565026166419570593137733278686628001506631228982092806371341182908970030808961344189320490687513243566691324246521503825003340930477994537575034751632831977613840203010144171251648935699960490720693157584021951630116611895801741203933907428891492540559974425988675639798719074803678447965597447347480078200233944952828580612921422093907616013792386565171344125945038085107250444513959676445830654667903598149870345114178395949635986100407995642523854876559048043012933922284407166083532738405101391907847583522957538519094102764078565968864419394140843534311842928558785396375021960901937246513918976002847717779211931331578672698958949243379362439872725593006136310506554767489982720324160149004202971391016219492610157032681636591890693083401237615248014238227742568550340342956299347607418496076925669104726778611818370806362534830085147223010854866401834524505234688155131758408794341497714036593)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [291097155236839750183888761915807550050450801841680903880253699007683619934209827730348138292766824754422721503475070893394343433,1034939117892732814148443254439272822407916878587916407137930408538855127097269824993796142730,38483182627598191473486351100481418608150139364853169359762660106512613070756870457700637079610141079025553094352,1075146929833946595020740574217245118979535687322034799156126330132690136341329521347095053690008254920438,69453588510943375259376876657142063320510297587260951006265877527224191209836381676104010973292115967]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 29554356774143249873384590071340766347186053519861833872374099248859199729846756761005697498624249172816143713656798003608938128188619150745416044544101045011615920274637061429539030778063995191082627419802256637455178795798612129657181055963300498623084447764267847772075851039046582730629171827708764675286744183502650097729055312356033631696947633493360953595929837531226846990087014014158230088082803259577935876866733983234773461735930294165288420752822226883304681904995568454795280241068894352353361193847768974453198722588969080131098189366975205062115993902158257772231907326089792765477185928990576800770297055474007652961482998387072330869892877983827332763802748249564483359710831331902977611157922079929546976890858580172297067416415937488428712601239640168543713987453164900363040264240621296643288709497394636567609903580656097652353201788817304088248272984258328257968163780018715092755000244805489564644566790190346840593041094108233741715095968153325960439320333924574782895612154746701055030548401301516154600749754626615277606226031825185967575120441220110736062446333161428546716959001230293686705677968400129034725134918597829680017667423046040414736120433721569450057604510975361478796709827484725912530763090234743625730488620026872489682160872446168542468700666575476735413068780033773905869124945417866399716518506130572589093557283753102026358116247269002266993099635145076831823283070581531993407748755017629313326370655455998363216890306322375424475369097087035227403681634223426888496684005623212834845325781687600794798431589251499593596782359643061591516593053624516105190234709433356375618140803170168045229037071319488067027027104588940216171380781216879394617560190152758357055408875468385592733038826593197082429847520428816456497588645813051718475753822965158908043198364353318957009974869563883046094332440673569059502947287736411406069120524073969234713576656295007322147089767271129096139817244736585967301044315946717199206477232166802607384922941501574960926503145875878933322693527791655058985460190747295812920416159909369360259802600314239177546559204112473152912624422340358440766426014494967910682696799463908842022729316184181857100052126111551891684710162660617593557000248119527703767757653634941320522854424238970240933485272632512905867830633337065653673823492264297065634194719684870796750076755561533165658807354227604721137568037161682084729123574139357546009617161683357080849153057780670331926010884648980342200961825445324945481133786026082149883298007754034014419441410477303434643142494196692246815862736329733855846690598452993465290080789934752295826150655478489796038674792367919437428833455638546780360453725897779076755862022946475084126384467058838314430158826457995963458157596062122814385468710731318377124813923164153796138891290502254)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [126335341539640236102104889457919045704091415843251505901356411566657506982383860223948933]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 134 s20 14336 (Replay.Compact.unpack 134 14336 998662653785929942197427476811454282920152680600241608076485602286975401489952407541352590649075037816675466110330801247660826809026630768519152943692088449318855573170127742897064452594534794842563125881212445710870830503191403576371718111142540730168095311713837862209674123140428951495266349344066877770359475947842272005954903196050526016531195537445597904544307067157250988373329485362745590402117898681371591125274820030670504286578344912453603832019952668998125390109139358070537647536561800903046619351696831134011416504548705438392189845114849367091047661422792686491205758117047810373123182076908337566684982102577497870242199490535710984135104799598890645818536463143693440552523410937117000944130338377368)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634398010165652184312836072891751577897923238841762223226888 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))) 14469
  rw [show get s21 14469 = 32566525367594646634398010165652184312836072891751577897923238841762223226888 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634398010165652184312836072891751577897923238841762223226888)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634398010165652184312836072891751577897923238841762223226888 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634398010165652184312836072891751577897923238841762223226888 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=64 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b38,b49,b61,b62,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have b32 : total t p u 32 = false := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b38 b49 b61 b62 b63 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127
