import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 39033266823171)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4276487))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 40133852209157)) (.fork (leaf 40133852274697) (.fork (leaf 48933166587913) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 42334217707533)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958600925356526526474)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 668530539777937239348428750854) (leaf 61028197326863))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4309263) (leaf 79716807745551)))) (.fork (.fork (leaf 79716807745545) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229))))) (.fork (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 4276501) (.fork (leaf 4325653) (leaf 4342037)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 4325655))) (.fork (.fork (leaf 18143619768341) (leaf 18143619768329)) (.fork (leaf 48930482233367) (.fork (leaf 18143619751945) (leaf 31337759285257))))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4342041)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374809) (leaf 85214231748619)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 4325661) (.fork (leaf 34636831121435) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870927) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 35736342700049) (leaf 53330676293657)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 30239724199943))) (.fork (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246)) (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 4358439))))) (.fork (.fork (.fork (leaf 4374823) (leaf 32438747504683)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 98410250559539)) (.fork (leaf 31339772813363) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)) (.fork (leaf 4276533) (.fork (leaf 4374837) (leaf 30239992635415)))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 4374839)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813337)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 66524279136281) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 35738356244535)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 69823216705591) (leaf 69823216705583))))) (.fork (.fork (.fork (leaf 69823216672815) (leaf 70927023349823)) (.fork (leaf 70922862567457) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261)))) (.fork (.fork (leaf 44535388905541) (leaf 51132995575877)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 4211015) (leaf 57729259987013)) (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 57729796874309))))) (.fork (.fork (.fork (leaf 57730333745221) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 66527500640329) (leaf 4227401)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4342091)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)))) (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 4227405) (leaf 4243789)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 52232104534087) (leaf 43435743043599))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))))) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)) (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 44535523156041)))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 62127843418129)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 50033618231379)) (.fork (leaf 836910939368709853920291733522) (leaf 4211027))) (.fork (.fork (leaf 4325715) (leaf 4391251)) (.fork (leaf 51132995624981) (.fork (leaf 46734814781461) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 4391253)) (.fork (leaf 47834326425623) (.fork (leaf 65426780905495) (leaf 846815668756404478836625424406)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 846815668756404478836625522758) (leaf 4211031))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 52233044189211) (leaf 51133398278171)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 50033349713947)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 861672762837928402911926845468) (leaf 4342109)) (.fork (leaf 52232909938767) (.fork (leaf 69825364451407) (leaf 69825364418639)))) (.fork (.fork (leaf 866625126424957557949212508190) (leaf 4391263)) (.fork (leaf 4366867) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)) (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 56631493189671)) (.fork (leaf 62129454243913) (.fork (leaf 66527500755017) (leaf 62129454227529)))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 891386950410734484999266664488) (.fork (leaf 4358505) (leaf 67627415068771)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61030076801099) (leaf 62129722712109)) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 69826572574827) (leaf 62129856929871))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324303)))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291535)) (.fork (leaf 69826438094895) (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555347) (.fork (leaf 64329148555315) (leaf 65428660183123)))) (.fork (.fork (leaf 67627683438675) (leaf 66528306159701)) (.fork (leaf 64329148440629) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004)) (.fork (leaf 4243829) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975260727) (leaf 65428660084791)))) (.fork (.fork (leaf 69826975031351) (leaf 70927023808631)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997098901619)))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 69827243696219) (leaf 69827243696187)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293)))) (.fork (.fork (leaf 70927023825015) (leaf 70927023824991)) (.fork (leaf 70927023824959) (.fork (leaf 69827243663423) (leaf 945862961526514563876414799934)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4391295)) (.fork (leaf 70927023841401) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808577)) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (.fork (leaf 92918464454791) (leaf 110512261111943)))) (.fork (.fork (leaf 92918464454789) (leaf 110512261111941)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 79724190736521) (leaf 88520417992841)))) (.fork (.fork (leaf 114908697059465) (leaf 88520417976457)) (.fork (leaf 114908697043081) (.fork (leaf 114909770817673) (leaf 88520417943569)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114910844559497) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 98416693764227) (.fork (leaf 117108525670533) (leaf 117110136348821)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 88, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 4440469) (leaf 4473237))) (.fork (.fork (leaf 4522389) (leaf 4571541)) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4522391) (leaf 87421711769627))))) (.fork (.fork (.fork (leaf 102814874558491) (leaf 120407060602907)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 1020129090227928585098253926428) (leaf 4522397)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122606352326811) (leaf 123705863954577)) (.fork (leaf 123705863938193) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 4456871)))) (.fork (.fork (leaf 4571559) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267)))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 96218744414351) (leaf 131403384938639)) (.fork (leaf 96218475782191) (.fork (leaf 131403384741935) (leaf 1064700371882249584611597336622)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318390276241))))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 102816485367859) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 25] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 136901614280873) (.fork (leaf 1089462195056333739223231430712) (leaf 4473273))))) (.fork (.fork (.fork (leaf 4555193) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 139100906021037)))) (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 1104319288916514748262704726078) (.fork (leaf 4407743) (leaf 4522431)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 1119166711812874212685653246020)) (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 4424133) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4587973) (leaf 1124119076801860423673539772486)) (.fork (leaf 4407751) (.fork (leaf 4587975) (leaf 1134023806189555049689116655690)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 123710025113807) (leaf 132507191877839))) (.fork (.fork (leaf 4407759) (leaf 4489679)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 141303419248849) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 135804653068499)) (.fork (leaf 1163737993836125587323841855574) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 123710025179351) (leaf 136905775325399)) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 136904298930377) (leaf 1168690358493065901385463300184)) (.fork (leaf 141303956119769) (.fork (leaf 4473305) (leaf 121510733439131)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245066907) (leaf 138003676356763))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 141304224555229) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911)))) (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 123710025212065) (leaf 123709890961617)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 123709622460577)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 4473317) (leaf 131407277777123)) (.fork (leaf 128108608643239) (.fork (leaf 136905372803303) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 132507057873069)) (.fork (leaf 139104127639725) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 139104127590573)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407143362735) (.fork (leaf 1223161534459014884902752075886) (leaf 4588015)))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 134706483716307) (leaf 138005287166179)) (.fork (leaf 135805995344083) (.fork (leaf 135805995344051) (leaf 138005018599603)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 139104933028053)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 136905775538391)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4555255) (leaf 136905641238745))))) (.fork (.fork (.fork (leaf 136905641107641) (leaf 141303956185305)) (.fork (leaf 141303956054201) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 108, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 4522489) (leaf 4588025)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4522493)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555261) (leaf 4588029)) (.fork (leaf 4432411) (leaf 141304224751857))) (.fork (.fork (leaf 141304224751841) (leaf 141304224686305)) (.fork (leaf 141303956250849) (.fork (leaf 1089541) (leaf 1105927))))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1531963) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665))))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473))))) (.fork (.fork (.fork (leaf 96216998600721) (leaf 98416021889041)) (.fork (leaf 137998441078801) (.fork (leaf 138000454344751) (leaf 138000722780211)))) (.fork (.fork (leaf 138003138699351) (leaf 1204235)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 24 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 8 1 (by decide))⟩,⟨(jointC h 4 0 19 0 (by decide)),⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 13825564750) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 1204259) (.fork (leaf 11275493416) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 1204291)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (leaf 11274616867))) (.fork (.fork (leaf 11275624488) (leaf 11677319203)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 14228414548) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 19 0 22 0 (by decide)),⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (.fork (leaf 117659019165736) (leaf 131952670539816)) (.fork (leaf 136350717116456) (.fork (leaf 138549740404776) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677491246)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 131953073193006)))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 13087703092) (leaf 113261777895476)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩,⟨(jointC h 19 0 59 0 (by decide)),⟨(jointC h 19 0 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 113261912113206) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩,⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 131955220676686))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 117661971955796) (.fork (leaf 131955623329876) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(jointC h 42 0 59 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2744331) (.fork (leaf 3022859) (leaf 3088395))))) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3514507)))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 38 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137099) (leaf 4169867)) (.fork (leaf 2302099) (leaf 2531475))) (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2695315) (.fork (leaf 2728083) (leaf 2744467))))) (.fork (.fork (.fork (leaf 2793619) (leaf 3088531)) (.fork (leaf 3121299) (.fork (leaf 3137683) (leaf 3285139)))) (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4137107)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 35 0 (by decide)),⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 41 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4169875) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2301987))) (.fork (.fork (leaf 2482211) (leaf 2482339)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203))))) (.fork (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3580067)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 1 22 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (leaf 4137123))) (.fork (.fork (leaf 4169891) (leaf 18322096168)) (.fork (leaf 18858967080) (.fork (leaf 20335362088) (leaf 20872233000))))) (.fork (.fork (.fork (leaf 21543321640) (leaf 22080192552)) (.fork (leaf 22348628008) (.fork (leaf 22885498920) (leaf 23019716648)))) (.fork (.fork (leaf 24764547112) (leaf 25301418024)) (.fork (leaf 26912030760) (.fork (leaf 29327949864) (leaf 31072780328)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩,⟨(endpointC h 19 0 11 0 (by decide)),⟨(endpointC h 19 0 22 0 (by decide)),(endpointC h 19 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩,⟨(endpointC h 19 0 37 0 (by decide)),⟨(endpointC h 19 0 41 0 (by decide)),(endpointC h 19 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩,⟨(endpointC h 19 0 7 1 (by decide)),⟨(endpointC h 19 0 25 1 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280739880) (leaf 33354481704)) (.fork (leaf 34159788072) (leaf 18322145326))) (.fork (.fork (leaf 21543370798) (leaf 22348677166)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 28522692654))))) (.fork (.fork (.fork (leaf 33354530862) (leaf 34159837230)) (.fork (leaf 18322194484) (.fork (leaf 20872331316) (leaf 21543419956)))) (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 25704169524)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩,⟨(endpointC h 19 0 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 26 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (leaf 32280838196))) (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 18859081782) (.fork (leaf 21543436342) (leaf 22080307254))))) (.fork (.fork (.fork (leaf 22885613622) (leaf 24764661814)) (.fork (leaf 25301532726) (.fork (leaf 26912145462) (leaf 28522758198)))) (.fork (.fork (leaf 28925411382) (leaf 29328064566)) (.fork (leaf 33354596406) (.fork (leaf 33891467318) (leaf 34159902774)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 11 0 (by decide)),⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 41 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 59 0 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2482243))) (.fork (.fork (leaf 2482371) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 2728003) (leaf 2728131)) (.fork (leaf 2744387) (.fork (leaf 3022915) (leaf 3088451)))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 1 37 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 4137155) (leaf 4169923)) (.fork (leaf 18322407502) (.fork (leaf 21543632974) (leaf 22080503886))))) (.fork (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 26912342094) (leaf 28522954830)))) (.fork (.fork (leaf 29328261198) (leaf 33354793038)) (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 18859327572)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 61 0 (by decide)),⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335722580) (leaf 21543682132)) (.fork (leaf 22080553044) (leaf 24764907604))) (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 29328310356) (.fork (leaf 33354842196) (leaf 18322473046))))) (.fork (.fork (.fork (leaf 21543698518) (leaf 22080569430)) (.fork (leaf 24764923990) (.fork (leaf 26912407638) (leaf 33354858582)))) (.fork (.fork (leaf 34160164950) (leaf 17517379696)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 20335951984)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 22 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 25 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 55 0 1 0 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20872822896) (leaf 21543911536)) (.fork (leaf 22080782448) (leaf 22349217904))) (.fork (.fork (leaf 22483435632) (leaf 23020306544)) (.fork (leaf 25302007920) (.fork (leaf 25704661104) (leaf 26912620656))))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28791668848)) (.fork (leaf 28925886576) (.fork (leaf 29328539760) (leaf 31073370224)))) (.fork (.fork (leaf 31476023408) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34160377968)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 26 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 38 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),⟨(endpointC h 55 0 62 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 21 1 (by decide))⟩,⟨(endpointC h 55 0 22 1 (by decide)),⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322751608) (leaf 20336017528)) (.fork (leaf 20872888440) (leaf 21543977080))) (.fork (.fork (leaf 22080847992) (leaf 22349283448)) (.fork (leaf 22483501176) (.fork (leaf 22886154360) (leaf 23020372088))))) (.fork (.fork (.fork (leaf 24765202552) (leaf 26912686200)) (.fork (leaf 28523298936) (.fork (leaf 28925952120) (leaf 29328605304)))) (.fork (.fork (leaf 31073435768) (leaf 32281395320)) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 18859655292)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩,⟨(endpointC h 59 0 26 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩,⟨(endpointC h 59 0 38 0 (by decide)),⟨(endpointC h 59 0 41 0 (by decide)),(endpointC h 59 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 19 1 (by decide)),⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 20872921212) (leaf 21544009852))) (.fork (.fork (leaf 22080880764) (leaf 22349316220)) (.fork (leaf 22483533948) (.fork (leaf 23020404860) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 26912718972) (.fork (leaf 28523331708) (leaf 28925984892)))) (.fork (.fork (leaf 31073468540) (leaf 31610339452)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩,⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 37 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 42 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 39033266823171)))))) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4276487))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 40133852209157)) (.fork (leaf 40133852274697) (.fork (leaf 48933166587913) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 42334217707533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958600925356526526474)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 668530539777937239348428750854) (leaf 61028197326863))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4309263) (leaf 79716807745551)))) (.fork (.fork (leaf 79716807745545) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229))))) (.fork (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 4276501) (.fork (leaf 4325653) (leaf 4342037)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 4325655))) (.fork (.fork (leaf 18143619768341) (leaf 18143619768329)) (.fork (leaf 48930482233367) (.fork (leaf 18143619751945) (leaf 31337759285257))))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4342041)))))) (.fork (.fork (.fork (.fork (leaf 4374809) (leaf 85214231748619)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 4325661) (.fork (leaf 34636831121435) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870927) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 35736342700049) (leaf 53330676293657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 30239724199943))) (.fork (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246)) (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 4358439))))) (.fork (.fork (.fork (leaf 4374823) (leaf 32438747504683)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))))) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 98410250559539)) (.fork (leaf 31339772813363) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)) (.fork (leaf 4276533) (.fork (leaf 4374837) (leaf 30239992635415)))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 4374839)))))) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813337)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 66524279136281) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 35738356244535))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 69823216705591) (leaf 69823216705583))))) (.fork (.fork (.fork (leaf 69823216672815) (leaf 70927023349823)) (.fork (leaf 70922862567457) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261)))) (.fork (.fork (leaf 44535388905541) (leaf 51132995575877)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 4211015) (leaf 57729259987013)) (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 57729796874309))))) (.fork (.fork (.fork (leaf 57730333745221) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 66527500640329) (leaf 4227401)))))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4342091)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)))) (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 4227405) (leaf 4243789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 52232104534087) (leaf 43435743043599))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))))) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)) (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 44535523156041)))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 62127843418129)))))) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 50033618231379)) (.fork (leaf 836910939368709853920291733522) (leaf 4211027))) (.fork (.fork (leaf 4325715) (leaf 4391251)) (.fork (leaf 51132995624981) (.fork (leaf 46734814781461) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 4391253)) (.fork (leaf 47834326425623) (.fork (leaf 65426780905495) (leaf 846815668756404478836625424406)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 846815668756404478836625522758) (leaf 4211031))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 52233044189211) (leaf 51133398278171)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 50033349713947)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 861672762837928402911926845468) (leaf 4342109)) (.fork (leaf 52232909938767) (.fork (leaf 69825364451407) (leaf 69825364418639)))) (.fork (.fork (leaf 866625126424957557949212508190) (leaf 4391263)) (.fork (leaf 4366867) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)) (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 56631493189671)) (.fork (leaf 62129454243913) (.fork (leaf 66527500755017) (leaf 62129454227529)))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 891386950410734484999266664488) (.fork (leaf 4358505) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 61030076801099) (leaf 62129722712109)) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 69826572574827) (leaf 62129856929871))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324303)))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291535)) (.fork (leaf 69826438094895) (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555347) (.fork (leaf 64329148555315) (leaf 65428660183123)))) (.fork (.fork (leaf 67627683438675) (leaf 66528306159701)) (.fork (leaf 64329148440629) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004)) (.fork (leaf 4243829) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975260727) (leaf 65428660084791)))) (.fork (.fork (leaf 69826975031351) (leaf 70927023808631)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997098901619)))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 69827243696219) (leaf 69827243696187)))))) (.fork (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293)))) (.fork (.fork (leaf 70927023825015) (leaf 70927023824991)) (.fork (leaf 70927023824959) (.fork (leaf 69827243663423) (leaf 945862961526514563876414799934))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4391295)) (.fork (leaf 70927023841401) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808577)) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (.fork (leaf 92918464454791) (leaf 110512261111943)))) (.fork (.fork (leaf 92918464454789) (leaf 110512261111941)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 79724190736521) (leaf 88520417992841)))) (.fork (.fork (leaf 114908697059465) (leaf 88520417976457)) (.fork (leaf 114908697043081) (.fork (leaf 114909770817673) (leaf 88520417943569)))))) (.fork (.fork (.fork (.fork (leaf 114910844559497) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 98416693764227) (.fork (leaf 117108525670533) (leaf 117110136348821)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 4440469) (leaf 4473237))) (.fork (.fork (leaf 4522389) (leaf 4571541)) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4522391) (leaf 87421711769627))))) (.fork (.fork (.fork (leaf 102814874558491) (leaf 120407060602907)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 1020129090227928585098253926428) (leaf 4522397)))))) (.fork (.fork (.fork (.fork (leaf 122606352326811) (leaf 123705863954577)) (.fork (leaf 123705863938193) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 4456871)))) (.fork (.fork (leaf 4571559) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267)))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))))) (.fork (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 96218744414351) (leaf 131403384938639)) (.fork (leaf 96218475782191) (.fork (leaf 131403384741935) (leaf 1064700371882249584611597336622))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318390276241))))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 102816485367859) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 136901614280873) (.fork (leaf 1089462195056333739223231430712) (leaf 4473273))))) (.fork (.fork (.fork (leaf 4555193) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 139100906021037)))) (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 1104319288916514748262704726078) (.fork (leaf 4407743) (leaf 4522431))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 1119166711812874212685653246020)) (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 4424133) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4587973) (leaf 1124119076801860423673539772486)) (.fork (leaf 4407751) (.fork (leaf 4587975) (leaf 1134023806189555049689116655690)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))))) (.fork (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 123710025113807) (leaf 132507191877839))) (.fork (.fork (leaf 4407759) (leaf 4489679)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 141303419248849) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 135804653068499)) (.fork (leaf 1163737993836125587323841855574) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 123710025179351) (leaf 136905775325399)) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 136904298930377) (leaf 1168690358493065901385463300184)) (.fork (leaf 141303956119769) (.fork (leaf 4473305) (leaf 121510733439131)))))) (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245066907) (leaf 138003676356763))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 141304224555229) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911)))) (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 123710025212065) (leaf 123709890961617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 123709622460577)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 4473317) (leaf 131407277777123)) (.fork (leaf 128108608643239) (.fork (leaf 136905372803303) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 138004481728715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 132507057873069)) (.fork (leaf 139104127639725) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 139104127590573)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407143362735) (.fork (leaf 1223161534459014884902752075886) (leaf 4588015)))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 134706483716307) (leaf 138005287166179)) (.fork (leaf 135805995344083) (.fork (leaf 135805995344051) (leaf 138005018599603)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 139104933028053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 136905775538391)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4555255) (leaf 136905641238745))))) (.fork (.fork (.fork (leaf 136905641107641) (leaf 141303956185305)) (.fork (leaf 141303956054201) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 4522489) (leaf 4588025)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4522493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555261) (leaf 4588029)) (.fork (leaf 4432411) (leaf 141304224751857))) (.fork (.fork (leaf 141304224751841) (leaf 141304224686305)) (.fork (leaf 141303956250849) (.fork (leaf 1089541) (leaf 1105927))))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875)))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1531963) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665))))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473))))) (.fork (.fork (.fork (leaf 96216998600721) (leaf 98416021889041)) (.fork (leaf 137998441078801) (.fork (leaf 138000454344751) (leaf 138000722780211)))) (.fork (.fork (leaf 138003138699351) (leaf 1204235)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 13825564750) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 1204259) (.fork (leaf 11275493416) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 1204291)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (leaf 11274616867))) (.fork (.fork (leaf 11275624488) (leaf 11677319203)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 14228414548) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (.fork (leaf 117659019165736) (leaf 131952670539816)) (.fork (leaf 136350717116456) (.fork (leaf 138549740404776) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677491246)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 131953073193006)))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 13087703092) (leaf 113261777895476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 113261912113206) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379)))))) (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 131955220676686))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 117661971955796) (.fork (leaf 131955623329876) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2744331) (.fork (leaf 3022859) (leaf 3088395))))) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3514507)))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563)))))) (.fork (.fork (.fork (.fork (leaf 4137099) (leaf 4169867)) (.fork (leaf 2302099) (leaf 2531475))) (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2695315) (.fork (leaf 2728083) (leaf 2744467))))) (.fork (.fork (.fork (leaf 2793619) (leaf 3088531)) (.fork (leaf 3121299) (.fork (leaf 3137683) (leaf 3285139)))) (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4137107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4169875) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2301987))) (.fork (.fork (leaf 2482211) (leaf 2482339)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203))))) (.fork (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3580067)))))) (.fork (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (leaf 4137123))) (.fork (.fork (leaf 4169891) (leaf 18322096168)) (.fork (leaf 18858967080) (.fork (leaf 20335362088) (leaf 20872233000))))) (.fork (.fork (.fork (leaf 21543321640) (leaf 22080192552)) (.fork (leaf 22348628008) (.fork (leaf 22885498920) (leaf 23019716648)))) (.fork (.fork (leaf 24764547112) (leaf 25301418024)) (.fork (leaf 26912030760) (.fork (leaf 29327949864) (leaf 31072780328))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 32280739880) (leaf 33354481704)) (.fork (leaf 34159788072) (leaf 18322145326))) (.fork (.fork (leaf 21543370798) (leaf 22348677166)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 28522692654))))) (.fork (.fork (.fork (leaf 33354530862) (leaf 34159837230)) (.fork (leaf 18322194484) (.fork (leaf 20872331316) (leaf 21543419956)))) (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 25704169524)))))) (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (leaf 32280838196))) (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 18859081782) (.fork (leaf 21543436342) (leaf 22080307254))))) (.fork (.fork (.fork (leaf 22885613622) (leaf 24764661814)) (.fork (leaf 25301532726) (.fork (leaf 26912145462) (leaf 28522758198)))) (.fork (.fork (leaf 28925411382) (leaf 29328064566)) (.fork (leaf 33354596406) (.fork (leaf 33891467318) (leaf 34159902774))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2482243))) (.fork (.fork (leaf 2482371) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 2728003) (leaf 2728131)) (.fork (leaf 2744387) (.fork (leaf 3022915) (leaf 3088451)))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099)))))) (.fork (.fork (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 4137155) (leaf 4169923)) (.fork (leaf 18322407502) (.fork (leaf 21543632974) (leaf 22080503886))))) (.fork (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 26912342094) (leaf 28522954830)))) (.fork (.fork (leaf 29328261198) (leaf 33354793038)) (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 18859327572)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20335722580) (leaf 21543682132)) (.fork (leaf 22080553044) (leaf 24764907604))) (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 29328310356) (.fork (leaf 33354842196) (leaf 18322473046))))) (.fork (.fork (.fork (leaf 21543698518) (leaf 22080569430)) (.fork (leaf 24764923990) (.fork (leaf 26912407638) (leaf 33354858582)))) (.fork (.fork (leaf 34160164950) (leaf 17517379696)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 20335951984)))))) (.fork (.fork (.fork (.fork (leaf 20872822896) (leaf 21543911536)) (.fork (leaf 22080782448) (leaf 22349217904))) (.fork (.fork (leaf 22483435632) (leaf 23020306544)) (.fork (leaf 25302007920) (.fork (leaf 25704661104) (leaf 26912620656))))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28791668848)) (.fork (leaf 28925886576) (.fork (leaf 29328539760) (leaf 31073370224)))) (.fork (.fork (leaf 31476023408) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34160377968))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322751608) (leaf 20336017528)) (.fork (leaf 20872888440) (leaf 21543977080))) (.fork (.fork (leaf 22080847992) (leaf 22349283448)) (.fork (leaf 22483501176) (.fork (leaf 22886154360) (leaf 23020372088))))) (.fork (.fork (.fork (leaf 24765202552) (leaf 26912686200)) (.fork (leaf 28523298936) (.fork (leaf 28925952120) (leaf 29328605304)))) (.fork (.fork (leaf 31073435768) (leaf 32281395320)) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 18859655292)))))) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 20872921212) (leaf 21544009852))) (.fork (.fork (leaf 22080880764) (leaf 22349316220)) (.fork (leaf 22483533948) (.fork (leaf 23020404860) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 26912718972) (.fork (leaf 28523331708) (leaf 28925984892)))) (.fork (.fork (leaf 31073468540) (leaf 31610339452)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,43893531317140859200334999466348547,37192959747954937597957,29856974738307892275596510602104839,337644682622688423273183280481670402066,26611551472501694385986224773140502,20771693305280312827445610525757464,200727545178449032575217684647669960731,186104251986542214890497141950568992797,186104251986539797038821883895200616478,4476666847251496850742612987935,26611551468874179003327384360587299,22717804197570936019325552790081573,2795589178279578608743152335584827031729545696354209435689,43567507215594198805125342282715179,227315350190570389196951895310477332530,42512821916204311943080085215842355,206045106109574001498458168018311352373,32886730854116157514563312765433374896712696565817,25151990491887668129870123727786043,329669314529127012267222960764056244284,1644360053834124851059899494347431228936253,43567269502090665129625028923592768,4753999269073820604872522731585,22717804196366732980586532435136579,3169205089899514502266808700996,334986226631124635566015735788138664005,140940972102,145237708871,110339657801,281815159004971260743622292214492958795,3644650234838908665822849798220,252573765135816230549585931148931764301,337644682622678749505226878858565652559,147387617360,42269670743487100654289191162679378,29856974738307892383682901658996819,149531234388,129667010645,146314006614,212692057483959033993285391561339703383,310729357443093595971653721,140938743898,3347527697054309484932488564827,129667797085,146311647326,334985983202574757716887362800646361183,3644632100508856551023087980640,142011240545,3288099320137791868688260272226,3288099321908733349556975439971,3268289863133344097525284802660,47375869029320258097253,212692057929625910616795628322530791527,6154882267793533346930356730734165266135311712500276596842,212692057483959033993285395959386706042,751372616804516855859099724250614324216046521210933383,5100672010887470197122462839642515892078715239067285983375,25962752021863400093065534578921770,227085899201101902962156621812963943610701923705103969552411319533458110058869,212692056859963508390201584337504178550,26861107630853814260095,745377902106733889013979212525296150632560916209865111,50021464261086118042030225072187542570245253652798812101317035,409775835226817479000534622141687533870519594571720659578655379886,409775835226844423975605105028449897865381912744227316268949311922,1860309398156054135414470327814635265721926297945269988093994283421942105166877146,368590837994835784848666005845690013581229925195172059130162616643715301315469731727092682962347751071248500243904977302463716861466025543267944161178819750129104654847]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 12570419850845742480164450662622971645494881969830981029627927790199362180597961119729644003227647137898056128479213566091620441034038246721314290449242400383899856764217427003827170058094637528586223696604990150700532740299539692836104103383473115041971751185318196289558481390234755782765326606626606163960527615551616159058272619207757896343497019178984302011029892543887460363863562639861083008896251060327167163103199296837546595341423695955610302581233799540506899026386502955772469628855336728851285935715159764994844423447668041387023677121270327951095944790313570267919164757779054885530766810407713201708245792269091142345021408477786861514344582360448023993195639656173019052739804155207905532156811119398936140009987823533503454715893329427238121001122812363436724219574908225636021119431252430525194882460942986482301223588415673002377031689527608373251104589697395441437984835404790280253688672559403571723501278834076559651039609400775828582999989065288454862596006841156391487680077039336395004915509277517605485324899592485645039353362941283075951321354626252398630333926960183102176864025046273735293482856134546893933440203571343565853358695460897264475604571006012744024955929640716758619895530606330854956132920599573299613117852688863896922074738745869220707539192231099932478215352037762165017852150671263788829866398932275717264990757260433293967747013574515571171218308639004904771310890753392394350115687747697225647191108182321336606343435445394525115256233934868474987222413694609439845167529559984737755347642125522532296220816406328931086735063372762341397183632478153551828835856828612939112490526149304322358071204893783821037841562145438257891763034406057780651368489779494741012255181903752452722466292277336133127239171070122265090271119447285956619828542986492263585509056495627034694931146879521103292404596153164745881957474244953049181895354247576267921414513351439747904328209143613957095411050172254802278763004981206051670403205779583625812041664378552949041270743014518156708959385758758725816519805753144776982852443337290840436208880886329903730807432462250655926288389941368955810137263507284108071980572449631502360432557085074310436201783967672368098515084946873551222320986740390085812448713520339234834767809391112868612562793506530973557464467626740704021370108669887425309893775809026779885553871675843062133848818205424344905288159919909070652161756794127519852561516467302019428097748080845485732026823580159068835329493354361584621200478942161731662071166431321650741769040744487489625849317040925539345926006056476937834909603704822167295379353360392893412606139766684332528507838885442640858800368808246717626141437167371491417825790090614212633717360270033963304340593617283190737519382128614513399632104105579675795276752810844957701011762703063329277543436501033549458573852718080322925064346753354325314603974628807215225615395841025844372947154310742520907113391986795730052575107980440331910442692752294752526008842543187066953834908256577584139508512977249718507027327964738245404873656048171202582370105945592747699137843364036325567266326988393261506006470136944926094)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3169205088866370713557492830777,265862476172014914599720371987679810192,26936109646286007343011323707789969,43162096766047774152942870219264661,24989711368122979023220606944547479,186104251986539797038821883895201075864,751328401830199965595201289394025873053751355124290203,43242750948432238402841872903017119,61873980822817709363727590869100337615408095113630253840601761,40242836255903469238386607994999459,285803329997958015855437189731939979943,30830530399284353119650688324735656,41216362200273177273388948142854827,265862476172014914599720371986606068404,212690516010896621932307325074059301559,2341300877963929563555027474510490168103611,265862476172013705378752852179152278204,22717804197572706780649241734025918,25962752089563983969351706162401987,225985959678009861941595997354538439365,20991059122413396394880622495019825286876602735614118563679370861264811390270197102661514787704963920589437933884966548116167,4912455596463784758257670165193,2911758289621937579575088452298,2562385144223471073586378420280544010182772947366041498537412414437976403595876813779064303257049835179294575019822256844,2341300881777161219535163002771723456516813,25962752089563983807211123655054033,122047429718497046194311240301905140033911867413207,3961659608259324773984574608090,42594189297145527381072347183256284,904926329428335689829051586817611761017918249923355647454965790743880036930542181397343716036705775620829,4575714140242945341170752361182,4912455596463820795857493037791,29856974723800339286011030179058402,2177964678688214697677821434996383518560998,10220398796648773427957940227062595018396812555007678576311298338118766060362267768526648223873158988213359335,44542568424457712653901311507501801,206045106198739534249954757431967027947,1644360053834124851059899494347431228150508,41945152189828673927506035142103791,372204367044940739490769006057225261812,111011452503990635172109728063708529515804767448557449683738179890816793086033869362727521081920426743,1408687486448392713068984534490515014759569891421060629818913570625334781208591667635548283316865226714888630846203507838428683277050,30830976061325863755319076650914557,200727545010068633427437175704557556480,10073614885225408851214847689763261454185832395700908584392092652398002996292604740810167036474110944273863426,2911758290802529200292499755780,2373977959347879584934389398718513078211335,26611551472501694331934218119287560,29856974723799453788243500499112714,200727545178486508832921899181491557132,1644360053834689409746400777396955475514125,2674044785497858175912212894478,904031575804392245143645056591249485087655456158094096,24502874109260193320881697697501970,24502874146735860711267074377716499,2562385144975133135995406604849059497908559409556737981033609022268122001460053609830406286139335816176137225447531451159,5031294213457524220588436394776,265862475865002157194043504385235358493,38944454997077333451023074685096734,380176407275923842260080016913644009504578146004177695,25962752089563983933327306921513761,206045106109543777467506061348937241383,32453915510862602248077773164024617,25962752096817538833002882751959852,42837340469862738669863241236419379,43486615319706200879726026239841077,10055266896297488376901677826058962329741784334672692181760956918864436781513947132077689185451300436811289401,10128658852009170665273224094708629111847274414326077177720559761724818313548778645935929779150824458781037370,45110475893359959425771834543510333,45434994447018386152554990564086590,138791064383,138792375104,138790015810,138790802243,138791850820,138791981893,138792112966,138792244039,41944676733798531495709248820712264,41944914447302065171209562179834697,139867362122,139865789260,139866051405,139867099982,42269195287456958222492404841288527,42269433000960491897992718200410960,145238496081,145239020370,145236661075,145238233940,145238627157,145238758230,145238889303,145239282520,9926830973802044274471755152463927889974852236394138592472886966677239932222941713093685849075062900334367577,9926830973802044372251471855922045461057176695279268438831651943858769100452991982825768146477133398364230490,43893452030941640426186517068976987,146310599516,140937696096,140937827169,140939400034,140939793251,42593713841115384949275560861864804,142013141862,142014452583,42918232394773811676058716882441064,143085310825,143086883690,143085048683,143085179757,143086949230,143087014767,143087539056,43242988661935772078342186262139761,144159052658,144160035699,144159970164,144159511413,144160363382,147385389943,147386438520,147384996729,147386569594,147385914235,147384341373,147385521022,148457952128,148461097857,148458738562,10147006840937091139586393958412928236291322475354293580351695495258384528327436254668407630173634966243611524,149531693957,149534315398,150606156680,150605435785,150606222218,150605566859,10293790752360455716329486495712261800502302634661063572270901180979147592397099282384888817572683010183107468,10293790752360455814109203199170379371584627093546193418629666158160676760627149552116971114974753508212970381,42269848960903835281478738002482062,42594367514562262008261894023058319,42918886068220688735045050043634576,43243404621879115461828206064210833,159518069715737120298897820064782914450,41945350216704183943947613135672211,42594387324021037397513925176824724,42837994143311386508185462827783061,43163225779453746131677400647472022,43487744333112172858460556668048279,44542112777886345611356556604085144,44866631331544772338139712624661401,45191149885203199064922868645237658,44785739406633699313910045381366683,43812342201985809133755960339600284,19148456740462739700920826275926941,44217990394058842542234905365320606,159526507950930367488157768059916391327,44542588233916488025066368329192352,25963197756440607443559670334100385,40242836246231619887554211526120354,26936753373896771997326899487871907,70047594940076596211936798118121888565110888204298943192052543213704693080368321746957729772802681027555590509476,70047594940076596211936798118000471759346780137366476822876073282039542652927563026879491497193999509730264978341,36672854840490146402280107889759142,26936753365434291260024493385880487,37159692081219339868212979138925480,29857420399139886651724736125899689,26936753373896771997313700248064938,32291636424574613711617968346076075,3169281252668908119266956415916,3169281252668872081673844429741,4417277155666058993050818909102,3723878398533908730527935632303,3723878398533872701730916668336,3723878398533908756916214698929,3723869935610413541557664486322,3763492480381300689683561190323,3723878398533908756920510714804,3466348180898894755140371157941,3644650234838872628229737812918,2674044787859293618926168249271,2674044787859293621126533813176,216680227991626147812073671582868935609,4753961791930654664802058638266,4753999269073784576075503768507,4912455596463784758257938600892,3307908780684068547398021354429,3307908780684086572792720855998,4674761433972263605541853205439,2753282622960706511864854680512,2733473164185317259833700914113,4991683760158784831759117456322,4991683760158820860556136420291,4357848780225334956892925727684,3723878398533908756920509666245,3248480404358026903089242706886,3248480404358026903088705835975,5031297842006212819711761978312,4991675297235325671585865274313,4991683760158820886948710454218,4991683760158820886944415486923,4991683760158820886948711502796,3565412400770423373424913290189,4575694797429831507103957062606,3288099321908733349558586053583,3288099321908679299764377228240,4753999269073820613670764811217,4753999269073820613670763238354,4575714142308998702820921643987,4575714142308998702819847902164,4753999269073820613668615754709,4912455596463820795851050587094,4912437462133768681051288769495,280485769175771770241790212776003834840,4971874301383395579727426819033,3446574990340905884941785371610,4892646137836059539611008308187,4734189810298395324043813131228,3684259480983130226464554357725,3169281252668908119269104423902,3644650234838908665829292250079,3307908780684086572791647114208,3307908780684086572792722691041,2674006099871630507778622297058,3248480404358026903089244672995,3248461060364195340917863093220,3248480403177309174984658392037,3248480404357900795702069695462,4496476307207441694694159094759,4476647504438383016675817690088,3644649025913053013600563106793,26936159182022499016046890506032106,281816538773338265745710202053815702507,29856974740725743464459209144701932,25962722379003041012127721604518893,25962722369331634563314672255538158,3307929330356966659838521578479,41216391921713714539212265485669360,40891843652658051479112226904380401,40891873368057206489992155247580146,26936109643868155703786464212030451,2562385144223250897718149481054658375300869983120091644128286280330439898122642785445538176156625531586172083136756814836,265862475865004575045682733644121641974,30506011848043777960030392737829879,30506011848043777960030395153748984,26611551472501989533895802172478457,999812544253998590460794385441513639343217746919920634,26936753373896771997313703469290492,30506011848043778176203183173145597,29856964820279139505146324918506495]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 184849931029429521948931768223562569380437135130418970444284636981720892836448096218682259192726965356121353479837774085434649304108439604362421124069750551796453648031624306393692548912734654205607234604899857721844085891475383858835875308656786745252793547159264977574161246933021840811462450969133945441665113693170455051058448374173025480026521055878877697974956267032182028298890619784982602563044543518736895621315422579356503503185327627066199015393260506848635062928864363651813669108591878434734277028432586436585900832668772197725223674773967446394774024378200233646250766604018450915826350158049193937981769069368532751900609655539515668845219741416400444165758494617731912450834644532039779735204793531165035516119290497303480738543225895378475165917229824075038979874330844734108201992599770807317963776955719470425670976672769432923064469961081113774086490031960511019278072150542381507247329557582901744014096197490584864352821963469896953375577174500694827759504493381790833198839342129182773472313208354423933744302152849723556845661432980942474461780851459507435735622733448070086346330434609112687879205724644285663585337402803855900507608273600678055055577224717505679795466625897160506278868808701314089089393006268826128592557357068599923249136763560780919120493342684100154898461124617352690639989638027290241254241067826479902315533732276417573666089036648241651340860355744268542687096089154194017938803419526939989290744376702115757066933336598313485435633908354556225313269755042573649280326079048827226630600366092903390235133135801912526752741144918489641682918436322397974676979868435945498851877634763041985831918214773263136581760480299184393711628259308708415646630010695560763072627208256942553468962046808877643717686514167691417429871662866839229082400714229620705537473553446359476329371747828520818270936417471730373277584754443989147974490589160910822297432771339993798056022674698904082613106548047074109245077742984453456197747456888296867969051822050090834216047037330333036897058567070197617836503186853768611014790926394968597626167063152176004544175945502697183402232361335821802616460509864502706271146676932891100833747520004019776286979639005271014600232828117347007999812274888964555394721230635226780057609699800267949719494414060259637491518321627736049159909705495039003731954653680495168713009631855724904832641070276388667553508427583631977481658677675709187386509665986648092047884855431416061878409589006878625875058527113054667943254420281707142982138895643246778978145690248453025389353782383015227106900302143765131896951378339209234062767040733807960543660937144386388766622012740027784632323095439679763784133039816680561848847795170069598955768106729504242354507470895921278493947424310319729812009812856276431774298080573493345015282988160476444899179986340427596768110406431662337893896465391766578714783940316124893360631944249166140261392914431158455499387703482952625657511026818193158446268681945082959589838113485350940608710770347633021713421600945605507648570545218321442016276836984951442761713346320976054671915039271581669226958687366543713151575396084421367250413972377023419848700999914241601508428973327542053201166991365818443617441259772076023550704746638507401609367201296197663658112003193281457038310955200064149992390419526550069558553187356749157167895283135360814177095945108799976891773758364284167926674409903395625118477848874079205422436732692487325171242043511023949070817576364650008882920428275272521035442686807771736103392511155060597133519476505460503545964785743654342018560296504408511580396949756017762856710191971790032809449817718616645819265402590146806646789489900176878276491651952955713358030036515583938211564879110531986512946859170688887847548930279491338786719659290469513199037501606174957464412561247517705122519235923596026255529439250936984832580365132360440769302023412064292350088413863409512237533595925764299233931420201356529227899447008740743630511558408158758995502512086448374088696904713474537977666381299796345855934916)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [38944771949623418457329287430149120,212690516020814649356533831414234649601,81320599337386346930145093602843089081241623171055811514742795051980284354470988523584383894894605367605544981510,7602057936872654852432700430013319804888357645171176870927,372203474579307724337596985681841820695,29856974723799453788243505062515738,38944762012251852933385782236812315,29856974733472188510733840984478750,212690516020836410021178806148493480992,38944762012252443301271329315492897,38944762012252295673273344550507554,2874788520043643710325391624171279861748771,10055266896845168831349277345555866071847560694288836142917024929481777927675579449602469748167339445982434340,1017796326450756385323303527610906519970856638473638951,25962752094399687247816819930993704,3961659608259324773984574411818,10055266896845168904701968099817346856555665384704175953533804891336579511556813721459029760030949670230529068,106066052055253374378616006709090222466923001871917217854329902,3288214172222996160144994604080,30830530399283615249887734573470769,372204367015233805325378681560091399223,25962752096817538851017283140588603,212686865177187307444816908431369081916,311059148824479106846165886140378911806,26611383109028836191610010159289410,10293790752360455716329486495764142989191878651918878181999400701753138989269989906167716020127418764935402570,40891873368057206742228918752416843,265862475865002155865607695309296112717,265862475865002153651944363268621472846,2918337352985941592883281858904180409832527,3288099320875715681430851163216,41216391921715633288841700593538130,10147006840937091139586393958464809424980898492612108190080195016032375925200326878451234832728370720995906645,265862476172013705378482625205320029274,751327671079381300143742187551609514912241527158019163,2373973971095984761285114265297955621311582,904926329428335689829051586822134889503750913807088889056867662144398395706543765930135027912014882247775,41216391921713714629284258033079393,25962752021863252519134941309998179,34401432955729326045929113350575206,3248480404210543035688134415463,2373971972710146969382724395088215125955690,40242836246231324307301269463536747,40891873363221060687834253123818608,253903155380974455616898176337311634545,40242836260739172444787531461334133,40242806545342526317202417183528054,204715715527663444600999124053932512380,38944762012252443247225932884710525,3248480404358008888690196354175,9927160217100231304513909970577970112664608192217673956442719726210584112125623208187661779825713879682487434,138253991962742876746046859520825103500,20991059101478675034819612019005010943070576729230500858830361450651928634565875077234987440675873888657485817505948916356237,26449272401930184010181749831210126,289791500574969112473386972039515608207,337644682622696886934710375181049500820,3836087548218650282393803440915119821295817878,25962128096455789640779783964759194,29856826164950110480566163481203868,40891873363220765341772897511543965,25962752096817538851017280993006757,200727545634048443732645679314963469480,3644650234838908665820970751146,22124680549787531966599505094049096421189522605,25962752096817538850997489246409903,30506011840789780536655439535543472,22717804196362452921568692107744434,27098557110553816461373319265326263,3723877189608053087101741962425,312791155300703245318813106819775753107285388030433952125680447178073452400236621777473991461913040784247098508940477,30830530399283615249872344632399038,29856964832369726425382651124257988,329669314529122173022133540928552867013,1287202962679106736687261877917840783126101621098419398,26936109645077081469344695127151816,3723878398533908730527935534283,3644650234838872628229469377741,30506011848043778176200975827375310,353584951580955029456525739244800513232,25962742186043669632272908510729425,353584951561122601090581810463697343699,25962752089563983933305310782461140,186104251956814728986137381747525162197,30505942512518736502702754286441687,269408099157033899893044085076450046244453651451057369,22717804197571231167230731606037723,26611551472501694331934220267066588,8550731804208568873527441176513729462810886247237118752792489414311467605676552071286335549156678880586732765,350936555684355638941192705867319153890,27098557110553226165562959485932772,354245183993957794326849152608494523625,24502874167286566609022247913329899,25962742176372263093370273354126572,22124680539817591831485038769703506774580434157,206045106109574001941288112178397484270,25962752096817538760938691644265712,29856826167367962083766625080087794,212690516010925636152086164764332397811,3307908780684068547398826661109,40891873368057206742191543141799159,30830520495764333570149508827223288,289791500574969112473224703885473125627,20991079307323585645392306662954516002637818459680032380209601351460858984072754156261991202488137877928694117888724551439612,281816538684202956582497904731738084605,10691527065739337668168565762784531091430911583823256098047,186104251976621769614739479548425147649,227315350279731086245170045999448265989,34401432877147376757435356195067144,41468604950067456087310,34401432955729326045929121403639061,26611551472500956462171267321206038,14385572634147649833468480811675125313781691988374443868301228796648117098637718916965411762312477,25962752021862366931282220647486753,7552976174660364912564403182263224806568370985550567707938,186104251986539796891247931305524663587,337644682622688420911333418336500749604,2308629782568754283408842757536114598483238,30506011848043777960030392468411687,38944762012252738467188707616101672,22124680549787531966617639276617321827729315113,312791155300689806850360044074054977453719480361339312027378696329399401626299168145207296894119327586202646866924845,34401264517302033909627574474216750,20991059101478675383449320701292321713206165304842453938829898405636942856226842433441177220522279568763432351078098145482032,40242836246230734389795478748697908,40891873363218994328232227413595450,38944762031595994230822947792098619,2308629781919647840565619933301245562066236,29856974723800044570442618959861053,4912455596463658604682418623806,40242836246231324739686416377222463,40242836246231324739686415571916096,3644646608061341673967591003457,265865153450081387399248813215248291143,4912447133983083493446827644233,22124517209599111930889837118966118070140540238,265862475835275876673440246468148991312,3169280052597579674625787073878,4912451970867007552095396336984,212690516010925636151978058582066206041,3723874771756197643273661879644,212690516010915964745421159140854601053,2341300881452504015382672551962631566988638,4753995645838190659735691203940,2003795266946496588838275863450103894021482,2308641080357651632479820136886931633214829,285803573386873259675482277098955412846,25962762000337853134059480454010223,4753999269073820598275452966257,351586728002387962581041538487933834611,30506011848043777960030401059362166,25962128094038233131441306458690937,3248491284690277327364642051453,42269383506330724808859309045880190,28234342320872701009443105454855551,29856974740725743986883362989512064,186104251986504738041974677508349728129,1862167348761093205970323260641212109591938,54455112777958980425091,27422946905149826026989546490664325,8550731804208568873527441176528550850233262720251335838873601466516686163713754063483386119909691761180644742,19148456740462739592814643741037959,21905774902143333542426947486848392,21905774902143333542429148926023049,21905774882800077508576728058008970,23853123972658047144816119916893579,23853123972656866553195402505590156,21905457970150020451226353882207629,36835133924361464071286379633546638,36672844918835944825018471076173199,3288105366537777359709937374609,3169277632975053047279622985106,3644649025912980896623501022611,25963197755239945819331059543709076,3644646608061449760358647895445,3169277634155644652601455580567,3169280050826692261144004302232,25963197755239945819309065552827801,3723877189607836879129082041754,32453915507237153225034192329905563,30994037522091017821621812698256796,5268813058533514346204580943261,5308427139790646515001352918430,5199430377267353556949168985503,5239044458524485725745940960672,5199432795414176724581936764321,5437327665273008792122359420322,5229169955971864506967905408419,5467009204911340248280034842020,5516497788721093635854842369445,5120204632899912386988392813990,5437269626206829298261298419111,5476883707463961467058070394280,5159816296010221388152397010345,29856974740725743968868964479964588,24502874146737336648951355551454637,29856974740725743986867969558222254,3723877189607998975727633208751,3723877190198438927662693782961,265862475855098636879760462186579236274,265863855375866753692341680591165986227,19472222495993072064118043697124788,312791155392476794605545727123389509584905204906080693614253389735468855798888373407380534623496684411615761964045749,30506011848043777959997407119578550,265862476172011286936547585587996530103,204715715923878000761675388690687989176,312791155300716687341949151959551223484281019947009672430471495592897543845492190902352102604713477054053129302152634,204621648525601571337586618223614160771671452456379,44708187053592298375643174817816980749517728393273504479255424418922854049254771817889528221139626729239960626547497118045628,993848156205877428237179536917616913653569662451258813,20991059128571162261818950501245759640034962161998979437419770141558682499380982966801235803012230180846911660900445440808382,5659071313056690220837006467425981788275353909244374752060986331041339227775439601528721901243284972690139777556604360128,1676260544721728074391595157167801099542558120644515265,48552154674371923908035,14585821418765235153693014096628520824525695537345380065483763947381450197929653968530064457962948,14185323849530064513243947526721729803037688439403507671118693645914783999345783865400759066662341,55635704398676391728582,330041766593454182076880327,37159692092101738298115086899844552,26773830569670458164952863059580361,43893452080509369971880380652950986,3169280052007283877461758481867,3169281252668782003083959244236,91714892801540740355956259979051239862490114397645,45369243022382546974608537618080433191045848935697798960515744324387481248777546510737014635289203414651521150244955713803726,36175689439178211602841282442540258445528613885391,105262583033126436868710354741890553928132723007791325388051920,4753999269073820613670762747346,186104251976636276724538826298281399765,26611363294734209913816903898600920,136649938393,42269383506331905562609613042521562,180784175838518508550489500568850273756,212690516010896621932307325074059072989,117320226270,22717804193947110634070183063885279,2373971973440353332822661843203198518171105,3644649025912530536666133599715,388070205934956382462776806,26936159162678652884555691091957224,26611551472500956498200064340235753,30506011840789337598651277476894187,186104252313359593744520944820638881261,364893450808846872976452720832508138990,43242770778445114142980012639426031,30506011840787713942842038577436144,186104252313341461628114156462893438450,30506011848043777960028198278010355,3723878398533908756912188167669,10397712945570617615945725303490012755056937134997428770294,1644360053834293267727412465343777556862458,40242806545342526425350395924059643,2177945404801116451703865372547618703939068,186104252313359596696414343177611482623]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6654245549352735482096265612761564687469957432777464558275586706734149449176243275309060985220338552045574078547056461808010771969925514352693397466685066543508641968550221891366568492290834269971622328264597843675848622908238601272771436322895941875711126767633924155291377481925845098656135215595726146977072259912117793716921635172478154150137754066854685119965300143424446107145308397612502776682386305293316780017778098719882835875485013675841023976260393910624139926028919732570029868356086480170415799220982421058698521420241399241624465833864807750702729691683695004395772629021696184455138502125503509270690609881946206407292673637082732718712396298729660326367077159892715346431825400296153514922278127541488133644357983065583675998940219468430451184122278201587718054352160533998075269888854778888379048146032525143211829445890772838118863834655001207438763217468093430520112903880829015789286944469877036611733182574302597755256929950545184260092021415767700931340851900358340769291051566661929676590166420576784618021963106765327698813842568695779934595244636569275001587736514625640699566929199533471888503186073284714000144462603688299459940407029596645832660188869128506515296070958835817655526035311078850303624201627045073353728465320814740167712693290500223445923301896647934501608959907913541709644720908197403451896183785226117499122964769737751268499088019519270572811228727994986778192701253335833919899009807318420609012388024955252766736858059606259004317898350387195214480490012761778118557838987374786194549248228427983606095499147117719483809086621937813068605558052703941358279986889085229693586215574813244339208042130417338656151805047928269934809281639335096544061251424318623026466846417447670338208158864614170808282452337771549225487987402039362445671872175730421124394934295703988994685724728180406483782916711994090052744680579413815391199583552017563461136511848794563554498783939408645622219722624930647323287164648593034849003569001193467397359896863928420671856247084751414939234513207512158871192899629649411547736056607149720483606485335211983706296437532085999525646753884456316577617255720098677788231519690173738161765032941193013403555868368899157664136840827996144729484880536959657996117273719617772297277336328007495462951770468996387256269061949828764748922648020978758208160592506476507387202799627350060503994956942802509060527408571498193385525603935267998044714837480714822862348044347832946324377390898328783789085068517960737235751573229593692192891394106283571519829912018563576378838674651915067570573480245705574209943574346639748297345438948483020117921680277010267638629680261641849695623025608084697417049333470802692950459501103583300555420644332939435509295686840820365917307180986886663530528172830250405670325350029368366707199619780293338496757755244205389414235119276009519589933713589955176402151859405864345294588889080022197107965675570801276794253873005283483227387652608621042050116231821386923469047529308366055513240391669603399655390535563626016483453377921827219767444506536664727439205974871488839903083328570287083526271029095745547833583810151766323101451315877866584743527350779090827540330007489321265729380725147381510705566875781409385675009357501529275761892154777985955896980137060031235281670737571231565546511164823306977999620268655913419722116957848746927063076130841859962266676203497569083473186026496572561935159819221821544373742731896955186033502737899989277064326042582428159832396514050870063974412552105191913092017355078634690523554961345305929235574540983815356041263394033892094333003448111944056769581752829656675208884049489863095098788151178160487556155082054990650672080189526379351564579477679187233018945698673785703252528925944211545053508340872937546380131888280283626078347196774940077757741926711880322268259614272047681206510277582359267757291893538060431492253133921710408302977426202651200855192967996681789409899132685009889945386936558791998624297614006379717206676360052236656505723790945283807115979227472066658284370275269018667557319808566221380781068288391448304659014385311759090242740296787699851565086784245482)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [37159692092101738279995128829875713,36672844918835354475021980060259842,36672854840489556052283616873846275,40242766921589124758391021220959748,2177945402042579981707936028535229224818182,1256566253950250953870752343648728281903228784198722627969645462942359724719176484751519130544513203934728,102286267913,281815159004974887521045105129060308495,212690516010925636151815924593944466960,1595471651057511637145781069908116348316134054427727377,329668097554835392978500526735466337812,2341268975356205881830385299460412090521109,29856974723800044570458016686970396,30506011848043777960028193713591837,353584464634741726735062828236680893984,40242806535669791468611287131788833,343611846874858987872655140025574594086,21905774902142890748511584419681831,32454083870705731396463146419361321,186104251986515618374477320955604735530,5659280636666005881952448919882102669574227602540415363897804346044282668970182379933332821590297584345556498478553732654,212690516010915964745403122748622673456,265863855375867962913309200400767260209,29856964820279730287415817493976626,25962742118342052648240021454493236,3169280052597579674625787303478,348928596598719402675954264545849153080,38944762012251852897356972601284153,22717893406630182542727815610242618,366315296692171233885787711,26611551472500808888218682208196163,2562387610757053458006655055005471933830396922609004628610705253882336589602592715191970756165566109454036914359087765061,35569520287437729044042,73348596419514594498124,8029210258143395572575752797456063657709016656,38944762012252443301271327436412497,38944762012252443229207136328717906,1113222590450871484395076037692347516833103737682132972610418214285865780364307152322948428495737751443028,40242836246231324793692236832839253,40288013329350044784214,379787894583852399599804113616067857199809030857488827957680570378576477360064597993243142934166636811061870072047206029089412697,44715231907040337172058,299838397724321049574905437,102820976222,22717804193944601282339434295203425,18824324433768419273541641257096802,281815158925745516080961155106438649443,42269215117471162128203851665413732,4753999269073784573876480513638,38944762041267400769710189517477479,30506001937269170889504483959412328,1227449572368795023357823181899833834443719689396584232945514867255158624759049134463832812695176494552681,289791500822561956476607513468725761642,3179183572912907672899575453303,47371563053654512604792,30506011848043778176200983613019774,212690516020836410021160769756261553791,253903155390880393487114028083395925633,348932653486757012514218377358037030531,3773490297352181487535102891653,1132574708316795968929658889488231364564615,25962722379003040868005932969006728,47375868976516587853449,1747832481102477681035248948348208688502411,37930559327922571187854,206045106198705684769835491971134428815,47375868976515513849489,25151990502771690035364911351895699,47374355643907492681368,253903155390880393487114028084201232025,353584464723875827563219733036420634267,2703769857682865580741826778781,3169281252668854067275066939042,11195665625187754118371030811754408379378931363,3248457433439234608620227499684,29856974723800044570442618154555045,5538028350021494868142533614725178463340118930655181400095094070319688282368314222970325383898309286080037123417568286375,265862475855098636584342330034737354408,14317906064598445457302235729657074926240241321,690804603644615505473267391043210667514081287749557464850792763365762629127854793602064999814097170648760046548260523,12848960464113831284714535611809212740503681601742701696684,3016268536164266604342101360234427708220789828257075795629,16054312505960860835339591519620087903315054896465578844822355052759226259403844346670850892732078,16876707997218406375844691342530223,16876708003264511321536722106848944,181448059778641439907432735099429426865,220665883629064880959728941110247462579,539746387153924150805006531880291308184850249113023757987965146806,1317143285667613187598888641217491863435376766791980727,350926333013140101358080030046031255224,11419359166854344964533646812591628272311932605,980554908393378670689491457728,221991379800125964548475226141070137025,159524560086853817837866151363186267843,23550278466502216939998930227277728624161396424,40242806535669791468540917581387465,136925250427841938644420574668698064587,25962742186043669560208717403035340,3179320181825329702613641893583,2874788522477691342063081152862347763979984,26936109643867417779956117622101714,19554471407518985271453898510112468,1377625206665916067359056995667181249959637,10293790752908136268572717487257926273624617458388253892601431721760578957124569447486075724069890639194592983,3763488853012987520906568308441,3288235933625348744044010313434,227315350190570389196951915093632980700,1069699889406013868998261839583,38944762046103104174287089580906208,81320599337386346796645903857786157050364077013372959207184623923600673414149691220331147357519892819972615935714,83086567264701361609020360454845109990,4753995642296361760984998614760,3049098175319041318000252251892515230258922,2911754666534079754208972740331,30587131580520512534162464670553836,312791155392476794605545727123389509584905204906080701842579645363628561711505267240303640838437114076406475124741869,3836114778784994564571212357823830638083544814,23951844287359135757048845456521149511834375920,1113222590450871472459075463533412563010981719704896903799882412868153662431131190114338376995440294991601,3228691499240032483407235749620,1140099527357005117017339476839224879112056811054595056204428166885993936748416242722616734363241842579190,50420795537760240583933042384109827473622100230594404563621623,38944762046103104174284890556077816,186104251986525289929022521747618109177,34400709911701510600104263862720250,3288099321908715335158465959676,3288235932887515029690030364413,41216362206317806371462094016386814,12947516120026046677077149256520357755266402762425876420351,23853213104339695100575195242534657,212690516020836410021160787351937488642,206045106198705684769727405583298664197,289791906777763158809924318839562704647,265864829109788672645582608886605027081,30830500683885788242436133570352906,3307908780684068553995091121931,41216391921714895130745019278202637,3248480403915251002112605722382,3248459852176353591022632310544,38944732330706457938608985564256020,25151990551133297558437166806931221,2177945404801116462586411520497713007826711,30830530399282434243902862874023705,4753999269073784576075235333914,19472222506878865271443247440500511,356243407552692432836389369606797596449,25513157709174282682218376104739414928141933905928956340705061,2562385144223471073586378420288697624886545010892395124368940606719991405224412801381851073420904676779842886075498469158,107673039001695123204156973416685024460807114910776816868726567,26936109645077081469346901666436904,1017796326450663813898155357799849828476367701811500843,26936753373896624423361110571652909,26936753373896624423361109497648943,26936753373896624423361113792878385,1372156757173797700227551428842379989751602,1383003664255448561511985237838963123902946215083480885,2852989180669461425902186087012171017164598,167493032161160870706969569493859604282,356242920626311558480870442357241288508,186104251976621770942905068250017830717,186104982787113248973522363800510273343,40242766921589124632175881371555649,20446471474729963742169049174415171,27098557082746899278730761104463684,26936109630568790988305223232165701,186104251986542216218662715257656710985,29856964820279729855037263354238794,167502118710377494376185930094495569742,22123651523946181098136961205594895231470704464,121319265775386253809068694542347492145154882803538,106265644211640581674403900863913020803055676171799866053334870,167497494776553424652923342283722233688,265863855068857623359001335084450584410,40891873363218994328232226607896512,24117587160325334129343725843839221607292303677431,5871925421005872061740803053536232688334966583562534005334614515721278553765613046292715620687443155467999231]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 278571279482165957733706244012364856468067485170933243672987825062919127119175112413036186821896429565849075206609927230410714274157845946430071664292436807979749373163636246013728044273841332113238238200766224181040183669037463049111668495393878400600485411251802656018446662555797098790928794384123370776576433442091515577636319043435739045198594101809113420184659896498672706422971281307132799082235636620530936668125642161571823385209085965320446170874953715107815616821494535788805392110547198647172895112222433006615339316519646556634489159807249404648825293850690329159733345555677423862671678871699949193833192459849062049033413018979027819289120216914760224726725286590897152467139952589929006875450863817518250873669687897883733803649029212094442207578993355056844492747859802282259170495372774538720066588915068193234216154007444650468886395326376094752869151038165414421630062690014712984048800842874637112598277283684047864018086517893812416355111269145603806916279403220201959951376601994414512093716840496246250310258813695974430190165512121654755478846469372870343615998652424645360781126636039924362884963522392589220737416891283216730682294359876027132030276768065630890409227929028887942257603598045108917167995111504978247165740052031561347364281815550810815705733081714892991978701764016199860083316822979884262442917772267680922173792770340088071728166720196027235232390170229883642806195032796757292160808754545693923695185491111613455978541563865798137581851792172864404090800511646996821139803168317122465305841832818236953730898497312537016196075906412473273228308778967531675228756320694348788713655265516830928275985300179675486208790964506860799785357784898097696420992626338559962214143560286762290534622053167759295265948293211316451669810557073519128549910258035390696432702126292239374869486952078534367415024983204720681290602926754372150989994186968286805928423996914770459240196008853121395755505911370773940810582199780792440256365494136998238029525572608994637087628083360834140548105891007667230521556112116766092988558307995646123236991130510213682209078224681253835390732720125672078943601742610769076537210606459690359086973587953861821975097136202049140123009454633675234883916416712692016113778697468540988292577542263550936730253579789022164561594476293701988423108422837709735506540968548837328027856351153634432778429882872638152819014932749648030155642828422030935230907024148526098937960146453703099588908318772636423952009546275549604391690115274633793385856673092777732624593748768115617969810510607895896039673432788613336421528514878887792410372052066533201294601066567420563872985050876276229050734476394996922359905556215592827590281958657498343736154612606930087127090904671110051750641291705366629738901480742049354392642896997363719197548467736939108844947944139620996596920597877251082226763443822206255319999429670523320376127357072700888490100907141362797587648696822122563138586284521820409233303732530089163076403078937083374169004087299502878905908232203029626869816152830508274257057051015299002736188182266577663230471600123199507736438755843159647021411377005172474650445169392813183722208822464513432250618525168942057161215646160878120241204408177161363461678156741237012965187258144168196645865093380773317349979648723610419397842501361531478487906049901072068537913006117670414051970722901620489130800931111396313070525438971105665181042399131025060222849031495762519419511885452205436080715089310293568450075360533535134689805445373857463610758401230399802917162403139894526307023364470081438751624652076456333529985333074188883808244700618279285602545043184673884173502754)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1484751216127785373920747068845963134423286490103027804,29856964820279729837040461594138795,116933601937926906882782451130246118097861403416752,8478225339785099284374141139946204492772703404880186497422657823499506420163301763058566172875231,25963197755239946611986586878253540,43486684641930401233451228752943590,13070103765463135331502226614322835946057890073998031690216,36186334530543126292360011998665194,40891873363220617479585525315312107,26611551471292030678585439728966124,200727545634010967032489831789606672878,121319354978374359577964099074269142554329829448176,2430960849251397380952111733197464629796139082153449255554891886040827269019179506,82523053139766549309152032274965648530435345718957860406309462842670525941652129258146744546462258140099421247987,5268819102129108300886286178804,1383005125890874026729080467310815207747940216016902647,29856964820278696837386727805327865,27748455844689161159221699807058429,329669314529122175530890734953051888126,220661827315512460072524664324437187071]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 52268218503497825813074072165495478483597668896392345663091237999149844372698900228107650191456758352580313786218467170091934798570832938612422646134163747595081600562088606065216000695840913219826682208372044489103090603305846293252076849865094651602661389718191296511658811960007004226628591223087088987118260564169762108337258974183005684363742513087080140686805111127187301443624983171395161235528992801385761956414354111446729746722283998831755648124692601970996912879388495974141694281844735482101190074155644766984522958101819130675580562096682345491959526825755201817773806830785282325375948295392050359126960494862519329674063765934507838168142137478510272984202149811789679803538274550280111383154753601200081522152323281123611673391576157863120544595758591127074353186681163945475716254744487695684179534839629700613518773127651611040756212907496216137543038454781563226464037786756539535782258077910725797066047753400323087901760859644440489196560377960786224670388594626447514940127881746177279151237882334103894673089582901301674531895969708525170938784354115825693765657156556705736529234612307797421348596833636582435818590620725730057789144241115415120065464327300955224086584264994831956058704715977764531538146169765676504384348977977969093130780048809231975831498750149269353644293085047331189726295615812251696969025551877366266477379409186960380641297299337419793588767022720656903244069530157105977931503232500142956858526856713855627256939013977894814288683124422339559950657366903146326920526215324599177196499543919179739122661719077077612851856705946694469665997126157151683068119628818562748468949456774836628562827324946472382223650521653419893101630001124928786343147849417774284495714571564214405021776918334791476539424043149037928001120638999787815598640834800393009879946275470542507839469969928764701419368014293917137960302379523442452531880169985999395533541984550251348465396089149638651093875762625850603496141714178430741841182798651196709322232629151752184256849305747568160749011619737585879714861508864515481911683739091551260996572963545754553614830022800935524085589666503211129500638821984011679075651934312612589898242093966234228117489180252355488942175619575436402316103526068561218368116642484182520745769451091557157848585562734470249185479260637197296091689649014550065746924720201648278849813172533505651759991182373595217800630290467039483703866240167696462204775958927525492806179328678561296486465841550292540051095249591162283590321668755071297016539152253929584812042780266692288557366012865919678384611733330200880635827777630411265236404888573684679904708745392339186970379285886604611498702198004001160192716291072451626234665333777734112608466031712348782900060769446236463039628938560266380052327834411590907776051773271771249617050182678221015223949)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [26936258217225494326579274665302528,117846611018937547435773807474333765104519331851258767488480437118800759219518953866891863467225094660,45699771006777671586002546243641414029323849991904555601535717145427535079359917104928326357026357807574851625268073273072133,4035078225666223839625698134860761688756003446559984394890231993377399282244957461821472843953617059625649850634811316748,4961176560558081619347790534241222035912385320095973115282539027733009,63885019202873409279970134641513287883870323369795433714017167027580221504552275752084474796450942623010714130964,8550731804208568873527441358638938108972986645936672517497386912037108766814632188643748962178955618575030805,184168653947468969907482902356989914389424039926295,2177973983284185192088931761632634967267864,40242766921589124326005875112581660,3248500954916242623680628398622,30506011840787566422932642013616672,999812544253927809734632836563739448069161348711422497,3308045391662868248526655527458,312791155594304672813306247226280609548446399020877531267146711188674114237374845278577480693869028521660611855227430,2674044787859239593324167928359,379785911415946027801548294095107534784056668367282668917506998399451012406383903984517833575143580671892466155539295796096768555,40891843652660117640569063149836844,4991675297235325671588281195054,354246563187936337726579473214343551536,186104251956814728986173395150039128626,10055266896297555155013064183749415081843732772155549664370471305105051546128169786138369877123966609307834931,69453588510943375320240903202505163862295394692177390723016910900804293845435285510932027673833216564,999812545012223927210835572253728060613262038123256373,69453588567986350900782776674585967360220155097596178528155287761724884182977810068832236607014804022,194748527886597060954438363504550474099199276325432,38944762031595994302880543442180665,610769278558242982471015792687428743032560723571330900908740673294516308389582131181474257894558809200069335857601083,225985959668106341627312955155345447486,42837360299877385333459056964803135,618778016708024957089659297463383563821025063693919236672551721542,29856945013238510939116907483535943,1400961865891750084465633453931906459156453945992714827,29856964820279730287415812662139468,38944762046103104120243892710251085,40242766921589124632250649773775438,26612591361477507165199202326420047,1604408734238964923575778960157139717014373053010909781,591068576128544780360652832894323704997129730215400471535110377313630578403763328101995955453294653825896395535653462,76360477402573207208440233448078914108178658033218848225524997736511400845401161906401365081598448622348737288791,61846091115797093430004476394898834823089169921600185867659904880554744408,568963797815975158644947618602205246337863654176633625346236210817728090587969066089560492420432069237337,22717804271320576536504135349181018,1595389806252153703421801825166832420255186735115377243,26611551472500956390102677898500702,13384328711059723232345814386908147760061674243519762882388553042981451602178043659142148284062305,13384328711059723232345815932939780881890252247538752539835928284225122567332220924909388107455075,4912451969686253841373817510500,3763492480380742175149576854117,5278669425574825219746456312422,4753995645838190659735422769767,30830500683885788242436133569862248,25962742176372263093370275501611626,40242836246231177039593454716754539,25962742176372263093368073793346156,45191318283739038639238790670097005,265863855058951685193079063626908179054,312791155300716683787399709507897659287908326524950576705192798033682410674300136173993858766702507161309963282913903,14274121330313343125339654678985121838117853808,1851304241647729460772657519308004376844913,14809480685471954810676121655711814437036104307,2430960849251397399053063745382322409295657136524179589655576473022679040506567284,16988806834176258996387413516069266953453738124996614431674185756181447389432874587305896805767797,5120215518397971807012783364727,22124517204281469781004442167215627727972866680,265862475864986437616253342092771203707,13512464385564945404402269667214793899131141849077159149668451360478317912203733269645219641064101781130154814595313262653814742763251730922644544126,2177967337063046902815768285364113329625727,4991683760158784831758849022592,397747368002151592428149378,2896598495838376544081034305819939920321158,25962752094399687247799226938989193,568963797815975158644947848334614918870361907318214530903425765985481338974048437279965426495143096195722,575683852328296263029077746299291629197166655582262710543948612404857283786529918446388549444842480048779,30830530399283614961624373072927372,612010661857523686041023877452362029124258898442761168220427336320100423192183986536284025074916915938489588418452116,72151889094243864628509955381298313096602001412509208402088899750769967773431120204221960388655021973702914972309,46359112196560406289125876943911677248547217134478721908616427939661366156173782231070921963078547313385903938280886286523030,379798554111349141306003249475373661530193387031818006881086292072949244078904429879705626996694288280530163386754464713191561895,13070103765463135331502226938910752933639117512372444568251,44707944967666227599488896419266800030997976846481075585501334898510445343046236870884066928537081901095043652180858091182781,30506011840787271275027462660725448,30506011840787566422932644429535964,26936109630568790988305232090536669,70273907754914997984717938148335087367163116140345388357835457410296554067222420640821620631916354406,46359788023468533343406301461658043208641120002089739677484875818036842867575410705638945289590168397837719036584912337607532,18912295173486241976907161771439124674040306541,21905774932366479032794878293678958,10714344916158707364825774562375208000260053907595516565093656031398146625764056730862319334169461,1595471651815824086181754016966977393485680878293195638,1110982845708758872300775971889689737138785146049379564986641995379063905787222922253186583836657266563959,180784175838539060289296848475253906297,5890273409659585289945220297641953169029658500185046938554093369058173341839496968618972314024967667057793917,26043871814788640896704110308793217,522124835221998780885392369976079004515396108302839747309200445007247666165033913081506962599922570488768904334252944,1077404992901076997408862574974123074204260404263010956027857069204277632169200791998705743458329092529094,83125509362941165119931496927329696840853287574369617410736584550673805852905771389476993417279417484874008861672,324952640916732487316610207454384071232630132514822804930657538563721292985808552895642427184084640646009588450347249709812390894,4023486251075612830422116816109794850546604821209788068937489045299539906035094795448191682046740335466364190843935103682979690055868105432929874380851329268485544019598335]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 261046592651357487508839513286231307365516672023100630968521437127975009385018628899874199394030323974018876684795462184024257278153335751374615652204787475931502186552273635139018202857356379953886334556377431672471144328056918093582329194902398463837903759006547925801777277071869217259855964375373544754232613940956120401258810972510436852483458478355533681084706738003560058645305948067661928918287912445940102866438447526215877198706513588768701042316117791309679908534640897986871279350750563409575798329996953139899113879475338243843021834476387347296456479490600351060096862057770908681330594389794360155932975332545781854987931799659717257649991905443066650718865680552808463142523587857067150755336790094653301166606328273121943502791891673915141038291027522481227849322330863291099321178568570955432888367469610170412358353592352689162340592079511989435433355801953411787805489856237374159736249717284107822221379081258423009062448435807776927838680644498589605006761814507429693284164344205388395696745877380369946520291265865299511866267394747370581305642314357988566775790017845919442397498808009557621917135212679909730529496411410876216969154998866877046436582840666527644330274406250468589078970687814530634846097378015323900449610526341268864344805441059820106747293620920710583969534789228416223285913431743558534198282204157233714418349546298673674399292553967562737076031083048391862917088039652336351765985144201564777133443071456252289309073115828358728566233181233943169067216537741804646668583604390400586853663197862527650639939645492268436223249637216646654107145782658648091943009799220285717745093592922047742203351047947515955636538954382895918313396666609568398415364271597738109973222892156578819981469162544957727976280920051379228786528957851207661624610067834322080600242189072965273322827017898366709353435804395543813374066961174037154436664702453895253949601858292449451374787293857665974380286865095866112749613714483329885142279980211727372783666342332687844068225496829100189925239088214555734806360520972255478575111665035788551991886727353360957339480397508488573740619210525812150755634375808765606954217406924658673625640557447465342237799184748887650334701906375759357139808519095313615682248397458738967334623205716202038930294473173110240523365045306370966260492233793340962122136963226564342192025382072299083651697016514532862673976839240750560062946332998446952414300105009727669131492693245519197539591788712865777162132784903730132751934659451833502528794648553198827356258936375133608971154175078534635354227800717331383349208848956101489250945818741972685268602870659150873547928764859461140672599071463831889092145438798346997668366730845278169559251009044092820568881193117174066744692370471736146110177449647248846083874531319766371799616460955274881740572841888820483297255076581774511111819155259087345909129300065221188459471923370502351355411027762314651515806589188779392858198431108128063288114202531070044902504492216218666303920850124656212189605223789893270519767348160537570319899753954379532490261244451083549656225752003036395972017574996040516372448717063954435200011425356027976210032727782331956756541671463506401088464915523494233929330125089931529992)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [10714344916158707364825774562375208000260053907595516208281732854908176361192564368488535238483317,5578376004366914732906878896383043887675235308284169395131496525616570865677248645353530109840061939231092121085522582902,43893620448823244052956347889720695,610769278558242982470815523531455715851806759399040930843783417556241369452809147785334838272324883728211039309897093,84327963165321367799433839160683765434024325540560324867847736129881401156467890478486006953863940607167537716620,10073764948944221665089687384939092471425372318610716505056173090827573071561273240181850859159402165032820121,46360826975567920184974619254353793455688318074892140399922419243964847653660855159725744385048852599301883444914090921794970,1113240908775921864777781481017262825513491633312415937680305916193446641039999671831547481941461595954621,186104251956814728986173456724032462270,37159860451947081091712515110772159,10714344916158707364825775446041384847376660500716249991302195796752225658635435932492756724850123,30734425777670140771495371681430724389569929514201504262201673479766151790755732567749996013990024476925708200117481543376868574337035570697436978903325787318294413509300166143]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12307632572908985667466371997953614001372112155971560506556744144238002750584766393444570722591464543407052094031609128886681527649344918406913882052762884539206927977436945905260027881689207021224051840544883414938723746568871153405260479440262667601023244489649494067557206768929916507584819963774146816557551892224576261316518364436185932549687356991505497752339627745219498967796763685914921240718827857337340388737721476192948838643417117321701932472635775271006999790161373806517797725283720617443376864875942202811729482967315934332856104722924332417421841589448049319286596175341709432445172241256163985733320478375953610535157755556418748453637456250827280785987181864083559089989411214543595141448106246396120377865561200543685682148200485807990249390524528384676867334746706724949388772494951718871566239405084750964550332511579879515297555482549080391480734526667197550631417102947660780977103643987481539740132991019973846099582698025576086875233397401778745320658140342191579056690940914393037122409881365292189075782194428907124504699771878190193109665639217429108220825100771753252446658364505135630075146200879549334257144808641696244011213024747894519931925016247452963288357635128893094716962450072698083319271570594331378665535340840882227025032133170994920494505995050380547663133171229050803260865092651599551824527447610208652919623697462215055696998592535376188251801812699367786159216105048956589009405611317604542508472065266759530959971354010859463043289810979952480391514439363910229034281384757430908880494530140835868809977106802301132295791592514870085815008852789910106257345374253231474476820871788104302030748925087084628448135392160004791869737386158915643708732279719461134349093749338031546477791776353110448763002238978964477118114093299919917219919912637374271502391241170786333707935879051798890325816066561168109429649106034941135877140448959027989286372982506405015818944489270449529507975098617009433424299234626856131309555640960385849714832105971859379070416348815004908912898569020992858112442748450735086814614795635827923406848147946808655414141845782814457237605625431014558291342033555259758463371326282581927785446739228673254818192762159122722126776852231201262159390610113146839446291711137770756619911589293890646856627050436002863050706170736939553302352225370032778709480703600696342521417554610193119153470700968824894281528077698875212637207299117345371532152259325786753103137452154645883047448389453489706326879312832618576830438631755893089318591607207848129873763297263775457708510514620551136197581145116782160063956789225177750157148273263564540251998258589650217571129047249416509644847326708975921641896597694102950906260095703131590124884356901074846183034320962540550825274796622765462237300360067061788850263707044)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1307903432148279707620333808883692382844244861767030710905894194798502356622547894896607469199,281815159004974888111431009471082798737,186104252313359596696378314380592455320,27098388730156734698179630943641244,40242836255903469112285819234066077,329669314608361219262993334145736154783,12947516120027830731247183877404795400671365172332289400486,568963797081648111225378722830232650675959440781489080439598518254461648353533255688294374467563899953064,367550364733101961323340660517142536113,523346077309938968821515342984769066991263527254618044583197812877814645561949442177790693279205628919612907217592292,1340496007769631485000628939898242433421068356065685690916072441988172457418761282195541827559,8141520326752011293578315626977676570325626623421825032168,3288105365504759702577319157738,4660951425692861327158302497425265874337473225442132244653376728349728529005722521724548643768566638555799533,5376637732640971327893625589613166388993245017652191668420237579227951150520667650295954960542810859965251646197032132590,69453588510943372952316738626737384115717705173587478837045493289848761430820118501338213866713227261,8762793323500874074377705727565823]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5358362303561479492120030849344622352177942778998283581353706994375731204074482153118803743156126725454340555164206171086178344407224098357817928747095385069529558247675719413597833456925028218091778021045666661321069151666206617871991122817412948038137641028846689216816115045308585010215599765200548227103289215569843778235931743583705894896768894930069801821129405525047266278825068983097663033940921420490145517683528691118699969803571091983318731028947417145606319126311343785789769908331544767706131068462698506941107508291117181970166123716442253231503435456000549141988035298676286432215296099323564766193659335866210608155866319302101967534060156982862904092017823310106703108230778710435424256524421562039233259430791462043672349531926842741381627436758412508821418746524562048925821309087659596673918136967593275109353965575676138045762145114099409063509395198323529377690343362965887964565934293273732826966521173309594176282408183671458191657180952263764548655354366541463587321986391750084852407962045808579823510369081960913745320153492792532214939250426579682276708859762509314857134240440732310054911314017194623897279527394985612026799026416186075046727795438116711193312608420446968696045727895563750751496761065556499717071613729427690430400004897718562323730973167756363042802179006592219508670825792698959763165264428634360043500545795326118986098414044722146966874837218812120999586347254149409232322887596718373125857385929366889072953604210136351205726762789272563541924731035822873924980130733640217683943586317062532703789025669581958332354847536653711358565825112410190130406888221516147714907084181516709807409711930629741618037497332030508778557614159597991262971729604434597288126671393564270074464938794328339264775657200069873045935848042969390916650979434670851654249926761882088612718369057580594405239947582479782970441542727535279459720000981662951409513092919029420745451529192297554317703543625064283127307209821507542250745114380229543490988186815908550986112599723351029602612216839744729517658123817262578999124559428456581836336644140234880128975563195785928442750486649300475166942605039153244667860298658960258155821278534232133169459268799960598613296467761033886165547341923727168753459038171443641581088983221855734618523601333774731768260684165260327106238572038060386866176147130955634752160527565100806332942771566074108767523611773438937695781572497722915575422608798859193374227280967138272787544023731784558372519707953363784139488453517016819741244202157200667407220876793018425615613454031184860615255230313765501892517877310076698113018272472368948342769428881947683917178663763309151912281254134120237428089929942006147276335779703598137643692567545158680002175392241350565759511637718379939106001874432523393284169780540976140970072542351588353122873301574793112604363194309400263239273005207064)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [568963797081648111225378722830232650675959440781611745937766861199207144182550454376599106592314541318181,1069676919372557115727129190439,72302195819534827568726033100588426654071419797110910186902208491929538930526804840947742064181546272059081990188,10544766659305177203909880124859981902607642170569716670513,8478221253777267206093351883146653334438196432322690287725274625371910439934471894149284323500136,69453588510943373377342278567103560444580346287752926891054904095416386514251685367093667757597761644,72151889094237849622254986502089550953475315427972271776315638583930854617957778067725600065901051141611562573933,4287430837427688344077896051366164545103284783141967517806875899124193419152477910685956709393818772545827160529274249327,265862475864986437616181156932298907823,8018640125298304833848559504990081350186771125060174707242511332730657284020575872399278639148500798452900155,2562385144975188253885523998611204151897006310290444445645184604828957176694242153667832560377332938050004349591834698044,7405826668992391340346961985551715038307922560545332502846,38944762041267400769707977877266751,40242836246231177039593453910532416,9780047062378746573619765676290928948207229073254332200697518409664055486353154486879544826507220916461740354,30506001942105612253898731960377668,69453588510943372952316738626737384115717705173536590080159985491327439671947429028633873316455752005,4660951425692861327158302497425265874337473225442131705149095463926792745657765900396538580539033600254910790,4660951425692861327158302497425265874337459738881958546961191061629774587494905284808493072242003327628452167,568963797081648111225378722830232650675961087090103967913707942373877396813142569822369613354913193107784,70273907754918976570609216441472330425148290707066192007041836192036077779037565916797720898920620361,568963797682410783748648034897755799440237546912810945710348102736017633604700993026678031269399070089546,568963797682467820755985400508171315919513009501320386825370748951035445537282915703071404697172205216075,4660951425692861327158302497425265874337459738882963422722187953954777843353302381211290269762160848552436044,4660951425692861327158302497425265874337459738882963422722186126943904928468145954016999599441909886014824781,69453588510943375320285367364772293281338045950420726879632566574915899822026437223191066315614953806,69453588510943375320011163554060206967001654808501972989724583802354382266653223681777346266943037775,625545331550389954319671926292982033500804587875963158692368696955300187585050501243040858541821702539126913762435408,69453588510943373377379332940285198793648665749604027401942230594181146695061218352238575020903866705,69453588510943373377342271328331136047539747984983066347317744750214861014840813942873061061734539602,4660951425692861327158302497425265874337473225442131705149095463926803637352612428821124760326472310303334739,8478221253777267480297162816129302209472246426264629780330696462321417436537553367527885686022484,69453588576129521452058211028104976371639705721389986884261479243629483410644167219926695541383209301,8478221261734560724123675465811769688841814581139749959171374811694895896255426260284886801817942,4660951425692861327158302497425265874337459738882963422722186126943904928468389541008696252743342241423139159,4660951425692861327158302497425265874337459738881958816701362726494572323031232937909710926400251918242914648,4660951425692861327158302497425265874337459738882963422698239787813225120408022942990703620169451668078960985,4660951425692861327158302497425265874337459738882963422722185030639254633819872115289927201163494466863079770,620619780107341599813061336035800611816527506617040209426121128697273935464389502853989259336333439076191608330363227,5084119701715686570271008768656189315191435439159804723883110130044214375437391388047729817966132330982294310062752112988,568963797081648111225378722830232650675961087090103967913707942373876067585146784905758803740714080510301,568963797081648111225378722830232650675959440781489080439598518227237065076734862822808368466643017376094,568963797081648111225378722830232650675959441183812177555131601525692478703264434916933907493894374924639,4660951425692861327158302497425265874337473225442132244653376728349728529006290449006537771518073192291869024,312791155337428336575126028770572517724753675943284311781998215760377810595007122211893963032197096961969377947787617,9321347339181199526631240429350830891333549643587623284076959622705164553424954877455755617699964910659805538,4660951425692861327158302497425265874337459738882963422722187953820951588772101076859140776558041681948156259,536890516939989891651416689359617874996448823591582049890671670960797305006406406129127307963562538827188444715917668,78915691732626489318413706354619149385697271103058432628031935565407426121239848139250305539597246841562622697829,82372746414473946398241372260436927786784578111499936596772606798796108864263329816136726745524960910738710438246,9853439018090428861991311944940595730312719152907717196657121252524393458921463283994623701124984522227687783,9706655106667064285248219407641262166101738993600947204737915566803630394851800256278142513725936478288191848,9633263150955381996876673138991595383996248913947562208778312723943248862816968742419901920026412456318443881,9486479239532017420133580601692261819785268754640792216859107038222485798747305714703420732627364412378947946,9559871195243699708505126870341928601890758834294177212818709881082867330782137228561661326326888434348695915,568963797081648111225378722830232650675961087090103967913707942373875402971178609055312796464783636406636,568963797081648111225378722830232650675959440781611745937401708808218098605927732957863267284254000783725,689573290951016261588486247115889700822033236994629107582979610032058820523561798252142837968721472972072361832587630,38182514079275919992080814058907778042572470180925945550962472106478421771011095711259759977081236781328953876847,38182514079275919992080814058907778042572470180925945550962472106478421771011095711259759977081236781328953876848,4660951425692861327158302497425265874337473225442131705149095463926787301140463102566632165856005675863351665,625545331550389955686703629282364486189153412931649926462671586371901423361221352465900306133373384032408945798783346,8478221253777267243154964058105733981998869128471794496833767867089542283728421319321796183433587,69453588510943372952316738626737384115717705173587473720808464500761922973233237169382585854270218612,625545331550389954319671926292981972792401705821929692459184108720334355009836780863680819422683898198368001099669877,568963797081648111225378722830232650675959440781489080439598518265348690253009609145313006194790062203254,568963797081648111225378722830232650675961087090103967913707942373873409048025576660144220237943346930039,568963797081648111225378722830232650675961087090103967913707942373876067585166597992934965326114583585144,69453588510943372952316738626737384115717705173587473720808464500761760733769494394274972537930752377,4660951425692861327158302497425265874337459738882963422722185761568495594413188407310875547467347911751344506,8478221261734560724123675465811769688841814581139749959171374811694895896255426260284886801817979,1193853401169280587600069052281607537622952767731241723717958790242188955918778292252976453543147839005052,2562385144524212933223432427688530065201182111515483255390364422956189043862081523015640092508568462511706108105790169469,568963797081648111225378722830232650675959440781832425291632107416375128539736264526588836595305440977278,568963797081648111225378722830232650675961087090103967913707942373872744271798123979746943763296060285311,568963797081648111225378722830232650675959440782028584720862941190244332345223515164469866341613994877312,5084119701715686570274836457424559090496409414142233450050539376618980838322246385813940193577723299143335841998802362753,568963797081648111225378722830232650675959440782028584720862941190246326187187475931526683231743551578498,4660951425692861327158302497425265874337473225442534028204298783627057488325789743793912991934715848854446467,568963797081648111225378722830232650675961087090103967913707942373872744271788220459432660721096867291524,69453588510943372952316738626737384115717705173563528477982434987350073880168221912342574512314884485,568963797081648111225378722830232650675959440782028584720862941190242337773033375452447836548461664248198,8478221253777267206093351883146653334438196438309731120510670818674480114503249432259689332187527,8478221253777267206093351883146653334438196432322689663184627014253065384194410212508310322651528,568963797081648111225378722830232650675959440781832425291632107416372470002595243193798091507134204322185,4660951425692861327158302497425265874337459738884771228021976394699239341173755923217764679531500108802793866,100622011561272325788341195799293729459580232017520091842245357860066254640998908031757805992865276299,69453588510943372952316738626737384115717705173521619187870377444902452748665071164250247430695657868,1184894422200569370757839283159333760510466185742303125578358833838333788434057648471452943570061410541965,568963797081648111225378722830232650675959440781489080439598518254460983658405724815751240868244754637198,8478221257755974832845382328568711703667247860336100752792593072171184081110150284184619797553551,69453588510943372952316738626737384115717705173587473720808464500761273936125920315929019542229066128,69453588510943372952316738626737384115717705173521616264599428493206140881709785839766709006887920017,69453588510943372952316738626737384115717705173563528477982434987350073800934013588388543055486099858,568963797081648111225378722830232650675961087090103967913707942373875402971168705534998513422584443412883,74556796699002082770026141793591496762018745817802579775600581771704971471434973852072807266881623010423760593300,568963797081648111225378722830232650675959440781611745937766816597716747121304171305162561295591529357717,69453588510943372952316738626737384115717906138928707020716301559310637649253146091604623222821200278,568963797081648111225378722830232650675959441183812201500374427555205889416512851566754554637592679260567,78915691732626489318413706354619149385697271103058432628203602004382584956578571336609976794691163921395818275224,5648984399470780252180428871556243907033316012567153685374791926191991956871091766420399743454113416092386370902634373529,655096535529137492824131122478946487287493237841669008068192844478995719616594346410087573634894389794836889420800410,568963797081648111225378722830232650675959440782028584720862941190241673645843030088904013640126418755995,9761699073450826001526879109128512252680856553341388274771808889503142777019717167990063251124601154516918684,2562385144524212933223432427688530065201182111515483201470471088654897478252661200770664457356392368611959267795685974429,76360514105272210953628029806998247070545807910236461051637775237864183300448754672285252357087687053956922581406,2562385144524212933223432427688530065201182111515483255390364422956189040208104389566631810366278698570488260848039076255,9835091029162508289898425377778179034786346632994371021295858576792811126923941305438389132183262296327430560,2562385144524212933223432427688530065201182111515814674050945609697453925565422764577914500974587836110002511007356920225,72151889094243864628509955381237604693719947379042975217500664784937392559710740844182841250850681214790252208546,76360477402574574240143222830531646922070606546572193956419305994284166952030168127025864691550463318084376699299,312791155337428336575126028770572517724753675722145345953484571496271231504962045820492124789344728101964640482861476,568963797081648111225378722830232650675959440781489110375537180216779784396720934110564358836877520904613,568963797081648111225378722830232650675961087090103967913707942373872744271768407372994404942835196469670,76360514105272211220626409297536966182860672982478748157079100818043218934227758693246907339462276917946090627495,69453588510943372952316738626737384115717705173587477375543812400143772219299610731013840519917838760,5376637732640971327893625589613166388993245017652191439252461176121101997301066841221861143331279884969209372511924494761,104211139471800262769056100367808235362232572687206336589078362990239567902755442481332763535481571610990062059466825094454136545921271439786,4660951425692861327158302497425265874337459738882963422719192971679876000151112233784774990238834205776781739,45397291991281622432986998238623397140967532496670733970068843645534178982501348562736330606678465189324169257388,3349168101799297005546595302220176597039061953751121469426408531280461883008261435473735522057235893157952616300130967981,620619780107341603640916986545872615034225939996853288923955000817982492728061308698544092060881551786769837147136430,568963797081648111225378722830232650675959440781832425291632107416375128539815492689103100932898984927663,568963797081648111225378722830232650675959440781611745936670734971208966993897690752061894327573397217712,69453588510943372952316738626737384115717705173563528477982434987350479548167335574317137855726592433,418684498350770617551758535653698683491696148303836747449625887726162987727158670761210067001154354905443336737366450,568963797081648124653652614915611926836550015726446090135395866733610432444504682806309096540891338875315,591068576128544780360652820672604866869884074823258043766206854305304804970248772726445899234942555286935730863055284,84326733843337401075617744198728929965714624798777225385428949957919853267901966773306819976245655807878792061365,4660951425692861327158302497425265874337459738882963422722186126943904927138917958232083726538102825466044854,568963797081648111225378722830232650675961087090153079614782566360724791055315024044188067387270743826871,656327848222774820299514842482075975218901979693871053273954782620599505678792437114031299333779861831921606271803832,91052789640346648619211498555654135986160115757362282316645626226737131553061129896938000550545433017,656327848222774820299514842482075975218901979693871053273954782620600236608044286743089061385559036123212867742835131,2562385144524213009386238497127340519667442106167070327496755443579921398791487286718156968755560602261243135416063861180,591068576128544786375659087868176146316056902880670719065454465651571300414875760257790459207805850391201863306420669,40891873363220322493805533695615422,60277694498437001175914853859623940089602222390664786135238690503391755639040679749275647036576750379383386120664,493794873331195911445843758047958343460141302232480605946568765212260823428757046679494615326582472862649414850814451,656349943366491277728344799290984336571445828816990647288749725164575616012171536386022439329377972951413396378591742,656327848222774820299514842482075975218901979693871025299372628603434497092250184690683168383215812883677576167531007]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1729747006310461871937513902605551717656576375753075768449426451376655295155540368533073517617335532140445469300275029603579128478787963698071243681346586610930594778813727237730809710132675106610694261293734281770968615033225703618459524302469011655339721064580015404346184167067398441758975897527316076715644527392613450386745917072060785757626106990377754093123723485621211955161401241862017808436734366288318893123470352172307071842788652372483537145482121303477485297882545212704285523423667071344616069049075746973340052402854666130700766050693070146623499538954104811275033601994329574610609314769072879704357597614240819921284969274519729064188350145589874598653736289364743148697015945360201128819571366757292529409925886375030844802174676050860027204521351536374186524771142460709843827917631940407768833404446914943208542500975937285927043946183892942804062721323078261462699598745800063365882725072955855028021711999878088602671814685780195937222550771044381470768736815151532383912867768088048703836532655264924204495884466365807345473586880335044951479916120442510258575314037475760437125560238307529287105173775889457278024315899445327428153628340818051555756185167562127316005632031440347329693759085506971320374224517791496571765469173330605399410763462452797501936296109227254225919771733206581687151290245997452436171578124283461502116565824679813589940917327948005603425918007405931390517561946602196736553131817223618787608922734903138527784693938333578298124599982723480317933880701970555047706479359728264935025831376760360556347201774288742273538059305200020186893289104215062480869859399817610595168735055809190072515666783869950611444418123066717581569003124202417521349544090371753264865626793527192906451730034394329783123304663292407224881910300769767673610786560264332422861153265570672356021348379153635578203697923305628349285268634215468564505760055026199393541367700325214950280612406579518103612049694498926789122897943842933371206545828842831310803828688494698864363316559061449838526303186649455287184355853153137226032116516794125023301093583325518355236052201741749884382993668046369803767223644906623333975664615191023908215427320517560286727094617172764613237860108128574646977794543475083664122754019639578271092247355309390370243911830270625505387079307703928278209231424677781644183620435958008092217719178264485839455856483485636711320067293100146735099405317076357133434151027936551413925616274988353132911104554118502265423673410407892807841213408633001494858219778100124017516224015420186413841908269662610060022235988750351124617578204703084815299344827733906432916673963011004930654816505736363060765479538984044885057498231460486405529732964712959208013154440099564579504218103116209872005908769774076460942114370928583745922518921945179725564395875063199348884480128310762017606601664982939160909556696171625454431043650547762871262385057923478123061732826439059262090368660738692421634498286741925900995036130898595945545162297123258176064700048499745812900986021911403594538077613351806335436883892172102034216661717659989575572300115101287197215657434337146875985286229241462309396203261191881083178387266395059073606935633514862651150797602006369193719229389642162776758711555711832093690859391694749145117499662490854066790815012408928390367393843870911934470216152417396921733130264955243298073406331810179576122658)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [74556796699004270321124101731833141197259111138628433099701915154332743522020058789832219536344820736605343032025,74556833401701907201482895889620885997912276123374534576261566863563247458329054307379431336765108856725405016851,4660951425692861327158302497425265874337459738884771228033949016112243206849366898726527548711696403064267548,898207642114713798592381769697764157983651174090178196475825231766480890744074221679733406116148741776220,568963797081648111225378722830232650675959441183812177555131601525692478216476700908979534276961151067019,898207642114713798592381480672566354737283664841049350671516694366794580954297894707297105110434844877773,898207642114713798592381665948052201348340074570575628691459795236574630330128842325738135025984584393700,60277694498437000708659520222573884031040125193239562491503119522835876443088846626976901913311778920052402791423]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3912050663063018646474351956934544848896733486054462394915456033565741968750378066991877815573451562754024482943646983805102018100334741873636451605164973657322659137520152003947832865577511397504995082904385602891976029394677954627323100241484038151783346292106639171962742255505925043218078670303687514851212754014033744179941343523723072029578164000728132065160806074388772421742286804553180699656572179830742790590670959365493782047119809187292633777900965243078431067250201343467086429800745279243701404593168587713194934073586019453013686714298261307356753620581644834201265545263797949406403038301247046797716279304860827814371331635376880778953950714357085569887220249040256621372224048231409725830061298792114318788433712210328290510616538230674127180352231451746355705059557563609004571767024298625383391698824371387082080448549325863990301777429882713912726612404043162861109307208811684020785016958583950795675149435176019068241860224070915732339067982815036199121918343979996561045306612819759213712675081877049001166879335843778523552386973879436773455697734814463293628734887403940087238785364960346418628358161158986321399433371864696292962546699690550960095627746370709225192610077875321614680634041470957425468748787613843225927348150542501525086995349756942714322997590395366855881638835781087385367934787959020083362830353971716296407255621827624935332765451362568500739293084939863964261594418510342977597863628079442675736353619717768483255517685376101539630600908265303108105455120447134100337348839331539529375952839567297220937771943575573966661449232755317704730167054741296300309431650604128317017327280496791163461447756550244424396895833075534388538347266908401260622910012475558668664818465709231719695305464162163428469937013453804291634181484699408947442289196951068731198180682077625979566044773615490548316342047541959676359628318640841738822378661007594672823325534443149708212648920938662087042970230073316995937486650143317475013830798512925577407591323265611691520936157825343394365236578785274277162152350375128514705734620136918270298556820706176122110480505683141118103697707484027551079716338866601387318755317234146208614026050613038283434699882649004704183552067904093637106722487840539774911026641667163683975493072866347844275119320668153040287396955903020294578581834574297876545030568274821388784438518363346707732380980369992948054206940132485283742369017409903901820679324521719504507607653823356881604651350166440801023068329221985336559803509853565070587804013791220661819857159321406574255113673504615404090340719876405736045707213365540898384652271735612354042218946421614876986896046937785381407443184465591983178898200756727921668706460162919022101258920537988478455337710181011625938157734137367322117130307374780798616144480351108185495967634610979116)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6866406189497667710775378266882594313462331266402749654033,379117914359483483997692087672024494477820881279619949160860112520020967826924839445332742542328665033209348869440506297084650514,1633829188361797481423285119029192888612479804753580511007676666695203364584681767885951050807,4660951425692861327158302497425265874337459738882963422722186127033129689327593380322177937863089555356361785,330047522103732358644606011,30506001937267399713825440041575536,9112354639218024803029508282748043914308025515828026006280804037922745745325493802314386177631447,568963797081648111225378722830232650675959440781611745936670690369718569932651407680625349030850385257690,74648409204481021833462942602570330097869455002131813230686998623116460065621172487268646985962464603,74648409204474059186417731852271975746011345025666190969019806159419407039950814228754631120941852001,74648409204474059186417731852271975746011345025666190968796678925381839411442716505648806104624375242,184820509246382610422468372382930439287434681812936910765634117189114821111530650605397140636759187690596047610326867976845895167]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1721328079851380309867975081826500391376307904565673819016931276401774670744816003454034823656217775645183021762395266114474259952894036695516734278459031747455036671491476878695019390428765862116029683853968288124573842717357295779924659923473560089171355434914056271081882817188691522185199920235041581661340512399287126014420236503040680178919486842578436103255730993377137703637827011733818806542367522097970971202484091694482501314929366957891458167346207856832080949225025792360984475875506836189041436522724981135174080087228286678445744361314155854810836144630354148804574965826349243794737547368404108351991591132468019632410661682690094319183152285405099975881914296797240847852946522085995068302534315613702982829052535342663271694422549866691279624308217021953401600750597186771260175426147558749107150318053054131880547365042419616513293956320089884697389333745227461029453168247486178773653368519361842030355728002899859214485979635591231469274783220269671638939260596847226205318027020536940703199416993248874507741219550417036823393167638640548761910681441432004312115372814393761809609604008306959546902593697800934558875633113676199985473442249839198973602011351342626046014074082550515276995365165460098777180427087088455350998201928585798937270992533508514083742138201139510795469371475069684266177940082170308227390192567015380919131898144343386575248400288006905696085667736418745986668366292299493667170315023960400469512099857209420378913637177456951224910751556896713629364358222010331549968191450684262330854675770481076772951227427729027731091439395104767573667400447821661748295439877661344586249170538452225688896587731041486833345470371295123627663840523375251111180663527827635933701939536223571571285595221405774074553275442304358851710556439810606365000177119409397966522039258669674187598116585594709571616902602723551556342404681143373587757926738385356735089762499853420874246685142900746306477627894565708512944090821883492055414629586553566217176864825571228373192321552597487336709329396818804863883898748908868436478097949216446584872310744032145632536761611006553538494500531525351550569896862710550225621157434141421781343519625304403589665515484613023555821100027595811819933274062738560641455786570959352516677386085039879798371005298716044451950261434998085467583518310232612748572272562111168879595291760439776932255683322819347024822190372189174722133726348226857021315001140435784366623866103070641290485338226439399555361786405811015253285213613029363453046947920412858475072487154141198695902118334757152824084409896547875099760852437187238759609228645696895875078398747879588576132881244467619430824986399244810617420369826927707166342605121598626897657090938892076233261032058891537959114891996483913221991587419041215169415678644690056179528573084971579027118021715628080413319794484)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [45397291991281622432986998238623397140967532496670733769103502412234271145442799848060310697756243151955618276919,8478221253777267206093351883146653334438196432314650422924734923487048027741848557064404926047801,17082262887934225763726223840043635087123894886411945401070420839884724435939424660604915646784618169147000489374503977435441548469839446,844781105824607128280254166941897606880772910341144090357708372544241396007110041364405374007409620421802485954700501474967546209855398584687452785509246558,591068576128544780360652804374825086299490538902682738141599539738042991902992521864348540942481116441362878903199361,20991059123643656849678516182248378864633091635909369124602750041557723930885111882514760023300021280634338428452144794412674,2373976629551431589141508342992676754957955,1329276535265228514867773645403570458465196986893427343419266615570170163534564633291282067031791256572099375095531787906484153351791800853046916,8478221253777267383958144570682227617061186899035924000450632090023571117062493446970821436352149,568963797081648115701834359539452368039669549284636360444125708697419501795260042861107802760988365792918,38182514079275920859862224494414472013264935851221028114222059198239854915269737011223330698129658878418491647639,4660951425692861433088650268756776915314343369298556498367130130990579605721399423865312712588045258451953304,38182514079275920859862224494414472013264935851224319926805723739819302624615897882814597430962422929541606516377,4660951425692861433088650450978324579721890839298507773587486007997009053495869724309857950199127632234260124,38182514079275920859862223997091302304245154253992694432030212351373431506909495976566083086829307460649912215197,4660951425692861433088650268823477682174901519921610278206906888839144737560018929978492289718034598342010526,4660951425692861429014578437600954048590830021598259906502722992421465028905490029878052266501573319801808543,4660951425692861433088650450978324579721890839298507773587486007997009053495869724309857950199127630623647392,38182514079275920859964079277292127921080564581942044683435670380664540859955849209502430226393383890477100672673,35534320707622039817369240467926516955036440880519243571862084781507866989475453306568111241259552554459706270713900907472546,38182514110632894630506090394569153615296664446299051067030759705087975081505035511538765835755252034074388309667,38182514079275920859862223001655516490255100800405706506817830931716467089987294950322862058509595595841996957348,38182514079275920859964079277170681477065071626088900367828666474249783900875325082281640403933953383692710815398,568963797415404255117371935790765416694430243853028380572897296039689095867825972546993414166222597105319,610769278558225062052054153572604218230637085938275273951054571862212723089011958728941897210702055245844870043117224,4660951425692861327159298236775328166260774021546631283277130244135415539411178119195173570162624190157530793,2562385145275783352007509772943711752181902976595049412021287764922789212340319988691351001679396274396016849333434558122,4660951425692861433088650450978329103181754864650200865892457004022202357214809934236746070415161363575973547,38182514110632894630506090394447640465990851068260059379089338406812498065739973494358822603132636130571475592876,38182514079275920859862224494414472013264935851221027913354803665866070472524475468578005382854284655569387234989,291097155236826205443333400586606692906148092419332816976323873700075714004170341279775612893486711047967023061019002024591730350,38182514079275920826487427058271765125148535070354186595868704107645365852117829132097135717793354536906540557999,4660951425692861433088650450978329103181754864650200816840625612328551250557130967705952670369005644026062512,4287251065323056766639643954760698087669848396882782029338135659883979064455549032648328321575851208866143245175118472881,171958756209758960290782097857234835110072524861235635660585681114012724610493835123565804492457451453858900342315615774086112946,358910707784147710747679135573364582067,14083908969358005933580775641719724732654358396894964472354416137684594175797644697660121490341359839449816436053696101015518603710146228,568963797081648111225378722830232650675959440781611745937766727372955887673877866126824140115922724693687,408833996801671997747387121853048901005744867511741831122892493278976132036354532134663675315538578325290956401780410,568904646974549207287682675247597654512435186792028292903504665892002568009145379489036470312703763762632834452400026,135891429498398393068847801450558694707479330301518193896560506192320659436735424666435170655434549198,38182514079275920859862224494414472013264935851221028114222059198239854915269737011253047305620103506018456152028,74707103424299607929728911839596258178921426786700607755132046171027283272400513475715479542607920771370804422638,5013508843535256683809499101535900531643549718906062292374836567973387122735543931623135120646591774930087876610618402815]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1835212697916725791846078867609627271127294617742979308674023705072744027052687743042739827644525821924817324101607187656716203328720902076387843192090058098047847291124946102638794970606733489385034486023613121355697907718328405647063782904610718182433725838056354372449298069745926178987935544970906721747467825398978470448354871902362803125246297490870813399349209123394694758155671362606132706394562285890383451996152125574738009453412539906853645349305191115150419153124331306676854962082050303753971384138119225775433367352953842515643826163053902354979757233079002387700298645013819519614105999754674139146731221941054142984267415287739704166962290867643108660966455120410405866049357644114761391779649337772359525400740607227199759239276568158786656112785175521256260054623470567534395543527141533142699549392916956881203316436646442409824603991785147684337773378199519710865493670453859114624985405508113922097596767430338760409429769204847053648792205078877018545907970146652207869556319630661319685150908199614844359020518193492418990156241716811883928648832016519793782802382027822568271932286762989610177940571613287527775954937846206649178139210270173713406665890108671224751109910190280389996505700771146863014103201319041094396336394503346738523673120450865418895989567770515735106722040499921745759217246897294851411726875676114790348761193017498395973843168857203695067261835842142604799638581205431246732915642928441707577922886437377726407179420021551725471274112499882087229447970976976607688342595423802017350585827551349907169970212028672038234688858729237172921969161245031767084658345728757866004010612777296683773527957483413493617435247389844826683096665596096764075757315324980037519760767045234533647357004987510567494663096202076538912282079037088011287796876685384968043112483730215735510135760457820267190986579910777510612223560484084640328007875358273991518890865218634468351723558579382538919926043711608570418620609403472956263686229024938679381534406391351966629652606431132912790824824095535786765853724942572550766793806039760325131065621472029120093818284735898848993576283348977832535595528506759921313812490447243138300501701083164704955876291479918674429597025529138020502669622653730011975757866165331081745731092101872678861617663846659499019114380194327487436836188403882822495558276214685673123955246549131415306021683992553990433704029744764677873240615265551731255492503340490318282487336347851095133029485746258880729075330965056068602609082031516910549886884082667351298551705198647587336941369406324879587987383720516635019267335366393090726080501024251490753475702108492119919150855283657930797920479807568950015496959508143914082051899452775245016062114034117438615598063027016308540401033678670831651495358461866614373187226255499345578441380463961075275274745059824835362353897847579307458633137600956687814529208358039671928605627171086549165449687776029848920121869973264752759052586712475017910005389776058689327752266319600018854493546492858454978085718097145784676)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [38182514079275920859862223997091198547295087600159355860761624995143637039384227046915785903376231694989170681869,69453588510943372952316738626737384115717705173563528477982434987349911541657184375025151477475813391,42918420602765917522133680520341529,100895417901880646188587837834476874157844515918731065295030403097361637290100013137906170699765098522,312791155392479034898135253736719256823365028111626519243796948831659811563451683201113903749819979840511124502063131,69453588510943372952316738626737384115717705173536590080249188472121562164513571901724466759795320862,138078680223180407736219446742791882568306109209676285433737082799138805255108995546950414464750561313,1355839157461756461320380854022915872794659,69453588600580915815080193201449908628327383098301956934973420091843306041374349269868190808968112166,15083312215264465408086095877565730967390615267840025651678051644538640178251646772944122532242767960498505296975762935890487176805328935,227318352076358471173772782361788590125,38182514079275919992080814058907778042572470180921004416706077170658839312502627878394842621858944917329764526127,116206172975358248396540484917805324764144264329624731806336603073975979863228180795349914118917302551,38483182627596004523163280927406213384112582442359833291560357119123671513879497625863881441144021099890350336280,38483182627596004589929172087745329347647158325665611898183285189918398064729636993903082922187144981757382732057,529502640778161448676728633366058500476759846790483248811638484962644745357455179461328335457601730975395946965346586,4697654129345215367372964784926101062810949778638578889552304342971116664988126610884993129652489649062521115,38182514128554680690687431490539922396919603285602315921516483173630151821438357247144013879186864958209603512604,573444107586085863258959533805239673379018686337819596997984178571022287625163248951722958748082182924575,38182514128554680690671135202729053824764879116477555542125528707620931375366704553130943842616767566602007849248,69453588567983864284600727741375190448979420993395676247401301023137681863093344271347173940137142561,38182514128554680490401979229701873070800706826507490584869790432681994602383308413711321608691295708305460144418,38483182627598191940749828904793679156933160184090989145361232330311599319094716347277870605881207563374186047779,38483182627598191940757977048699017101278123538903078008984839247792466631690021691331733404895378309811338848548,4697654129345215359223825140171400898609290828828600529322263244804165090923878067770332039011147679661140261,4660951431708335000429667352426600245444306082727123969670554014300228781928360520558531618723027559599155494,69453588510943372952331576297753687793821463663137301739357859204949664102922658174018803078401206567,8807608129509460633406830142030168893924670339003842730262402676629941872000180539683474506961189337189951785,24895634993255736904965875184717744933362808346653978417866891724688512773033060041244850781738251319623916345242041360106294200957511978,69453588510943372952316738626737384115717705222633322455460400576866757654193785418326318179772639532,4277164151737183440201851764704863481580842990865581878497784921086278073788384420090965152096635204165146572439160989998,4337685633254441700026439411432031402235403263063777911086625307031579260339152672688549741980359827059411148633976973621,38944762012251852897356971795589430,4660951425692861433088650268719720732108274646530107894770410073584026448657769395697609158041365961829886263,4660951425692861433088650390269925316502024231884239481957339399379057426506015728269908307765871670347278649,774433390571090737790565627514676408012276123254845644512494925526537891878802594119644204870293024440990542537846910266489719379410762932005182,162265202058750485481146297125319403517441543747645815288586534617279565083385974253173441970666206127560065743097409804841430103372943436099,1227449572301947650758430686492848520732877535663519246138973503254283039773035757730799155345062126266692,5366550819054694341215282155347529623859144604398952514094634978429309113275242452858719738070951491555566517422888429893,45367528243375334316066650551907581701398047395980532380371015734818691300133719313118442547515009113563227154591635503950150,620620080775840645785502517615563890253319923575898216156224496553260136527281983332167441148144737928510608051906887,4660951425692861429014578437600954048590830021599063375524852487559236009951660611179313367998464716219459912,171958756361071284025674667037339309559124639000152253831776359414677507651353121990389555792747916104436574880761570102272436554,350923655655844257118882007346565785931,72151925796941501508868753020834379988818093752660912383100311889487683041500042200432924897276489279517518571853,4660951425692861327159298236708631922860079886399832599513476338677927341572266835253345430497181039683807566,38182514079275919992080820524595592718791489869722550408465991790594163050418878231457275508145394574932750477647,37484121499568750956658011371153744,76360514105272211220626409297536966182860010414829456262955507081480440339784323386785578982352981315620605897042,3046560694210987405196292307699205866823082895547031081088158904791889493024341589522203150122580476110111314755528534357,2562385147680654191353596913943164822665700090574179961575998806692798476403657151901378181604157018794648398774176688475,529502640778161447309630107436074379659382435294780396630198478716846526297657756569624070624830968490080174677797324,4660951431708335037097310665856694923913926236751920384058098119310717439619757119934303071584739957653219822,8478221253777267206099686250770218380902660629050536789262281123113371680314428951618200264616434,1547507725215742118025555009304405632958984061685410292,31072192918286208363673242909967927402000221288847047654299298925566451486314997708827975693177787814051072527604789769513463,104211139471800262769056100367808235362232572687206334101915805313558288092557332808548719863090945975762456321386840267702988195712076982778,49906493750204101287522842023077258423552840258942864379680283833749024316791615175111431242784861209734592702973,20991059103942352348966358447624438294128083857534837613450511610334098393952257700581176207096811990528164952309527585335806,312791155557608694957298123123973636274658123099346084803469521783213075113176543634412573192694294021609828198230527]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 12927481353272478810631433176016681884634534544459770785673547390560600016125333065021025154919097466781170392575032912581380756470752630923764866483094758232725673529411391745961243477642748933608148780048081002532081175738891112858036261470456278151826338847114210791589781927627255401186445484672316267295122926689592054421140338438023521050933909381673323908751718550411234541380807029253871503175920540696229662695954343197528368531701812522277310100994589058820037246532972243486734645397987692931846685614123208000075874148590918710595126655861548102497194162352932460571993868566592666148221287735062288593388191699592596693252183183225671948410739719094313770260020933992301180108698329400727815656254231633909796107708193810319317796870695125441000504771473685660653192921446188120121687435107374783581362505626978091729885684326973547577813612563444751393582319511977559408401234941526091198794674103805147500876256702780825817359701253719634980682051803185020358094713791516477813382117521884894084655057608556033767706470232290985398054507232359679820819851614812012401986999451762973409796048740936837505245518755915577028938114385023528725653943412145936721170249892241508177385886197631909446736208021336916482064124689196550838568633664648632197818387658105049692680480242767653885266118976509973274651380925574697858492414675539500012478773277458103917803564739733614588322154256549810557629592915306403946774585873503612382364835442578464184048572325143881419729367057809230482250781197905432679351074976281318307100734807831649377897999365441542309748138458215603648797565581676525296559653230827771911462605205888255053500995429815537021804398944166388023195724623520563962860517371661151774885350376189615740218646307237618571955672720980012871479971537012066971726499551139140698350878625765460348417987347139862596842123875939054825986221305379568499684814249937699525771288681507659094824006612015947496362327928090621922422638458164492767220478908867156316231845140029942977843395796807363727165747083372320280647025485196189226938419081115898233933498436889442288763715332436301316922232446064284980683445738807138556610704937532963090394887563888337348298061936289359115908528707708170294711898412401954710751488693253945762120604564658404323478892403317800238261893545628711533697606206172783524544199463472020638747901507694010495040377344336112905860257581679599940841667237748692081820513401983427767902743848162012093257205477497641390066875024032658507535848010072467587941681830617268356533800693294831590177589802980305102664403147611648549888758911933673332026885542492218993476762197265747881959815193442025757681855497641619113245075743562312735298803662324030626366978306668940083015774551017025002557836157210893851324957736019417957736194891428828956915282583752636197918015887634957672221731201446378280997971255325091050730858316980073211866727086351675858531946423416451738223089962337864012410056984661392861065433870265849115633001764931751034216501189566829171792221573401419150291861442567905080)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [206045106594894862195253165970857372165,35534320707622490847637550749389254217425378881352737456289467573894332069616210561454363705705246128745858948755807879145994,2562385144975188253885523998611204151896984074589703624116317256618707642780955954726582732265449530153777242831117724172,210377886208024209373014541,3349168101799297005546595302220176597039061953751121469434636857339930613483340262150853727748375597109600595133067274789,2562385144223471073586378420280544010182765533957680169290573098209518604438046163299094565180828661843807778473775311399,568963797081648111225378722830232650675959440782028599694678234138296082943580916957505183840625791969836,568963797081648115701834359544880453600876242893634081907780677691671526331288131158353641300244794812973,171958756209758960290782097857234835110073519932704331591454348778220874080063053706105322702198876763245292412310548315241556527,591068576128544780360652820672605291836114942912680543905607514990621659099354094400567169167432471048754559799372401,51971345090992864447950396140546255193416781060222790751206444632172581193311122330912428403626608391842512783981389511055078932162787883269266962754332,230180682479102892052168338548208876071427074281126505919777652048641481617718467910230927293313074190278425213149735918296476576,8478221260739914251304102181501005192548172900938471211611795069353178465494658305838549259365362,4660951431708335037097310665671421248533241630789547098506570632496563518511765343997015461564800425191910387,4660951431434461404498152354851950699818492552919549770080740835346026920169228456034120234489388511508147189,19262634879966022952885659836400277428911240140659598248127981059808141763494769317501720237693706815293384104662379509756673860623772665,1355839157461726745918863849183249425509371,16855307644431202116237724659433669946291069092349323633552495655692558656571584552929461675338748,568963797548903444863946592726843857925731011960787907681301739747040694661180842934042241610273597271037,4660951431708335016726950902326560385848784746695765487991887062283160449280845747491848813957406703747181566,34401264526974030852446775298763775]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6286516132038875556956969435832210427720863150790317546313613652625414197583280141092059564897374722230500601939265019325730798583384451388576147599970448644096605650871034485716194683639946531732670911397885904992899406647330304565191745338479331532430509985057628896354153982691298671545600911846100641505705002512411843626177128657241170427179712674638815432457415882843208729543686157569288707067961529217030043042586230589155981571917431465414786307178489061030289973303286160993618323882192566620157552532101808073150447258979492787000092872760120532911243382649247765057133222856739792553287697079555831567642949766077060158528391333310678713963639827661556805748853899345550299894780703456145126388576288017598548834667734743499459491905200858469437311615894484510906921640501822005332076479418444060961656910103889513030276867170372759958798571614097356392584678580298918003313052826902066404751903591556829730893540449295129590526072232673268934316833993149914677450563527166523809573150718590230358819577179805582849911147888010981017480929890495453673675632284993014824465383312405619629920322629830023089999033365523533162266628460062542615139335161716805359830736862115005587752444563491944479280559658750133039857830684217780131683682624710526263992865641079577002253740285303494524583321469662132992774251485160995560468100833842068025107101380401711396803443640820138809162666278826497108309017211061638006617395661075008630893738598783617929929889302888620013525732657541782635229232085323424581612449036157800608316054931028847200339455604032412179529601282529825256155426955044609367786858782045011409687809445801283008256546081138547959606515950451845615950089283119865514567505165100215334953688614973921538106101292305767504051176751524514927666463475484388435741498539499042582710166178369830233786308423699537059185506225235981601692889791806848437282792934099166189822072846690256119808702630340773215082036164307246973210173589759494090284493506840154862769580433033116918686738370890608450639002942051714738677103647005892903583492972529296682874553404361823443086616728289212714078169370602072214250998252534507027418952311684907999838178872741515403369252175466659394079621831917857424397351031049589629036352400255611723836645017976068078541679585137685966680026782885016778524756673034728869013790571753607415774874939823973063716889080541473299154274779255748466475048217207616145943736684886405253606478432589704544979140953167057774348940892869442778433865036488722679518321678806130450633305834298912833473947662567649782094460539938003518576001272976680111718236018713959865307457199572329197862487693626804525804522402947182170588699819555615260534347633358673728139785050058870374607194082176507207612103858516008600615941142730881985944400487989275061540762094601799966704598548166343462261417501842830534210360185442987657706898969)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [536890516939992131396158883461110950332902148702877516250391911239796107315526027588838727751998876338441046919851008,536890516940003334767844462983588146936499510358512026537005818389750970626760433555346354953253485799550468961184769,72151889094243864628509959857511175485271608710168719896524311253359591001644113221960973372959823229109271636994,75759250501384473100697874334213180612536899483703989026741558690177847847535267607403464209679634660740076514308,529502640778130090335258717215824145780688874885715077036941565799753327678119222740301472265770031073045073400802310,408833996801671997747387121853048901005744867401259944999345319496509362433706173692749788263191033772785592285899784,20991059107636591832370861554838236707772646476160196727472454684439558170294346160406761518749200927373576864845345713138699,3792992299595484419393706409908194262939480136893644435933830038324518453251689156944963307196869946984403458604845345804,63885019202873956660026960883060237078981876506362696075722257675007856903131470666460348983229173133035891174413,5229161496000262736144474483726,4660951425692861327158302497425265874337459738881958546961191061540549823312306739402610297305657628636064784,4660951425692861327159298236708631922860079892981850828798300507297804071801668855184288893031500493078244369,636626845124577580693375322432004168316362110058638293733858154004247515199146049610697195838289083862605847374965778,691525556414523753890062488331966782483478,38182514079275919992080814058907778042572470180957210338418836541425715693756377573164756762732538813225090788376,30507051717676777895601103960845337,69453588510943372952316744054822945322411515112118265746663965993638482247502656482171335176515333146,69453588510943372952316738626737384115717705222633322455460400576866757584869143218345022785421683739,171958756179495750442732408402939398505497262960925399680490142786761443448232114259737213226800269764826346176035051928937409564,1408686130622429231959382311613811680441063731925639591867445193353922410288548369299130782403033385160466728850358799800312585628706,8478221253777267406190225704246937138386816020704002308278469145826559412638349576490142327221283,69453588510943375441672530354035607267775980954728434073926597462469731018831965340340585039363419172,591068576128544786375659087864694579926487806557683824050253671920269256647282805569168751109961514557998183311584294,38182514079275920859862223002201929172376793251201122408185623645454628251730576854205560315721520117267459845159,38180561969196181880692502769033369776648509587010943550945561509973793138382328416093587824243141765058674454378460127276073,2562385145275783352007509005315218098047476171164193884119195319031241881400078733795083231023061194145258763904864070698,1400961865891750084465633453931906457913357092866272299,38182514110632894630404234118932542179947740800743945023600494985726518396429657550249179484449766145933294283820,573444107586085863258959533782623036855736971153526196911646617580359878540479187394904450515731296136237,72151889094243864628509955379719827913664509604934470938231128407497728709125557328818661820321918862473428053038,2562385144524213009386238497025484244698689801478791952602395465732122653947625743644442334533566726367048141541900135472,592299588153633791580429183729778109546318862705593120169373069171194833045993747774137420579561768287782075860364337,568963797548903444862428830778125289633687250005549797510879044574859827824346135085821644591478851349554,529502640778161447309630005580794178833752934241133763949878641923620452667746048260518028836252432103661126763523123,4337685633254698576360489272744764901677920269233740443867144463113069668824620911327390366344324049674693035887081663540,51971345090992864447950396140546255177407912343874774795315054853578402260625286134500052918274672272941202136113679759767344010164670596206342604696629,559837772666985801538169986512644858321924448799768511470327680394341617928040985238590134522128347789964252300271961981922666922429023679072808454857010241,568904646974549207287682675247597654512435186792028292901295027989450449603912759039161692142322880889262828907768898,568963797081648124156329378505825284681175995905979014779212400426479268771132991044509985567701192518725,4660951431434461404498152294106482588743076531727575276991171613844886816604394480900320993960460872014998650,2562385147680746007459128307761792059837000671142740546185409597950098905455632200726195931944387340089835620082334674044,4660951431434895285034353079883213655255848790942883901018886364513587891561250811377278450922704194727161101,568963797782527026917917549792752225967225858283904229616125707561424540125860925530720552905227817299227,4660951431434461404498152415560341821407084656603318079749838475477004891509453760296478140108785284217416988,20991059129802324648730978810464316885803626211862305394715037491304919177250446155423066303998785355220431357703607604587813,38182514128554680323519835448401945620466397585082847706362018585603624978904846824879467913738538780770913332537,370974035351972017585467850628703301052154757277493557309446829327863918842741435952696141866901341205388951757765932914405649750,1419778842146258634429944049824710369954456236145209174213951139755902201739683993089650391660528159492711901647864122620481116417375,208410829858311269809035372299304824072431823265261825180582833345978572640092063386707194364065341502065889121323677954099264105313040706921,4398207114772507280341973176165736696430800466192811005066362979460067848270819986907271180852213579156066989509110246777,312791155741088584236503844052839307898825078363084763910265611593894687403014904726090320039765538979222431685782956,57142988415346535403438716854587934224293304418162649958764053572567478787089299892790218070452174523036094828171598738377781339173097241614510331675071601023495605,19473232726402968975065963192692205,11630828274862150733250101655558469802007943781777936435390989481630703140233479495625091501962164042657252875988437978847272387297259003,295160831571262357014428915179655128754710114629329388927115334200721166760528093842214292664137834023540120420562744115250441727]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2244180120685814971664615145832427887892545780232015648072073001156737072282696237616349163501444694090479503210544085626660243459527483895452931333183709414074603379317162784708987479720421197461903157346706377060052742367236475753878727406805924586853349534763188586607809413563374184418377641617550267657157574147857510676948244897653245972699771252930416732464765607819999946550432440911837928519919733655894716204366635593749402971019423259063419654384331989204694343279662767063078896114446871865265442764528602413769188655926559274049289921617008566637363868594027611987295427306082914567234076859648511195022378520369633940485276693262440146494618986391066250106001146500861455846481555507396663892910543233155175221713599508107939938535980373684614273143883320709604206205406763833724219255042814766614508600204425549409143702119679821181379356427233172524573646625900087006020791979673978784549578647340716480267419628249962799428317874028700612691991531159182354294684210409429424893346289628461565996574493317845473013788356913068968337903182336387448925206620503219963407633959902598405155327468753776788304326776860338367365302424002445611265644362117007081765996559457784416634478038247399428792393684378251607983191144614299033670509442735191381936545548575699652004405739313449042560793391832730707187484143367755789757864043073066599844037218437374925608436357081123017029351822842636876610741517561032737801116402098426899903684786676286704711065616008219434388255238277337185061453925626479586552296148049092598425301528909379140588734978515417569144516124532581993151429835591190838095492890600703924362365606323291206364364662569867774840987832782571790003365101020763461165640576470119156216405382872015119330132906877818505389722252915801464183292110753388797257115963833198564753489812830982863738136205963404223283102286914341296716661420867155712037789932033386402635882821772393404769946945058234893037583832788966013533827217393306361947312262303372042225811373964931998866410074543665099124190047360360658105729473380532714821910900304796483238331681019023305104267326676777331338348435574894342402473966922284132957087033118745637652045306539188621770324249063839223838010565356596407807348073113981979994923922270876871668101062099073457078092182168422472148107537169880706596238987970111687516682236403955747090291980463901538028090303424160819157005257993009639808856434223163731067253264226393122444710286411628174033886655411892445411667926693075997583484560482872553024273937970090637492841913358195355970415134667396817159227921186096265503638729369812746409478231778629646880502322068975449393663190830197214696362883460213173113174189580201144171377448031230531966687483355009992950412126245766727137433224380955096289884362594573670683828238498940261098369182093390767533958912777894041997400164561922826947163880251390613477649246547442562466060519964456076752015028137447670231278299438738751665034714644583667532947850360126263613536011241324774860746)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [295160831571262357014428915179654861740027373997406367678922391554484650100111923472161981577471622795296596311913528212544663041,312791155741119941210274491993308677814457846962965222177333068018299063251974784810863907947672274512503435044171354,620619780107341599813061336035800490392303811350495941995833353604398826031382324745755608245375339388765297814122159,69453588510943372952316738626737384125591536084622545145861020787998406513955505210372290357823123156,62276058618861519703475124401610177752302693271498031915708147,69453588596499881215366010278614474175085926659208518427708508614606485568038821694910523336399368091,312791155741119941210274491993308738522860729016998696638843985444212488646802846942348461997283076369416878188244921,103123492749734243232842899969484693366340491231062765012530738944352624268497625375834146552337590137680977944905837896743686275360300029153613134802885,1426831177462675370987394068597964218418923645243798964248004973666776322481872661002760973952810217286598886827045322161338233041226551504515018,11630828274862150733250101656035533192894320511423385231719290716318853771586118032016189876408613552353676894137352934447362974624624624,6344158341140950995226565484935043313792567489075910312502790404706349179926557772511223705058707262206605652307976307114115328134829667663048978431]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 577421285362541669318591391512058155548350003240903774688938678073730971717879481240794365593760224320655577554549818002920484668782850137514680289999505502815066549086256519188225254167891356399183590596795813446639370170536514791793745283984250015388311079725684030768642247978932229618584574713929344596483553276306302423593541589501198022711752169358362199043482741939799803989616938588220036096174570273994078808522691426052767319748897438740434625909494588400073168464681228192848800045860795907235859685672888535043741892461372029216687063404547243488135721549951839885287311446874473437256650021252865495412459233417272768327089737325854714445580623669261626993664444403443655366312194084275421816085702372763839917736389558336913664954486650448065139481687773713998507783405690865643419471296383011801586026762585371838283257618622700774829258762768759854471214561839781786557190616374206689042064891104246715163253775426421467371448521454861568224427610737861645662990618614046614409607507678874888282558034920495486890552578488613134107360534728859571958776849566948493962163367033448006873847808332988027445282204451266767595259200814631835007916185275759704314570003814847909934185225959736458481524868284537240824209121679962699284730027772670946254696711555475635807426707786734661023630810979696589366096008200952365236660566607863002382596055042706689641294191759926927483839520762020535856382944707224762252720056293402785635750198233734985145958555350713187929448210553208630119042911698187090531301145921428016146633366992080542868966763201524492079644693053207723293511401506903273763238374130077769739963489130663224436848607772972516203550809366430894149373890894038965055760960027297257940396644092965779465204335865213121377607081569320828968088740645037503170426622076816026173139041344975612806268660280528856658914295269600189085152389082576438399893672180309269812936174346518811415955058218262153263896508006980382607486781276660677083576933566950487547051130381275239341206562185917317761216759816541856162689407782800893670929313899544990746468049000571041510217633350537661849975238635614150084957923775061478956060590623994401350707425538975710122885634695456200404050468879885421231135441790342119656900334604364816235591031432553708402316368724402896440905223082371710520304989797818323312781232545657984939073185125456811170125865414979247620685479600528046589823805419109647522127482590614863064628812304280112052012103678243150758444640380451829468577691679580325468391891103878744837958682534853010560272753648906380779398900515729543892427984266088682622193380008853011452033529217232118622329346901626337101766465487974480402170459241185228369836197490337074446157576098561482837277083480551482386638998904285129)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [8478221253777267206093351883146653334438196432319401284500632482687206134569898669782529365619193,9266303372397704829103425979942395203085061245814790326708909195579606560018827723273916488045090614498406911]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 57228062486082081257484118248076996855630722199781321994478701830962299499998915276844892993513455367108454370764150838184582741120080814547416757437731010164331271980550799526652995754722446373848255263338648077495619544782691114357839906339516255019771781793449390582172936231343507214282067844456979182969243073347087400769251070593810343562954921822520341503824385088546511210165613393918153528958744417907509501018867484263213294274428233117992969854917665305725614476892549006226873483710292044575629700896612307741508334611851473204876715013861766727799156366008868637878097170616193521650441709015344731639697555122800721686811857385698506627974574373409034158311781373095764766188031251876889391223706396459714986197708742705415049960804340366523764943120427383491148784160990447832919452140207668184886184289121077025171756577701228299846087377491498271767633985544318664915563465129877423479100351335211301031900885170579903513927480903154521331203515661780598312746563841484365432052344186080479738657057162455140097964039674583129575193571890923021249864571416552237430561910752629750510048754428272716565035770025214831511055236601041256633235567624850000286722535732411825137708363442404306904255120349029347264479029114624303898308065422113500371557788921179630847455654025263214605615779456953272178979158844053172008775693053600689378463747872614941125516631512857236961379927924980808837358894349058819765569891810185026656479363330250172604864463602520089320250160591739655928534104522503902031445693296868398574956090562098122482775151629942608160075053122895209950450568653227961860016696955564500597527382129593453054425685974539491326411310286865168536559530120761087425086030208705251052425267853395804587528234979543061687959750024325258318614646419410046550833687439985601856386779652985665842964404879617367227285930839432827840641825404660546307699094579915636774930807838385830412928314301556537647460025178803346260313442553203944152252217910712706872022436975786419612076254808522241544020461075620882374477339606362965188978500430478761767161505771887665355237583230582590465414530168239181902779106713486036937518444666390170203498489685199282681700168993823090583548713685111477307064002487212169661185675399380579835497960168597402219979689953346716921979708048977968335574769688417006925100636753966513641307137630929020361513250232910970787098992014387169985210315105680743423791783472024311222574861560214993246249393168789094279658431514461742746585288746446039168634623589395234825473313390290910568027110894628698302819820339307665210247471127678803054034179637860388095393731418092802754519560326964577092585551735898211070734478434038041229280589220164204573914872683888)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [126335341539640235991676924871603449202153033499637997492026312989562174485729526866359193]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 410 s17 12800 (Replay.Compact.unpack 410 12800 578216321717373969517500907274442497204780510245889801604224799326410735520658647667204589991108776634383392281415726736002861201452395544922649242310611409996072604174493453736969300888413802142188718490544742293639745198024006410988213819015787904175743992929885314756442359381094736000272162760328349871349414062891777237068302006392245087204211784245156351017160553965923573342169225181939589154798152236521691634659794370428165369635012994279144925720905426870831136768530029427465043686368344025716557363065515716713988344443454976699994078104284608869314500459813281388934124410204016850993139302783648749117761765261256118148601714462797446892259196811286306594504130355037195902655958929045360313599889849987786230939810699634186388178764068601759891573945945719325540949935782556660892230191469147188814042991298203897010311374705098459060625080470482427438239536225281176464148464820425025806943127883514886118985187789615175092280439314927037510027782925815324431126426636452554153587832867929138626883751060754580548509121365382901861794196171009110214899091027644328455625939075796503806283884669218995667348850334688504751711184582483020603362884085414363889674040154111336250426397510354683943213678677169556504297859187571982938371455808846540289542986212901969921659946588193684235114084856672805201562229384913236263291744777208785733100101052389794828867421471455431442071705736149207276567891420253579371628136912478769130277811159517738016272343708447643335053129316730006468995346771060829209698920899207291503501034194395546745243695256972929074065495328338910677696875645464151396956215656596854692765421522536718399618053220804609812306420889040290100470368783236915584916487236462137999946684536512018634107982798300033413124005662592847341273479008682715085125457874837913562505021709226641945408186349806108863442113311995720333601624932989962433200587958881767040200276133298083226496089088852482364992896924128896141209315451661206916812550529379230686494787409620832232379369902673938119712847293196505966802383630124781973836186882947423103591334443907664818585033988783251811560858287207690360674887647851420176315423921370336514441398946969229862873582992061246929128807520539403476713836703901745721414)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634391879435199927045449474796670066803498252675182619787272 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 13209
  rw [show get s18 13209 = 32566525367594646634391879435199927045449474796670066803498252675182619787272 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634391879435199927045449474796670066803498252675182619787272)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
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
    (b72 : f 72 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634391879435199927045449474796670066803498252675182619787272 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634391879435199927045449474796670066803498252675182619787272 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=145 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b32,b36,b38,b49,b61,b63,b65,b72,b76,b77,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have b12 : total t p u 12 = true := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j8.mpr trivial)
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
    exact eq.mpr (j7.mpr trivial)
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j6.mpr trivial)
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
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b32 b36 b38 b49 b61 b63 b65 b72 b76 b77 b86 b91 b112 b113 b125 b127
