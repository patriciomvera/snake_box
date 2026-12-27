import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4342021) (.fork (leaf 12644987756547) (leaf 13745036271623)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 653673446877058981934644903940)) (.fork (leaf 18143619719177) (leaf 4227337))) (.fork (.fork (leaf 14844413698051) (leaf 24740152582149)) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 25840603750407) (.fork (leaf 44535522664463) (leaf 61028197326863)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44531361898509) (leaf 79720028971023)) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 53331750035473) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (.fork (leaf 31339638366229) (leaf 48933971894293))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (leaf 53332286906393))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4342041)))) (.fork (.fork (.fork (leaf 4374809) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4243741)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 4342045)) (.fork (leaf 708149458509379421723259224078) (leaf 53330676293663))) (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54429248413699))) (.fork (.fork (leaf 29140078338053) (leaf 30239724199943)) (.fork (leaf 56628003266567) (.fork (leaf 32438747504683) (leaf 95111044505643)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95115071037477)))) (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 35737416605713) (leaf 32439284441139)) (.fork (leaf 31339772813363) (.fork (leaf 99513654517813) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 4243765))) (.fork (.fork (leaf 4374837) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 35738356228151)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4358455)) (.fork (leaf 35737953558581) (leaf 31339772813337))) (.fork (.fork (leaf 35737953558553) (leaf 35737953542169)) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823216705591) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4399639) (leaf 54430456635395)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868))) (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4243781)) (.fork (leaf 4342085) (leaf 4391237)))) (.fork (.fork (.fork (leaf 44535523156043) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 53332689952847) (leaf 53331750412365)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412305) (leaf 53331750395921))))) (.fork (.fork (.fork (leaf 64327672045637) (leaf 841863304062557166928214392852)) (.fork (leaf 53332555800661) (leaf 4243797))) (.fork (.fork (leaf 4342101) (leaf 53332690018391)) (.fork (leaf 48934106603545) (.fork (leaf 53332287348761) (leaf 53332287332377)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555817037) (leaf 68725987057755)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 70926889394269)) (.fork (leaf 53332690034775) (leaf 53332690034767))) (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 69825498701903) (.fork (leaf 69825498701855) (leaf 70927023611999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70925010313305) (leaf 53332555800609)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4243811) (leaf 4276579)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 68726792429613)) (.fork (leaf 68726792233005) (leaf 69826438291503))) (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 64329148555315) (leaf 68727329300533)))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 921101138278652443468940214356)) (.fork (leaf 4243829) (leaf 69826975162423))) (.fork (.fork (leaf 69826975031351) (leaf 4301323)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4391293) (leaf 70927023824959)) (.fork (leaf 69827243663423) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023611969)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 74225961426947)) (.fork (leaf 80823031193603) (leaf 80823165411331))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 108311090339971)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (leaf 78624276406403))) (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493)))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 88520417992841) (.fork (leaf 114909770817679) (leaf 114909770817673)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134704470073493) (leaf 4473237)) (.fork (leaf 87421711769627) (leaf 86322065858587))) (.fork (.fork (leaf 102814874558491) (leaf 87421577486363)) (.fork (leaf 102815008776219) (leaf 120406926319643)))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 88521223397517) (.fork (leaf 103914654638235) (leaf 121506840682651)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 105014032031887) (leaf 106113677910161))) (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160)) (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 1030033819615609698666218192928) (leaf 1030033818471898054197563752480))))) (.fork (.fork (.fork (leaf 4424097) (leaf 4456865)) (.fork (leaf 4489633) (leaf 4522401))) (.fork (.fork (leaf 4538785) (leaf 4571553)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517413499013))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4571559) (.fork (leaf 92919941079177) (leaf 101716168319113)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 130303739125805)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 96218744414351) (.fork (leaf 131404458746027) (leaf 105015105872015)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 131403384938639)) (.fork (leaf 131404458745903) (leaf 131403384741935))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 97318524526761)))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (.fork (leaf 4473269) (leaf 135802505322663)) (.fork (leaf 1084492905179650891422031331382) (leaf 136905775063223))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 136901614297257)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4555199)) (.fork (leaf 106115691389089) (leaf 141300197744801))) (.fork (.fork (leaf 106115557171361) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501))) (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 119311441666247) (leaf 114912455598217))) (.fork (.fork (leaf 119311039013001) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (leaf 4424137))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4440523))) (.fork (.fork (leaf 4489675) (leaf 4538827)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4587981) (.fork (leaf 131405532717199) (leaf 131405532684431)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 132505178595529)) (.fork (leaf 114912858284177) (leaf 132505178579145))) (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 1148876064014398190837610709072)))) (.fork (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4506065) (leaf 4538833))) (.fork (.fork (leaf 4587985) (leaf 1153833264669805403740172337234)) (.fork (leaf 4522451) (.fork (leaf 121510599237781) (leaf 1158785629363652716748094996564)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)) (.fork (leaf 136905641107669) (leaf 136905775325399))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 136903762043081) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 1168690358751333830316596068440) (leaf 4473305)) (.fork (leaf 121510733373595) (leaf 138003542139035))) (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 139103053766861) (.fork (leaf 139103053717709) (leaf 139103053652125)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 1178586625400023222798062420060)) (.fork (leaf 4440541) (leaf 4563499))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 135805726941411) (leaf 131407143526567)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 127008828350631)) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 141303956250857) (leaf 138004750229731))) (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 132507057873069) (leaf 132507057823917)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127393965) (leaf 132507192090831))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423)))) (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (leaf 4588015))) (.fork (.fork (leaf 132507192107241) (leaf 141303419363565)) (.fork (leaf 132507192107217) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (leaf 138005287166179))) (.fork (.fork (leaf 135805995344051) (leaf 139104933028083)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576181)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (.fork (leaf 141304224751861) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 136905775440087))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4407799) (leaf 1247920940039696207939779362936)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4588025)) (.fork (leaf 139105067229307) (leaf 139105067163771))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4432411))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751809)) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1876069)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 96216998600721) (leaf 99515533533201)))) (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 99517546799151) (leaf 117110135758901))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 12080021515)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 11 0 (by decide)),⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 12885426187) (leaf 12886040640))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 14362435670) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912572540) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 1 42 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 109960827043856) (leaf 112159850332176))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (leaf 136349106503696)))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 10201751576)) (.fork (leaf 1335443) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1597587) (leaf 13422977096)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 14228283476)) (.fork (leaf 14362501206) (leaf 16107331696))) (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (leaf 10201096216))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 117657945423896)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩,⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩,⟨(jointC h 11 0 37 0 (by decide)),⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 12080021539))) (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13422362659)))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (.fork (leaf 16912769148) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 109962840309806)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩,⟨(jointC h 11 0 61 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 131953610063926) (leaf 136351656640566))) (.fork (.fork (leaf 138550679928886) (leaf 13087801408)) (.fork (leaf 109964048269376) (leaf 112163071557696)))) (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 16913031292)) (.fork (leaf 112163608428616) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 136352864600136) (leaf 138551887888456)))) (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (leaf 136353133035596))) (.fork (.fork (leaf 138552156323916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 131955757547606)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2301963)))) (.fork (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2727947))) (.fork (.fork (leaf 2891787) (leaf 3121291)) (.fork (leaf 3285131) (.fork (leaf 3481611) (leaf 3481739)))))) :=
  ⟨⟨⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 61 0 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580043) (leaf 3678347)) (.fork (leaf 3743883) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4169867))))) (.fork (.fork (.fork (leaf 18858770448) (leaf 21543125008)) (.fork (leaf 23690608656) (leaf 25569656848))) (.fork (.fork (leaf 28522446864) (leaf 30133059600)) (.fork (leaf 30938365968) (.fork (leaf 33354285072) (leaf 33891155984)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2302099) (leaf 2629779))) (.fork (.fork (leaf 2891923) (leaf 3121299)) (.fork (leaf 3481747) (leaf 3580051)))) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3842195) (leaf 4071571))) (.fork (.fork (leaf 4137107) (leaf 4169875)) (.fork (leaf 18321965080) (.fork (leaf 20335231000) (leaf 21543190552)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩,⟨(endpointC h 11 0 7 0 (by decide)),⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690674200) (leaf 25569722392)) (.fork (leaf 25703940120) (leaf 26911899672))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 30133125144) (.fork (leaf 30938431512) (leaf 33354350616))))) (.fork (.fork (.fork (leaf 33891221528) (leaf 34159656984)) (.fork (leaf 2236451) (leaf 2236579))) (.fork (.fork (leaf 2301987) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 47 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩,⟨(endpointC h 11 0 62 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩,⟨(endpointC h 11 0 31 1 (by decide)),⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 61 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 3285155) (leaf 3481635))) (.fork (.fork (leaf 3481763) (leaf 3514531)) (.fork (leaf 3580067) (leaf 3678371)))) (.fork (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071459) (leaf 4071587))) (.fork (.fork (leaf 4137123) (leaf 4169891)) (.fork (leaf 18322145326) (.fork (leaf 21543370798) (leaf 23690854446)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30133305390) (leaf 30670176302))) (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 34159837230) (.fork (leaf 18322194484) (leaf 21543419956))))) (.fork (.fork (.fork (leaf 23690903604) (leaf 26912129076)) (.fork (leaf 28522741812) (leaf 30133354548))) (.fork (.fork (leaf 30938660916) (leaf 33354580020)) (.fork (leaf 33891450932) (.fork (leaf 34159886388) (leaf 18322210870)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 22 0 61 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 59 1 (by decide)),⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859081782) (leaf 21543436342)) (.fork (leaf 23690919990) (leaf 25569968182))) (.fork (.fork (leaf 26912145462) (leaf 28522758198)) (.fork (leaf 30133370934) (leaf 30670241846)))) (.fork (.fork (.fork (leaf 30938677302) (leaf 33354596406)) (.fork (leaf 34159902774) (leaf 18322292800))) (.fork (.fork (leaf 18859163712) (leaf 21543518272)) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 23691001920)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 11 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25570050112) (leaf 25704267840)) (.fork (leaf 26912227392) (leaf 28522840128))) (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 30938759232) (leaf 31475630144)))) (.fork (.fork (.fork (leaf 32549371968) (leaf 33354678336)) (.fork (leaf 33891549248) (leaf 34159984704))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (.fork (leaf 2482243) (leaf 2629699)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 62 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 49 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2728003)) (.fork (leaf 2744387) (leaf 2891843))) (.fork (.fork (leaf 2891971) (leaf 3121347)) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3580099) (leaf 3678403))) (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 4071491) (leaf 4071619)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 1 61 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137155) (leaf 4169923)) (.fork (leaf 18322358344) (leaf 21543583816))) (.fork (.fork (leaf 23691067464) (leaf 25570115656)) (.fork (leaf 25704333384) (.fork (leaf 26912292936) (leaf 28522905672))))) (.fork (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (leaf 33891614792))) (.fork (.fork (leaf 34160050248) (leaf 18322391116)) (.fork (leaf 18859262028) (.fork (leaf 20335657036) (leaf 21543616588)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩,⟨(endpointC h 35 0 62 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩,⟨(endpointC h 37 0 11 0 (by decide)),⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691100236) (leaf 28522938444)) (.fork (leaf 30133551180) (leaf 33354776652))) (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18322456660) (leaf 20738375764)))) (.fork (.fork (.fork (leaf 21543682132) (leaf 23691165780)) (.fork (leaf 26912391252) (leaf 28523003988))) (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 33354842196) (.fork (leaf 18322473046) (leaf 21543698518)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691182166) (leaf 28523020374)) (.fork (leaf 30133633110) (leaf 30938939478))) (.fork (.fork (leaf 33354858582) (leaf 18322686064)) (.fork (leaf 18859556976) (.fork (leaf 20335951984) (leaf 20738605168))))) (.fork (.fork (.fork (leaf 21543911536) (leaf 22886088816)) (.fork (leaf 23691395184) (leaf 25570443376))) (.fork (.fork (leaf 26912620656) (leaf 28523233392)) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 30939152496)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 47 0 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 11 0 (by decide)),⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩,⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33355071600) (leaf 33891942512)) (.fork (leaf 34160377968) (leaf 17517445240))) (.fork (.fork (leaf 18322751608) (leaf 18859622520)) (.fork (leaf 19262275704) (leaf 20336017528)))) (.fork (.fork (.fork (leaf 20738670712) (leaf 20872888440)) (.fork (leaf 21543977080) (leaf 22483501176))) (.fork (.fork (leaf 23691460728) (leaf 26912686200)) (.fork (leaf 28523298936) (.fork (leaf 28925952120) (leaf 29328605304)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩,⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 1 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩,⟨(endpointC h 59 0 14 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 26 0 (by decide))⟩,⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 19 1 (by decide)),⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133911672) (leaf 30670782584)) (.fork (leaf 30939218040) (leaf 32549830776))) (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 18322784380) (.fork (leaf 18859655292) (leaf 20336050300))))) (.fork (.fork (.fork (leaf 21544009852) (leaf 23691493500)) (.fork (leaf 26912718972) (leaf 28523331708))) (.fork (.fork (leaf 28925984892) (leaf 30133944444)) (.fork (leaf 30939250812) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 49 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4342021) (.fork (leaf 12644987756547) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 653673446877058981934644903940)) (.fork (leaf 18143619719177) (leaf 4227337))) (.fork (.fork (leaf 14844413698051) (leaf 24740152582149)) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 25840603750407) (.fork (leaf 44535522664463) (leaf 61028197326863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44531361898509) (leaf 79720028971023)) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 53331750035473) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (.fork (leaf 31339638366229) (leaf 48933971894293))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (leaf 53332286906393))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4342041)))) (.fork (.fork (.fork (leaf 4374809) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4243741)))))) (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 4342045)) (.fork (leaf 708149458509379421723259224078) (leaf 53330676293663))) (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54429248413699))) (.fork (.fork (leaf 29140078338053) (leaf 30239724199943)) (.fork (leaf 56628003266567) (.fork (leaf 32438747504683) (leaf 95111044505643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95115071037477)))) (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 35737416605713) (leaf 32439284441139)) (.fork (leaf 31339772813363) (.fork (leaf 99513654517813) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 4243765))) (.fork (.fork (leaf 4374837) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 35738356228151))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4358455)) (.fork (leaf 35737953558581) (leaf 31339772813337))) (.fork (.fork (leaf 35737953558553) (leaf 35737953542169)) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 69823216705591) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4399639) (leaf 54430456635395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868))) (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4243781)) (.fork (leaf 4342085) (leaf 4391237)))) (.fork (.fork (.fork (leaf 44535523156043) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093)))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 53332689952847) (leaf 53331750412365)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412305) (leaf 53331750395921))))) (.fork (.fork (.fork (leaf 64327672045637) (leaf 841863304062557166928214392852)) (.fork (leaf 53332555800661) (leaf 4243797))) (.fork (.fork (leaf 4342101) (leaf 53332690018391)) (.fork (leaf 48934106603545) (.fork (leaf 53332287348761) (leaf 53332287332377)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555817037) (leaf 68725987057755)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 70926889394269)) (.fork (leaf 53332690034775) (leaf 53332690034767))) (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 69825498701903) (.fork (leaf 69825498701855) (leaf 70927023611999)))))) (.fork (.fork (.fork (.fork (leaf 70925010313305) (leaf 53332555800609)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4243811) (leaf 4276579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 68726792429613)) (.fork (leaf 68726792233005) (leaf 69826438291503))) (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 64329148555315) (leaf 68727329300533)))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 921101138278652443468940214356)) (.fork (leaf 4243829) (leaf 69826975162423))) (.fork (.fork (leaf 69826975031351) (leaf 4301323)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))))) (.fork (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4391293) (leaf 70927023824959)) (.fork (leaf 69827243663423) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023611969)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 74225961426947)) (.fork (leaf 80823031193603) (leaf 80823165411331))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 108311090339971)))))) (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (leaf 78624276406403))) (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493)))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 88520417992841) (.fork (leaf 114909770817679) (leaf 114909770817673)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134704470073493) (leaf 4473237)) (.fork (leaf 87421711769627) (leaf 86322065858587))) (.fork (.fork (leaf 102814874558491) (leaf 87421577486363)) (.fork (leaf 102815008776219) (leaf 120406926319643)))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 88521223397517) (.fork (leaf 103914654638235) (leaf 121506840682651)))))) (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 105014032031887) (leaf 106113677910161))) (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160)) (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 1030033819615609698666218192928) (leaf 1030033818471898054197563752480))))) (.fork (.fork (.fork (leaf 4424097) (leaf 4456865)) (.fork (leaf 4489633) (leaf 4522401))) (.fork (.fork (leaf 4538785) (leaf 4571553)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517413499013))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4571559) (.fork (leaf 92919941079177) (leaf 101716168319113)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 130303739125805))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 96218744414351) (.fork (leaf 131404458746027) (leaf 105015105872015)))))) (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 131403384938639)) (.fork (leaf 131404458745903) (leaf 131403384741935))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 97318524526761)))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (.fork (leaf 4473269) (leaf 135802505322663)) (.fork (leaf 1084492905179650891422031331382) (leaf 136905775063223))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 136901614297257)))))) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4555199)) (.fork (leaf 106115691389089) (leaf 141300197744801))) (.fork (.fork (leaf 106115557171361) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))))) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501))) (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 119311441666247) (leaf 114912455598217))) (.fork (.fork (leaf 119311039013001) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (leaf 4424137))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883)))))) (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4440523))) (.fork (.fork (leaf 4489675) (leaf 4538827)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4587981) (.fork (leaf 131405532717199) (leaf 131405532684431))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 132505178595529)) (.fork (leaf 114912858284177) (leaf 132505178579145))) (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 1148876064014398190837610709072)))) (.fork (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4506065) (leaf 4538833))) (.fork (.fork (leaf 4587985) (leaf 1153833264669805403740172337234)) (.fork (leaf 4522451) (.fork (leaf 121510599237781) (leaf 1158785629363652716748094996564)))))) (.fork (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)) (.fork (leaf 136905641107669) (leaf 136905775325399))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 136903762043081) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 1168690358751333830316596068440) (leaf 4473305)) (.fork (leaf 121510733373595) (leaf 138003542139035))) (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 139103053766861) (.fork (leaf 139103053717709) (leaf 139103053652125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 1178586625400023222798062420060)) (.fork (leaf 4440541) (leaf 4563499))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 135805726941411) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 127008828350631)) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 141303956250857) (leaf 138004750229731))) (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 132507057873069) (leaf 132507057823917)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127393965) (leaf 132507192090831))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423)))) (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (leaf 4588015))) (.fork (.fork (leaf 132507192107241) (leaf 141303419363565)) (.fork (leaf 132507192107217) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (leaf 138005287166179))) (.fork (.fork (leaf 135805995344051) (leaf 139104933028083)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (.fork (leaf 141304224751861) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 136905775440087))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4407799) (leaf 1247920940039696207939779362936)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4588025)) (.fork (leaf 139105067229307) (leaf 139105067163771))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4432411))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751809)) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 96216998600721) (leaf 99515533533201)))) (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 99517546799151) (leaf 117110135758901))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 12080021515)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 12885426187) (leaf 12886040640))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 14362435670) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912572540) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 109960827043856) (leaf 112159850332176))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (leaf 136349106503696)))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 10201751576)) (.fork (leaf 1335443) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1597587) (leaf 13422977096)))))) (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 14228283476)) (.fork (leaf 14362501206) (leaf 16107331696))) (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (leaf 10201096216))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 117657945423896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 12080021539))) (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13422362659)))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (.fork (leaf 16912769148) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 109962840309806)))))) (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 131953610063926) (leaf 136351656640566))) (.fork (.fork (leaf 138550679928886) (leaf 13087801408)) (.fork (leaf 109964048269376) (leaf 112163071557696)))) (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379)))))) (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 16913031292)) (.fork (leaf 112163608428616) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 136352864600136) (leaf 138551887888456)))) (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (leaf 136353133035596))) (.fork (.fork (leaf 138552156323916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 131955757547606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2301963)))) (.fork (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2727947))) (.fork (.fork (leaf 2891787) (leaf 3121291)) (.fork (leaf 3285131) (.fork (leaf 3481611) (leaf 3481739)))))) (.fork (.fork (.fork (.fork (leaf 3580043) (leaf 3678347)) (.fork (leaf 3743883) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4169867))))) (.fork (.fork (.fork (leaf 18858770448) (leaf 21543125008)) (.fork (leaf 23690608656) (leaf 25569656848))) (.fork (.fork (leaf 28522446864) (leaf 30133059600)) (.fork (leaf 30938365968) (.fork (leaf 33354285072) (leaf 33891155984)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2302099) (leaf 2629779))) (.fork (.fork (leaf 2891923) (leaf 3121299)) (.fork (leaf 3481747) (leaf 3580051)))) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3842195) (leaf 4071571))) (.fork (.fork (leaf 4137107) (leaf 4169875)) (.fork (leaf 18321965080) (.fork (leaf 20335231000) (leaf 21543190552)))))) (.fork (.fork (.fork (.fork (leaf 23690674200) (leaf 25569722392)) (.fork (leaf 25703940120) (leaf 26911899672))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 30133125144) (.fork (leaf 30938431512) (leaf 33354350616))))) (.fork (.fork (.fork (leaf 33891221528) (leaf 34159656984)) (.fork (leaf 2236451) (leaf 2236579))) (.fork (.fork (leaf 2301987) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 3285155) (leaf 3481635))) (.fork (.fork (leaf 3481763) (leaf 3514531)) (.fork (leaf 3580067) (leaf 3678371)))) (.fork (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071459) (leaf 4071587))) (.fork (.fork (leaf 4137123) (leaf 4169891)) (.fork (leaf 18322145326) (.fork (leaf 21543370798) (leaf 23690854446)))))) (.fork (.fork (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30133305390) (leaf 30670176302))) (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 34159837230) (.fork (leaf 18322194484) (leaf 21543419956))))) (.fork (.fork (.fork (leaf 23690903604) (leaf 26912129076)) (.fork (leaf 28522741812) (leaf 30133354548))) (.fork (.fork (leaf 30938660916) (leaf 33354580020)) (.fork (leaf 33891450932) (.fork (leaf 34159886388) (leaf 18322210870))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18859081782) (leaf 21543436342)) (.fork (leaf 23690919990) (leaf 25569968182))) (.fork (.fork (leaf 26912145462) (leaf 28522758198)) (.fork (leaf 30133370934) (leaf 30670241846)))) (.fork (.fork (.fork (leaf 30938677302) (leaf 33354596406)) (.fork (leaf 34159902774) (leaf 18322292800))) (.fork (.fork (leaf 18859163712) (leaf 21543518272)) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 23691001920)))))) (.fork (.fork (.fork (.fork (leaf 25570050112) (leaf 25704267840)) (.fork (leaf 26912227392) (leaf 28522840128))) (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 30938759232) (leaf 31475630144)))) (.fork (.fork (.fork (leaf 32549371968) (leaf 33354678336)) (.fork (leaf 33891549248) (leaf 34159984704))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (.fork (leaf 2482243) (leaf 2629699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2728003)) (.fork (leaf 2744387) (leaf 2891843))) (.fork (.fork (leaf 2891971) (leaf 3121347)) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3580099) (leaf 3678403))) (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 4071491) (leaf 4071619)))))) (.fork (.fork (.fork (.fork (leaf 4137155) (leaf 4169923)) (.fork (leaf 18322358344) (leaf 21543583816))) (.fork (.fork (leaf 23691067464) (leaf 25570115656)) (.fork (leaf 25704333384) (.fork (leaf 26912292936) (leaf 28522905672))))) (.fork (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (leaf 33891614792))) (.fork (.fork (leaf 34160050248) (leaf 18322391116)) (.fork (leaf 18859262028) (.fork (leaf 20335657036) (leaf 21543616588)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23691100236) (leaf 28522938444)) (.fork (leaf 30133551180) (leaf 33354776652))) (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18322456660) (leaf 20738375764)))) (.fork (.fork (.fork (leaf 21543682132) (leaf 23691165780)) (.fork (leaf 26912391252) (leaf 28523003988))) (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 33354842196) (.fork (leaf 18322473046) (leaf 21543698518)))))) (.fork (.fork (.fork (.fork (leaf 23691182166) (leaf 28523020374)) (.fork (leaf 30133633110) (leaf 30938939478))) (.fork (.fork (leaf 33354858582) (leaf 18322686064)) (.fork (leaf 18859556976) (.fork (leaf 20335951984) (leaf 20738605168))))) (.fork (.fork (.fork (leaf 21543911536) (leaf 22886088816)) (.fork (leaf 23691395184) (leaf 25570443376))) (.fork (.fork (leaf 26912620656) (leaf 28523233392)) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 30939152496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33355071600) (leaf 33891942512)) (.fork (leaf 34160377968) (leaf 17517445240))) (.fork (.fork (leaf 18322751608) (leaf 18859622520)) (.fork (leaf 19262275704) (leaf 20336017528)))) (.fork (.fork (.fork (leaf 20738670712) (leaf 20872888440)) (.fork (leaf 21543977080) (leaf 22483501176))) (.fork (.fork (leaf 23691460728) (leaf 26912686200)) (.fork (leaf 28523298936) (.fork (leaf 28925952120) (leaf 29328605304)))))) (.fork (.fork (.fork (.fork (leaf 30133911672) (leaf 30670782584)) (.fork (leaf 30939218040) (leaf 32549830776))) (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 18322784380) (.fork (leaf 18859655292) (leaf 20336050300))))) (.fork (.fork (.fork (leaf 21544009852) (leaf 23691493500)) (.fork (leaf 26912718972) (leaf 28523331708))) (.fork (.fork (leaf 28925984892) (leaf 30133944444)) (.fork (leaf 30939250812) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [31289353161211282100225,43893531317140859200334999466348547,513829190448619188720340998,200727545010089187232405967261389066267,200727545178449032575217684647669960732,186104251986542214890497141950568992830,186104982787173698806800374975771217987,43974660955555465882030788471492682,204715715923834479875035254791665914030,22717804197570936019325552790081718,180786690887057399296261342489443831996,180786690887057399296261375476134842558,4536095224758256227553485590719,32886730854116157514563312765433374896712696565955,25151990491887668129870123727786184,40161567950068951842328705229721804,334986226631124635566015799560618381553,36754123136655471211105567013671201,22717804196366732980586534314742053,22068687851214777970012097658523945,2308629783299049774904388932634775343337772,334986226591506927531424742891830645037,233962301564917945434038904101108486447,289791500574969112473477099017311228208,180781498580256658232740009300354928946,43567269502090665129625028923593012,206045106198743160584691743550461382966,180786691055414826934773596026428461367,180786691055414826935007800800579948857,180786691055417244786286724495748370747,3169205089899514502266808701244,34400878286054996355003299541553471,334986226631124635566015735788138664256,145237709121,281815159004971260743622292214492959045,337644439194149424428049649083057312072,41216362200273177183272971102196043,337644682622678749505226878858565652813,24989711405599679413259709092335951,147387617616,111951057234,42269670743487100654289191162679637,149531234647,146314006873,139865002330,149533528411,146311647582,281811264772426257750606996552715342176,139864215905,223676219365146526047015269,15578396065443909484708332898619751,3288099321908733349556975440234,1484759985806680735895459857299617038740705919328588140,304677643984648196863725934,232140323415797669238149488,28337441763843861025138,233962301564917945434128989302559871347,34388352219162156208501,37929982867170267763066,212692057929625910616795628322530791804,329668097554835392535778668967513035133,3169281252668872079474821173636,25962752021863400093065534578921871,25962752094399687139706233443357072,265862476112590165051119559366939251092,265862232723678548598829126245079847318,3169205088866370713557492830654,34401264525765547754731697400451529,34887626399937359663897843822203339,209004190203027195483829063202642501465242642108880671530757198284,186104252075671479867369263687937561037,186104251986539797038821883895201075662,2308641084901010426155525582032168899842511,2177966007916210485012578995696456264323536,43242750948432238402841872903016915,329669314608361220000863092695000158678,281816538773338266188432059822844940759,112104977644211610339942981326219496501557008687475583680736081810753510504251943240270953314405945816,105543225469862573109727462838048557437831574946878322647274025538431184467671570406602684363668820442,1043789682923972734441733369441459813610168850705557531624028880596830546870039650130842744286592714772955,129669632477,329669314529127012267078777397937967583,334986226591504507318584238012697940448,297767842154862020708585894520412967394,212690516010896621932307325074059301349,25962722349988821341376621411570152,2532113323003378157311464946067758584022014478111618211181819020834104842802856608548440317732028086510415521916158841322,32454242362093741088905258800255469,37731428787162574489585532933026111309794636982077980133902992263498790786651834488420015272583125587299957576175,40242836246231324739646833957540336,37321971159045143031472553543995890,4437082994599965164110731022835,37731153544927926248228747863011935870154859163757449586903420028819048498045049867278651661485066449262810862069,149533594102,329669071219445976475389449755034128887,281815158995077412869076037362729095672,281815565128544398711162796566763540986,35374632025900666463176820036080124,13484440869216839725624614834640288116794902846898401274376754801772122990974900071982578167550461,329669314529129430118844100839923421695]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 198420023916078835583851431177650384998491944926996073525533857916347690306061823743263249316645565078005071755452837976217869645704149969096278537138069983618071700272197070936238027977602779470715319552212214491049377447700425958120006672836422433284476426657743953257890896040465248248159141981345851845343099820182167506416818120962434520036933854989271006792049900189393705116875822348344868771941999193266417953392974689910086824805139559623117052133369048140164654124176574476844053090790017209816468925662215249114029352384624193149011594043490970156519345143419261902622679249184931704447861002253163667455147671480691489644603573511532026146168828434258283310625921571498037723533191630509848364333239314202485709359708558547340140009407474502519591872032906485705451970330137815544277253697856803644421079294676366192690774840018567999642158571665499403121365959409056625521672386342813266074486786293043332101281679033117385806507917654601348395907296815843261388905911014273318522731207722348845076221604028082865703802600820870418816883361475095976973671108082529868066224759914480965992098379885929231835227681763316423537604373137085501771336201829770133781687995613765114671598285739079693639338801008251609282011200701836277307503187435003416955357260063093585609223828821051593514537776575365790722761582207593475835193406028749784219349500409638737289127436192883813490613785940951760569273169243032770909957653596024074377041881791367046245064121263706698434885903921169530997939831878706611828607789365932504640016742619324268351201689766677880389182364136383495960692832446071887316737996913031821173918311018573090123923346161010410086803613903466090697769309785612293696987933546948242483911080208309841020407991500914073656223113598339673224078618340008730612597043059106787202605250240343233292187161065345493784239961552821398228339814679688141815388362504018492936026111115977222029856964983996281822777084266075318819756173902425302392212486862988806984233834957058193069637710400944700427523636251429157063875258562223087536951445292101813642891392323928071192461369269910847216814165852969456048735557164053602356304954690503472255952227180616342978397270748945440538177125038934193364370018608543231691637968666073140686562885640360799702987974216913270277127902823822652221126310983879941133382651767834410143201547345352499834964251017615949762675731978250608102747117733974736728945572712650107289773390353539603534471667394254868740862310253957338861301983249580295307462467328706768934042617907645161543386679633943580369282600685073279519527333924247930450328935564602294284472846529336605425732583983096306140867192925185667300079483356536856963538941426935031165634457591020836898424713335917367011169538596764508248691084564967239613350856783484608306136145240391273576337773378894766283968119908092458706458330377836144102616544261779752348075894359900063024089487892780852456237459054665659224995173497530802098891080392244257368882074717037241178877734003597050912910441156227902180634522286563273929048091898668457190923815893882996402433313831938850634263835041592066935964631349961289732812082975902512520185138226489891292322134339365023995107931151280493923191908052953119257123954863094400045622050391420703564294257172861067223398084075616905126888341902)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [152295709712099452993189697942687714122255571532220738475874872250443929825558230765505278522536595968,329669314529127012267078770800868200961,2387034936694494037037598642693,44542568424457712653901311507501578,8564493507033779313977498001656146472070812180,2552298233192628668995632880758474345237738541311115803323743681316731573883602434830648405370327236874034068263668912666,30830976061325863755319076650914337,180789044280418483373714350468254405157,721432291942715123882738577360033342879200418613432879,150108458987316441068817195715570092756902402101327526039449101644033976826358854842281765345513542194,4476666848432088471460024291894,24502874109260193320881697697501752,265862475864968302991017218532130722362,1229688496024096285235750467301950199864555997349567966524843567645174492933466332497188981956857598939713,265862475865002157194043504385235358278,2373971972710146969380657711216042335408711,149014833624924936563728956408829357041891742833798543545420960793921467365741411944667738176669979216,34401264537855543892709526683783766,42837340469862738669863241236419162,149835052646718566035368644743998465053899181370383498209080624771325199740441177915876555618053624415,150928678009110071997554895857557275736575766085830104427293510074530176240040865877488312206565151328,45434994447018386152554990564086374,138791064167,138791326312,138793685609,41944676733798531495709248820712042,41944914447302065171209562179834475,139867361900,139865526894,139865789039,139866051184,139867099761,145237447282,145236660851,145238233716,145238626933,145239806582,145240068727,147921208262533429144444693488452471391549232670434313603023331037624023827159478919058252168490488440,147921208262533430601542705295270546359215158118351937327208075490716490866141723983055981588158452345,146312172155,146312368764,146312434301,146312958590,44218049870799285927118155486925439,140937826944,142011306625,42918232394773811676058716882440834,143087669891,143085310596,143085048453,143086752392,143087014537,143087276682,43242988661935772078342186262139531,144159052428,144159969933,144158790286,147385389711,147384996496,147386045073,147386569362,147385914003,147384341141,148457951894,148461097623,148458738328,148459786905,148460049051,151202084349707947031003446829128903439578986816774132257661986947238953325958542803893521934025069212,44867086978116139380684467528077981,44867007691916920606535985130705566,149531693727,149532218016,149533790881,150606156451,150607008420,150605435557,150606221990,150605959847,153389335074490958955375949056246524804932156247667344694087757553648906325157918727117035111048123048,42269848960903835281478738002481833,43243404621879115461828206064210602,164834981778104946304777385899448242859,42837994143311386508185462827782828,42270086674409139736314939791774381,43243642335384419916664407853503150,164837091148735161986950438671025115823,44542112777886345611356556604084912,43812342201985809133755960339600049,19148456740462739700920832449974962,44217990394058842542234905365320371,44867027501375695995801217406472884,164844069446614031029320726785882722997,162184964378319169525456040610255344310,37192095212952838640311,25963197756440607443559670334100152,26936753373896771997326899487871673,37159692081219635016118158491751098,5031294213900534324130001359547,40242806545342526425211840545428156,4555910727129671834804542804669,32291636424574613711617968346075838,3169281252668908119266956415679,3169281252668872081673844429504,4437086614293784211702045217473,4437010451524426632295009489602,3763492480381300689683561190083,2614616411532981747643557483204,4417277155518394959670354580165,3941850147122770305940413682374,3307908780684068547398021354183,3307908780684086572792720855752,4674761435005335321266384278217,5031297842006212819711761978058,215350837716757361802056456785755214539,3288099321908679299764377227981,4555904681762703998716461060815,4555904683533645479585176228560,3684259481425906158219733635793,4892646137688395506226247963346,4120135278462438790265752261331,4120135278462438794664872776404,4971874301383395579727426818774,4120135273887592216790255014615,4714346501600092891192249684696,4595504256057592763350442840793,4120135278462438794663798772442,4437086614293820240499064181467,4437086614293820249297305211612,4437086614293820249295157203677,3169281252668908119269104423646,3307908780684086572791647113951,3307908780684086572792722690784,4555904683533591429792578015969,4555904683533645479586786841314,4476666848432160529054062220004,41216362206317068411627154429088485,28559851265248772635984480359682790,281816538773338265745710202053815702247,36348613544294680262278551577203432,12332962937225450169641896680100585,41216391921713714539212265485669098,34401264525766285732600836907078379,4605887303120431456248234000791432721606638999029768665488708814472121206388384507744701589197514841052517100,37731153544924645372092684481693349450743629566791315762611330484822834058771413523154731826275841848236247716589,265862475865004575045682733644121641711,281815240302981611722361493741374804728,303082807254490927556011996220332708601,99640556391156837014599531520711254150948549623780150090404602,1484759985137642021791235604475877358354366065877979902,309095864624435810218684685790832441410815803784642445447120074418057477705645516424193644212897298269577868226958079,160188282262896491123952467095744942853,3308021226281116220164237923081,30830976061325863755319075576910603,147921208262533429569559141850041537243555115261591758243459835135889331775028086903442026672850834190,666203901915185218680029437335068649331457309380544853138637879984673125878002937237322852404641458989002982881858322,1227448751281918492962165029960926016121426579871844412784977762059265454772942638824138868944842373829396,37321812696675042628810070742700822,372203474579307724337596985681841820440,3114405128403832712753000328021233302698056496500839650073,18912333322331181515754800965945748105815397147,163707363415856724000925370810305104239307542401822,212690516020836410021178806148493480735,36348613544294680244246560344675104,19983809010724697684683687476414479662195315491,36348613544294975356125141701792549,149835119494092657761823698381562842840196462427300401114348300012338667380463417254069496808525108006,329669314529127012119036443856387707689,25962752094399687247816819930993450,233962301564954213651421260552936100651,233962301564954213651421258353375974188,3961659608259324773984574411565,1229688496024096288718288028280087827324176669606932206425287027143632727012802133127014072279010912604974,1256565432930229939244977335646909158661636415573748000844086896355198229466964064471584602198270197994288,37240900967143111301280301044536113,233962301564951795799818060091068781362,122967302024486634758480929083760579388,4605853704214200625944957570733276024534721398505649208250254702900852670730050879596294354801675740339344194,37731208595615584674505730623084475354240092215249683498957588973784469957594016136466416297125437084475391578947,233962301564954213651349218352329397060,25962752021863695313050305719440200,10397647102363246619095309362089103451854060019668115526473,334986226631124637632339372797094269770,153389335074490958955375949056246524804933562416550751702762012151296320312741928144457175623769625420,5538277075185609599332761638157410399042745153016603444897011249899946882839669561271920057972032549905786712747019440973,28559851265248772599960081387230031,334986226631124635565961729976810869584,26286993318060046824709804441834321,204715715834672574343773432228915319634,265862475865002153651944363268621472596,43486476661956663344217073532375893,32453885830526723783090145503744855,41216391921715633288841700593537881,281816538684205374434173162794622653275,34238985495089327422093531833013084,37159860451945310204367207345001310,1377018815630430556330556092219878704823060078260228959,281815159004971260741442338887001477986,233962301564951795799709984695933473636,2308629786381926529147720057935600102413157,303084186616800300898129499820508058471,372204042546194121397460360335843201897,25962752021863400093087530986476394,40891843652660117640549271938536300,281815159173344405303593612030386639727,11106990825104865483444385115864851153760818034,5031294214637899650934769095540,1644359384108484352579628945579573525255029,3186981887146068075682766945537584657624863862394509391350243267488091226321228666,562238001002787440734764984961373156692787390943351487687894918196776072988319232214917306119932797358972,4642603436764907539172702045813975284024642842553264913043292653984936339452746045739936457079447080346424190,7405832655303098032860191661111268814701209764465127920511,233962301257902770619444682618173395840,38182514079275647787306272601918990064063524249533827571898745604335740468906463338931741805814544690626447905666,2373973971095984761285114265297955621311363,1229688496024096288718288028280087827324176668200836882804239915554236280256117763958410431616363004007300,36348613616830967308897256181633926,127618220568158819197781288272410481544,233962301564917944548577176378059789193,309095864624435809945178175985855861126283694219589919089426515292445366209950978717297722457141960747433098372813707,4555925234239507208155616023437,297767842154857183824535649307485180814,36348613544294532688325962169226128,19983776343620637429534239497645663155725276052,34401432955729326045929113350574998,36348613611995264138558121526694807,18912295173485755109924438825709971994774868888,337644682622688423272516633379289797529,36348613611995263976402144514282397,22068687851214777970012093631697822,5716005690453829319751669583890992020991286702870328944601574228399008,88431287059663199561875624992787363496949429113761,334986226631124633057204498568648070050,200727545010089187232423986059018802083,25962128096456232452716146101064612,30830530399283615051696364278158246,41964343434077515671559410883274785456876090745899158254309677809013167016,281704658706648739317814186,1034939117892725394408033194046678760518766386605314437486073921166588644325363092152047997908,3049094187148236516265884678856758157972437,253903155380974455616898176337311634390,30830520495764334128664042811560919,11196106664371419750033267722820524298373698529,5716005690454001102929915392217054021620731186371920858858255186170851,91718371990059479408533679971036099179711185032166,103118198261144324741400431795583335024005282967325506460689974512986713624604494236960372568960176410554590507221212714138599250714657127112980148884479]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10180001258475019375347605893056800522623837360321072408650072006874802033272153915159279703815534668225997202256199800061456547001509933359673053240691279357677464687286536771632932954408443376951701861180849008373751698458697468461008080016127344073057821316100398336765257363311228143070935588712855200668754135458658736237421949240521538521864626128586729354753818183546618224872469437718951518625778630537890554729864997720800812246008204889557625095975309867303132579922188795823146278392135584656659634679986546937169626863810714666153404854676514456641115159542119158046576032748838899345655588865366462706954617810077891890722633069554414438843318326770754500015147021229932467538266843564746009280052207308661463451413121632086311906186482632795529679043340642327579984203276789645306864754711952403349984533260363344058511402602651567872964771935365295822430712841720306651716798246706310348393938259156283388958382277988128000279650218903606226970967356038163308761524076486007180863293857234200894743126689806112157473706609250384626595024480264836602829511267803371787897008260372540487062616017300209239548630402021843600713126978688280183615831597839836079200865782485586035034442793304239471184782316655128149681288295162337418524945367921465250204579816017845044772286860636195609331747858989972064728507458997980457284932024930669572362182827586621205779050300676152451712367297450748418926943204473111050959633899257174865132891658065294612804734571173969186856598512155794965936644259416971505053092850525981829381467289982089361664405509934324691754878848432583274205787607254432371480422731088546564021047810231344876232172687115913330510883806734323784373866230992681655093988476957282505261407419510441721417582086462653041065193892465118337922536874336264061624965545597395804033985995071766890933852613760760795539573838384227725928721534883706255306081351209704917394128236247732309856649067574557429047573410144438804511892056412092176380890123613183025819447089378611773638083920305028072930902689348394653644050783177716734066213635941233902562575737918957120410614280050790480441508768738697520377413833864644850149717804515492388042654688783558349796409744276574569209101213563971437268805748535354077857733888206534272595436673872213360903988323029741295070649193823432668561561132824380264015558681024991282484858559607214956878531621870159111891098218318678938626326273033967228068695262369269014010389719174859362855061986898678701326762932877862969318114029628118861113333224445321414017342316715795069905361025473018838378547870641515982281187151477174833044039774354792910689900416050574182536978031926939654063509422023264708198760735610324977414583576539326969399259675990419277903325172848967113547927838431017901153931104285715481696377177194856145897523734835586329520319027771313071230546961354307524883064075644919994872329706111263211790498271912259153441516225758711950267938332138626130685174884469545672975576144957393504741636331383971108369510544249357291179972521206682053379676554906944604080879478123324539973241340127834928113390290595972854603334431158845736084435708881320664762918872311925242525678663176853011595659679254236290137041153808965317812858039753811814494070704433524222883132181431528131551632640550289751312495575274206380630857458711953697341842677529027945418493051804481623879431460624592571817183351831390042711152609727563090441713745100965233104283475920753489019729190209583291681901474497742615853265566352718861836471294900008227375897205526098933419875915124289847697806620212114454690792773505420151850730435894775700889599968938794717223939781807457882867777750556659795548684803141348986737714797135323188112766613763363208871527468768111264493804739170634396486473754714878803030283326569904791550045736219143969281289393600538884069390522823008243353009213106042772208058650477129732293145065975807457444941148785665381997172325172849228542688448937125797870188111798911373102356979051122536623171038946305918826)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [334985983202585639082281626363433325796,1034939117892725394408033194046675948279097245039019226660686191630013264187858028029605418237,329669071219445975590522201567422584063,334985658634503496390561780943600489728,11330096293040006539402480719477573655202960641,88431287059663199562113333663126607758584455468290,44867176101329992963947236874851588,19148842992262549350840910433326342,19797969284462789248712895581132039,52093929536524157818123,147926214579928089432466954783009169456707962599198346249626638101460221289156893292701335362694386956,2337505251030925999026462627087,28559851264039846780347651235779857,289791500574969112473386972039515608338,350926333052773525428326032909598528788,2814900155290158316873581431276759979201813,343615741612568149783125404800753407254,3971604240612295381216374363416,615378959296248039395661083,180786690877151461277913056608269047070,269408099157023010857464874322448136472502234062624033,337644682622696886934710375181049500962,25962128096455789640779783964759332,303083537579696609788990885333387449637,269415772397458143863466829732639541073837354066744615,334986226591504509679803576414528869672,329669314647975300667573350337057658153,676054403464283839576824806371051605736987417071199688654324790966217110800821368066832495201133917909649001097041197,82526172297890858793633035771805618726702553552341994809839910181734293390789394906007924901632406638973579007282,36348583901434321181318742463747380,676054403464283838483099225883581939504264068521437612856774662317400863975088451963480141493842651634904364988077366,2700651024622628291532537856485110651983159,99641144941283182781436525159094406675743982291108230281303359,303083537579696611560004540344373089600,25962752096817538850997489246410050,329668097554835392536229035534836045124,10794834846150292915268020629002363708123714885,281816538773349146078086733716388058438,34400957516636542958292661924271431,329669314529127012710359081528814212424,2700646372324623240917706738804126041773386,2955855452891219284331082890553847976019717798093001929854067490832220916780924123941636374637224370890320991879604549450559450617167,354244615769565360657607717522465985873,42090544034732784271695184523831158357659752407333880150077187084401466627343567739122710315466299267415724365138,36348613544293647100473243922863444,372203474579310141894088338353777874262,4437078158896686718790319641947,30830530399283615249872344632399196,37322139546697403061859105378800990,281816538377193826839723596556755277155,329668746621658105445370254809787536741,99640555960142467707419937048280584291007287312212905751221609,329669314529129430709572300759698511210,32453885800303577860326058170488174,350936555684355638941192705867319154032,329669314647975301553575556216891381105,281815159173344405303521543444453660018,334986226631124637632339366196803278195,36348613611995264102518327780742516,4437086614293820233901189404023,180789044280397931634582743388680099193,24502874167286566609022247913330043,2744202515533941793456828929065437424784765,212690516020836410021178788556307436926,22717804256813466701143979221194111,25962752096817538760938691644265857,4555904683533627465186666747267,3049095516376232303599166139747339716334981,1341088528850547207576482719799430839476078809672062344,1227448751281918492962165029968163021698758842085817599348020756300094828814545174076604967945336944432522,1377018815095212671564847581162046186099149934054970763,37322020685109933053746711951349135,30830520495764333570149508827223440,2308629782568744379888528384419723834824081,38032207387575934365326656112979146444106015966437134605611596134676235755295302177675528748281917085341884454290,281816538684202956582497904731738084755,281811994919364948582176132473665361301,212686864563100137711684613937781183894,42090544034732784271695184523831158357659752407333880150077187084036091218010842820917700527069977433362084763032,346274602856122751956330644648507905437,180786691055417244786286724494137726372,251163473878495780645111615085676700720155611409852960725880735620637942726478835082171828,41468604950067456087481,2703702151933648721566110946746,1393964077189935845060658458560530871621054,573443287300314475254282683042059730748432911130940244692949976675162032296177125828831868602070912308675,34401432955729326045929121403639238,1780494285231147301982284410369262422307170199426200395198765239122146044337249926139548374473,568963797081644032677274092558451234828745066773776708358294647421021119043044629731166205292412821149133,42062218130064143616506399659072566820398759252297502742904069246626506867714599112324256475600987612615128547181139096344017,48253119771931322661836075887608946395259386229369601048217408542485520476907801235541903259973148386864268416470,14185311615378388213017994530669795116446224658742401349483658383255254424105089195396924023346648,674797388320658709837486587563290821002062697269272692398218799003416503337003880909446604777259193203268165130360286,25962752021862366931282220647486944,20991079307324637994295026981704829089147736484345110339365850959575442057680105193244255302191898068769383279850523690374645,1128953850250256151241601969921858972467117973431759687869133298525164611104071678844948021901566919087615]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 24412653660845753419633778925101520149508180331806690823036207663468064703783161334807510593155754275452190250227385266362018885923771766675206448062003346455362206567638780625714061246594902491736590458699348900443586705587235538966083105913947209424571442489156358576439424848551433474891314343065905570781607830119527385393478261066995446039979520351760670196604825201810525407157622103186007984591214403490302097832583598555716499563421220589298213706956524972164756023957086204727923012298316469778084023280995979753733539381335739435667357262774913028858992851944924381009106134302534151366137931620692338882902162114410115534049660156263664384223269220224685749311246448040508364056276524291880645968282219830425558159254870002804862056485309423107871054507643873501964555753451705573019821516574380771751276346985856221513576703829358816966188736025070918516481019133647094471162102721352900976067589511467818396262256258554599190369598674630471287122208919003879817961348067391907173343271660922009705801812463076039474545610114896743236765912574714753641877300132874508330891331619654497101731091952874969196341495888297182333533218917049015031471915426221420114899971691610218923865907785764468458729688098223272664923918710597801008651693038077883831031987826698267917957378936869475370210263308375694350277868307509341653049564315331617137407297622266820403585167285574014449197157763248833838823624043418888000554372050575024953691718147757785195504362868796438169542687241700819802194224937152637846765571732395040073311816687010614837124900184387965056184038482947478210876265808060304377352341821580706106900396269035355366803279367767738697929498293686004608204195374930071382049571736614511869208171683388007880258027252277823077884156214469470054403270559641582418441665975625157425322041777578599991242594164418430834777559670461383552073406630037350654894715827849089519266348355333095587649441504506709186095562554799884102683810252171623176640747864370971258270002228703403360661570424474870174155868363131935822231662085711857288590369837184768411853115798877619893709908342002544696942095368442503886989435392499455505393102705958923355373813414769960163536055054982337087575849403858179733690355627832233952400180907870208166733269897310097049837629010533249606913788909488858520193092469554758125556119648443897073024943634083843867086246581712964217564071680425247157470349132478102083307357162845179655608041167082569445443007855260629393892464837187244861701916173789260941725997583652580918159528165884054691617539427614631255471897112166524879878881611318890628850434538391713585041443137336130243589476543362245643045860956518454272325930484006079050371558252767398636775808599696639451319268532362564716491628234909674968199530212994805000906436386919119150367803965054987420265618522228115794014267922097077469920267388194585227574271371204174178838237148918464663761366485832268264101681361220939460469105791463277769322699454948444222294631845408176910213508439692598497118265222394642562851073358290232875051096909456966362339510997818351298199671542296060649017317758755868015110896297113001162266255764824261036)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4437082995780556760637812774427,344805736732530968753726951619224849265948691720879146189432316595419007175952054985825825645146526357084292549547549,42090544034732784271695184523831158357659752407333880150077187084036358865075484107586020398894479825783708816926,204715715834672573900997489475398571551,233962301564954213651421278145392121376,40891804028902583452531050313160228,22068687851210498055109441380161061,233962301555048275485498989095393695270,1137511577891686624730932940520992638815472457087587879,334985658654325046490164494525854914089,2700651025271695116663889076865795320354347,233962301564951795799818071074105234989,1484768762309598666152902183735459308652965177974855217,334986226591490000208748882253810767411,281815159173355286373839906644562286132,233962301564954213651331188547771995702,334985658654323837564344945868183180855,40242836246231619959596413208761913,233962301555048275485498986883753481786,329669071140206928168818579449109288507,28559851261621995177147189905331773,4605853704214434249523032773644207696623978218602455537428140928323099860689869814838224099887187725614421566,2901971893439053865579837921443282954589759,233962301564954213651349200745378911808,252563623901301424001135972225541379649,40891873363221060489669272447751747,3169243775968373949579543352914,112497825749077833014159028712106342599877551807005324033398355,309096616359899135578258682890061420311875077944080464492005175285029298835743617254131179638762998957019328558503509,281815889647099267244372945263656179286,40242806545342525758679089252144729,25962722349988821341376621411341914,40242766921589419978316412020594268,37731428787162574489585532933026111309794968360267378741903655185400303388736880319960882145128764746322289989213,265862475835275876673440246468148991583,3169280052597579674625787074149,334985658634503496242735626774791329395,281815159173344404860799685675424421492,25962762000337853134059480454010515,28559851265248772599962280142050965,42269383506330724808859309045880474,1236407730250629709804394762027921544078789933392558829196902722929256229331277566260960096279543685420700,180786691055414826935007816193742739101,679723090052084374308635034337293851540271025564408906451392812262688849537301671419026648169155331906715869165754016,5397724465529006885500142130849,26936109651121710621469832621758124,233962301564954213651421278147269629613,4536115777825355249546074101430,37159692092101738334143883918808760,484814970777868088527394489,32291636405231357677767748917237434,26286993318060046896774012997834427,36672854840491326993900825301063357,4437086614293658086721343985343,40242806535670677038394628600501953,36672854840491326993900826643240643,42090544034732784271695184523831158357659752407333880150077187084401466627343567739122710315466299271816455231172,42090544034732784271695184523831158357659752407333880150077187084401466627343567739122710315466263238618705401541,42090544034732784271695184523831158357659752407333880150077187084401466627343567739122704270099295402524449806022,42090544034732784271695184523831158357659752407333880150077187081112775645796659652975947976959298273334744159943,42090544034732784271695184523831158357659752407333880150077187084401466627341573897129032941656943556825303848648,32453915507237153225034192329905865,5278687557543279717963870377674,5159845313771883211573554452171,5229169955971864506967905408716,5159816296010221388152397010638,34400957528725801118401359754041042,281816538684205374286563181407927277267,42090544034732784271695184523831158357659752407333880150077187083305340399345391199556581281498472531956108203732,265862475855098636879760462186579236565,20121338862908348230984206725355222,20121338831472439782021949282227927,20122567071119876834633877781485272,181245115373247317113187936372128560773595741296345,4605860424269480551087125320200741620390541891991685191377792324599282617662236332231391435614978556215531226,22068687872975737888951016173573851,37731428787162574456198507810773420528644471070405069667460454319549121438768392345894511919705210362862650889948,163707095806951563424863613256323665909027014186718,12163153803728328577565910284213934884717501319787528328928,82974010016123580848222050090001690861849490425347820401035893046218625908165900226446784136346468302847589062371,12163153856342387330883067098790028765519683717097245382372,81323718495506008139652030924690989820340505447785191914907859502861794784026037439672172129108298327410325165797,82522998053245163260060010267379857083797122906060018752411928582457505040349278951845650460395821939909009184486,690804152284085638882451699709949356631854461282605207727645984940804484692090886258240388041717734390396206870271720,904032306555553959089378864881746533872071292051986154,217345493802630285886509315918519159905801375160195429306600533660417273760922933752076013,211377614965712846180644728940757309824595901350627256697314965937699359796772533245679342,330041766593454182076880623,44867176101329992963947234995574512,68632568481776126877250008166973057292093797729514651462261572151787165621044842783683459686747707121,10794834846150292915268020629002363706244437747,82526172297886210885842871870859117148856297977892913972623742330409551391694422850282543058399214073706168030964,626775892526867145545675755990951964508823184639097073797664264742984945990717987025572757028871489895123367728617205,360820050377071305521040860003414215306300200406382986378770429723933517274383434009281149338618556777996145230088732355598587638,93547390322096707914864612175154742588262936221434,233962301257901561250759077438902245116,42269383506331905562609613042521853,212690516010896621932307325074059073278,43242939167307185580800907216590592,25962752096817538832985289760184066,2373971973440353332822661933343361325963011,388070205934956382462777094,25962128096456084878763556424652551,27098557094836009810795287969994508,666203901915185218680029465858546036104871704001009572399141589190503800096766591489654215650479186108977284881946384,568964344695332614483096797186880246962442342000251557653579185932631138664813896112985882120201879787284,281815159450642974103518793608595773205,43242770778445114142980012639426326,3495972896744041673226151106327,10397712945570617615945725303490012755056937134997428770584,1269252068551100783196012873192609561510283487569254169,568963797081644052572146529110279193679074997419430740338276490348638339738711867828058983543894603568933,69453588510942875082675060126764174607798312026790355184325953403334384485195310651920315463378245417,329669071219445976476470443409854175024,568963797081644056551825290211548682536309293653274339423329692322851205359065403858379117407634288908082,568964344695332614483096841651042514091861384651509800989735801588305250270790487264698141158843661522739,568964344695332614483096500755511971509017342763296154657888027252168836991246030761119181157691746785076,69453588567986350900775357838801792858720647512655772771694074083424058983336800665422483387060426549,69453655358321942955905154408599024425411792068201464290411859941197112414790857305706405728293590838,568963797548903444366744706421148181216754152518538624100077822661025605060827263873021141249883694536503,568963797548903444366744913924192143307675602283645946469938950309761509421919652158703383116584281282360,568963797081644050582853405610863507719570583501212219790695169947627640019747966070880259652821702514489,568963797081644050582853583471132625057546004832147379936451887159247469976855960255420995493761101436730,69145754588287343057173501779079603630794642866646383304951000753605406197016127709336835104650037631033630889787,4714346501600092891179362195260,4595504256057592754539315238717,69453588510942875082675060126764120674740941266941117513056025903614233171044578645706714349368874814,566442021587270072847397496684353090471498924830510412493655363873873869500367039585967795648095082592740955301975871,566442021587270072847397496687337394140374937007643503381643818324271601856433448166770814224280865619369631531767616,36672854840491326939714692990801729,568963797081644046604024680721042154342627919533604704651209803083773694849819881543999317558543863879490,74556796699002082970295297766557902410523095756612801106916523347998042034486187996285153012974206869063971477315,492563259969041623048084994019840973919250567006816001098370622107419520955305041834352347438611481229366188134471492,69145754588291170846082563133166603110006693373413108260457331020536716761247785463554807515423436983237011937093,69145754592773394393844150319126244896045424922896857532127011640049651962713002287125009488284880602338842220358,4599945386498047025108113586667706170353020744581735224392716111832944861417361872686207127032839442492587083708131022663,60127351070435823462000471511990920535494819664562035743810523071420660364422066498706360621689273381161202194248,76360477407054610804178405997418185543681828578886132565436856491718851484637648675726425398022445208680559384393,2562387610756998405079250584831727181714627491188523140477762600569788577897263055114777281681134801754397227432796067658,610769278558225063692659079303644036434177039069385614953538245036882616974464618310373306241941594899087452543227723,4660951428153585313262494194647341067061609015724986931925267536161626550677192240377283267793395868946765644,4599945386497900241196690222103187780289910376468345695275106344911534968374390713864541509021133714901253118568169576269,566442021623999646874371303862197240972459092457836322237961455118988898667334771686773570454508297808651867570411342,492563259969010265799873492690322711961585182560656035164002141321687734245347066851405923193307112643938784334944079,38015338324652964857262664712102503686455735277277730596852706708462873529001516341693850468237323055090958835811875270268752,566442021587281271571108385710876736825423830385777564844202294143512760755557198120721520708015091319039060525291345,45284896249742786430273754320695988604362056605955241507440549949149691825940929475818922484800202615341876428268789653673810,671103600546442908255013696947375503805977498306685029250142916718367165900694978209174078287998574100040535322498899,4287251065624110573452829154729414727254779561111142046749502342066947243856085092138561810442112424437467991474194978644,36673023200336669751432079271696213,2069082299643335183399969983785124686075734,6459061066425123020728748915263235275855347665353160379694780604986973384642042707361960268193879753463273303,561516770812711803966893889158207896481248970962935781439351726533463445374789390814810291217841533171159229463107416,337644682622688423272246417401647568729,45617381099067887196261946242630955040754453756577046885476027709671599858980072757574270992246072387513395888901507571095386,91606552225009345487991933416628990938439544580144124529842013,281815159004974887521045105129060308832,2902234423838251931440130062349815307671397,5538028350021403112515851392301127567611794995508369391883514708694188747378857335333431295533890996635111309627688589158,676028851320972059632882143092523565640287627217682032180917791144743673555176130002297642867059451924861252016379751,26936278024267008336379222115620713,36997412991305459100454209546622827,9809162813379557668365207738423880430771185112591521814380,33752148201164298551842643976755055,1211770538086673854039182017215967541022511503835286301385944537446150481053180209287250874016356381071216,329668097535028352202810854116779628402,610769579226742023794714765271553655286752896814536998819265088437517745850419827405484713394714957059696104831031156,36997412993723310739679069849524086,303082807244587407241656753489784870775,4599945386497735098096794706637761647348563567273840468439685100493868480151858120971050265355472006122229105277920188280,2510136091185794254192032651913782892795786,102284433291,33752148195119669453769498103224204,13484440869216839725624614834640288116794902861864178040645200684177855677989638193259327407626125,334986226591489999765774803113902610329,102284040090,4599945386498047025108113586667702687390500939937791308200503324902210255866607846723658974940164881450735984767880239003,1878272012945142552690295675744198222402483663750245793891851391100242655652216184379329845155,610769579226742023794714765271555597977880823725992927053223443264893596819675639984342155132278243793187003202377636,233962301555014423791446169010584721318,94766929831,1921986594551649649267268345641602916652970,5003424393025470658927397149353192320465607927044382045533008136984286504252211607482060150039797509153849555145558431659,1878273505521935810869878999077954315362046522197913025238213472599616271789330199773785987058,74556796699004270321124101234145735886001274746951101077509749768100531500745689862289287456288224120092349274101,126048701035075163455099961172214843368252955882174966195768446395614958106003585169880573530974820343,38095912586684704150228233365554500624224275905307545345746449965070226705106558612695604106352671443408069258255372044572671]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 142120133409268699990662916327065997920563933614448957802684249543910380975217734909991794800912334219627875974912163642553653443216728224193673668586058286655655517590818600229185287664702531224110763111365267487328276377999376136521222336839952512727151891134768195529047317551645510203553633915692323709706770735094324866567202454721728167493910324337072588481176119947126300107751191613373829653686576067485389867338325048645849559433951306735201175064203490517750662807124749018817721420018802360230021786810414344791468363500614132224799527202490918011245081743760565349749729298603225852576049510716149325284049705178830668390426988444243765684140315111291607726965097708479988823058361238581070640461184847865668563687135690418252308805574231945677598802174597238815451873972823505854592906139010001973579864952953524216852131187570163912641597134733674210719273730233970616983384227742266729636546112445649794705721573899724231381600237423105100149567485449731427428829039317075662171691867901877229180083310067245228443419212401615278528023481291990697627181942507548961283732754807254687048878921421920635914832380383302152432515664388602490222000801291302682657917132738881827244987271888896323001386234916127858096844120202372216651460802549740296271307359461303083506273800159421927301470217662261907168870096854467665360919655954363946007282848210551426407391767637429552451599748580808893104244694622552611402834615682553055560910520917033230271131675373945535958200121005310067750540573113628787356299906269067071479633032425999694119318942319350977614298499487190360933327945432718206332325782190832064945923755901608089274038557570890334100961462402207154405501351430124247664240893456288018628667462613296159998263563515455540904912491368931388083518620453371455387589556111103142793493824679613316555151201067722153060092921028207746658911112188045364479973394672401513021885258307837188317438259357035927974079820352273609046841122426241351857429065705741814138006626634204991102852033896777796898503628243813968433348637419413682678852001251103771027088069622208016972639726853930043435389890243183807391380874910349045741354922438917886669607766103087813630305282267281105492884330870163602675776265838078022344893620075317567439331346856487296796376568220312041468270543390971014591312275973923289665025474670262028102280060435654747847228213000131122586682769410302129330296450431467919597384357309949391312610105183870370374045750276280190796208672056906232680101172074841408204586586846662735002235996166054612574377238137762843040103161457935700242997434991404636515908551950260509728152837482936045201781328069775982375583769324803591726380651898065630430656549777208750975052427106333924949070504011253902641995227252968288163649598959828748533714297495870363583335195759086631576110987990256929248532576514840699765671196256481602497921991676312049361322636350897774125165500454371922305740715383938920153142900500329650610607816158945781965172413232757207009725606042323629993665762847170598554158642043349698867514224750439620682950225388377551277107314749055797108125068341813153713212308817532142184259958882015382928903601590833322387839559559132254270483900331561252767915829626783534232940495900055887202138706367812861733044649621238963060950863446321147841605074722104842670109966800631913995616914555964408342716449305313555097570508412608054117235676906035193911736651517819051467174807425926601216881761452749222615777472587063787237639859532925990068508709524040055127566559475519192499541729106306019338138002875101241874289437834558314575326586946138241015749395777352574327858196552302642300488110159261716071298684920992120096313200079785609974515676)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [43243335332299306240429378744227842,957920064176400335404101915359113413365235518308096052,40891873363220765341770689896257636,329668746621656901094343174866144335973,25962742118342052648240021454493799,1529966020113867289562653694375424157653097,301056916859746096622606445,73348596419527750457458,156867321842132405853503949265734342772,8029210258143395572575752797456063657709017208,4660951425692828107193009601521544854548626785446311328354551697172497642055133765536592202447013773465196665,38182514099434170886295244788642023477672817569616641898646187841619035094637046887718234124420256145677941315706,4660951429520617016254363688521024066599133552171266834684818628483061873712887983509002975846365976846243964,4660955911744164777841549648162810105330683035920538504365438141418263338929711553710975837289985078676527229,38182550829008197860102422632792524437840444895526386204737432956648202062369147693493040537635472056590209751166,4620119213670417527534500218168896322466006831560487985400980184540532913613956745470867953694176354464144373032167774335,38182514110632894597184271312288377402578372836768992445576457480510290284795581641443294044428982443783164631168,88431287059663199562053905286800548102070016776321,38182514079275647620440430580017396666885491875108160165190445051479007151559054033967207722929050996504774416519,40288013329350044784778,13069553010992042246355860416995210182237063697913593567374,2308629783948037376709519607059730924837011,1256565433097116160081015994642086037996838826308608415039108081237634099117570090054611402068620908533921,315254232103636854335303698882944262579956736682656046972262548517738243256220916950147887154129088885359408547207331,38182514108393149854982022171416808418664930352190251519865808230855712570871192358600490038211817053085080066215,10293784027931575583383683028041268056740923718702403476351173468563805117113738299358842045542858192698054837,7798468738473829257928646856770178727577777972395387318713205044599075500412075946944232472832070435207223481,44715231907040337172666,610769579226742023794714765271555173019060649347758663420931325620132768793179597328821881298313613407874614563018939,16855295410279525993880181307768707301651110312415957985124422888949393291519974643124447509321917,252563623901301424001135972223662069950,122767824947900645568674607555676714677192125522332951892301951142635649851410209750203668093118552255,11330145295695090796410666288185233365271648451,18824324433768419273541641257097412,2308629783948037367038113050142697527187653,42269215117471162128203851665414344,19982861648664453842582414966661665313443289291,81323718495510656047442198306900086982953259710123792869913334718394521567282958199349844517332886164930606242003,289791500822561956476607513468725762265,3179183572912907672899575453922,26043871829302538359198280382486756,47371563053654512605413,212690516020836410021160769756261554407,4599945386497735098096794740041077587281466409903812866979959194530489611570190697267596054878582031372691572999967578344,2528846719794413084722826912099681778653626850279893823689452006793806504605328753940775027116137374440531225404582569099889261779184,281815158995067740428888890052562917618,388068877769407265973049590,304683694895006758135666936,34401432907372293261343948778248442,304683694895105715256170747,14273849061219896363005104027138341577801341184,1742413216373330788728028773611039539894534,206045106594894857620568724282310170889,167497332061711025497335213353482361099,2824648595312893696041742282896243769004365776727305521483239048708910876095844344906161744976814023366547174033358690573,115709614350,2308629781919707270153823796044928323426575,774433390934543376036474321075061966092976912146496607394311964348793466183206254476986939404358386922812083608212583480938025200631480953444627,223313372639547725592373902896281009987006848969763601915886101383135187725073334258473239,180786690877116401986188172019386980634,290170532924128617082427675,172477532835062244841273566764274415806097544976669,426754503997075399563647262,253903155390880393044806541060623800608,42269452840646544884311788559407393,434691563368055874456738511847677468258786846931628446400689360923854559967180067357890877708389889977960724441438504,76360514105272758266931186606619396929717999066349361326345238782481544968515887483404499434901477453191408884009,610769278594943439816141023325152216947486242824219903863486857786440145699686742966450173155211523133209106031155500,34887487749443295939819124416780589,3307929332865723853856846682414,35038518644114865269169313283548048083568652512705515304591630513095310549652749172199911026856936209955137410318278647191857,233962301564917944548577174166419577138,5476950207681667727348360911158,138253748573827632040485981406441773367,25963197755236404044468907309570360,74556833401701907201503267245062679825670020839422011124908842755133070332669168833498113835285244284687404341562,788459602835098024991302357820219149884684348399464829301473447905552855919982826716573787422723925973308,281815159173333524528423154010167712061,10073608160796662229692442964273441925112504439355276576104343493242008143629065550085069705091049662655338814,11285532918921149828782881312629330283253471551,10073608160796528718269044222092267710424453479742248488472364939982660521009243757784120264444286126788811073,84326678745615922715143029749749677323224421543286768521392105446548142676220288348844011880341121034325730629955,2069082299643335183399969785582756052769092,138856393785606277432975212465941412166211096680775,81323718495506008139652034406560795422957971679810737412110198104920615301112591544868913270657363022337405983048,81323718495510656047442198306900079573164174219053818538116942482748793238107611353554062898605772033552130611529,81323718495506008139652034406560862119201041036183243575733238209245034529084878499793967823530523757886675458378,12163225700840544483585937144381714395999400986186765048139,904032306510794566375628012143119733152962260133747020,21156323102296779351057905766360034592406134455226986212120755120077996943196533359280766405747597975544084784719566343346509,2060145019191591904061881325903,5278679097571677947133996210512,9339688606960581921721633612915473218960639119058584942257939894774408520482769163253722354983829708447258961,612000591251862388160306009530379979767286776753460996178997526018902405635744625575199790928784061528349693179959634,523346077309954652229998569068156903208846851037273330044984314622389354794322918793285244884212520453977873206843731,5457581792498805805367070351036200519957653277938619640608561759269291365061785676712520628099284868991716717773562419540,14604483842678171126063670352779607,204715715834671364975213941032007899481,1005761321904267044273596468530629699127342136299551187592488184403957788495031443674140406114715326060893,4446975634582358083198315796831,522114313347518443003379805231475130028548327204769347040223665077641238207252534438098070158903794000917400442214752,612000139983043348706925488531054492127741761483545242174551854175089670469288283503602900051636068888461525917997414,85178064450114499509827381686190224109552315240145301561153895,18824324424095979590810715439765866,82528319012590777459266316200475005430593976086054164860667189569823191709755576844627735248069236411481641294187,1023631979910624522183041997454826422694018501734696650097812072003824185556382549501554617807351494842735,364891909048585995331683781792820894064,676028400052184377426912283117382799239289980562498601265026421342251315264006869652844156790225370341082739935123825,36541956938209240966662420811063165305217582471538,200727545178449032575235703445299698035,22068044119972070678404813124016501,233962301564951795799691959301502409079,26936278010966315509361283783072120,1154365408520103930076637037180977742354810,4605860424269480551087125320200741620390541891992689625735168808938383278904159296477755564085396621488134523,16588297030789412055712393950016176492713426466040941715763530151048972107507965670629416227674492,4605880581972160151325020337181266736389044986801160303223606424501191291789076953679899863512418000679573885,4605853704214434249531487268663178593110857760537753731249734335679303307275922366486046669404578134267894144,28559851265248772635991076624144770,289791500624491549748170768529975024003,4660955911744164777844533587581268825183615321181896642800010667548201512447601812658655466104160962186680712,167494411364963138822931796716463626633,4599945386497735098096794740032932926338833541165511647966677956046310181752218382540359739694909037130513636094912862602,11196291815866810011968004041531986138970036619,3288099321908715335158465960333,38182514110632894597155746839040992743793459904004769762966242943774443381581225274064552587733185774539946170767,233962301564954213651331181950702229905,40242806535669791162333526314457490,329669314647975300667681436734557002182,561516770812711803966893889158207775064443206854868863782523565954386159619084593072244757824188715191860174275058139,25962742118342347886217193354467805,212690516020836410021160787351937489374,69453588510942875143413118449416707643290532309386875089499513462629904706024470973773389350526097897,27098388731364184778277170989963754,159521396179518125625977874556696435179,289791906777763158809924318839562705389,5885453410595380293771028570096277827061375646686423587327]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 188055916295153197456205947933046054807771126268783935465509513099537062311749302517199057461530547416923112868649519838902874448821284490362588023799922640037722995473501003839089897042148504482732211588463080482031266915461164804861815550815822356893066750330808935937929476966801750109097184830195959506637505263513622291335713105385855998099196836464679034935910112217229132618289035976745476476151485284630696954651757353995565905666848742874506849963110867067156764612569079381502859618631063912845057942793194053287200504273846617394676621333747805989490238744154900951662564241837064706864428188055528202786518995485811683174025921364124738176868131458390409481122327124279544044374142778053066027832114488953769952340939382967299208459905023171517247683430778137689840485103933464094871419267513492466049158697549270887854739369154681151575318326240502037501174454517478832315445079115203876377196010978653284667849309150261087191778885179327689855033736703481946255616877252830525597624366661472294404503731175317941185183340247449204555291042343829181634436749251918248179333216727950023161645787354384679470219502163918265202298008270490737938490537018120035282426102146205096970285585059284683646709346592780557349795908025946670105872401299503298784571662886785800214285079529345808216817955430884607251103235142124585464593888161040516318154450798230989493989068859225959844272962821495946031071536643906227328961045288894196689676849162221469040784322782728098209120878707296928521771971782041415157801881831228817030735398805747593581847954474169855331389165249767802417408094167410820672690047097147842895843501525644160505438759914487579541988658894669597709195207198370292901057790402420818395053622843273762812243283729173350614604355613956222125492379437998771390861960757572438110509023245961998816613379294875951038180883093341101212904960244513693489348222227490668855114121476865995331227329544525602147489498178507891006575742061642622674296448778232254873505529331052189698761956654789334525123247144691747851186495033926080428782144035243957331959060487435183078301976673089707817331361002775504742203966436770735419107397085956330508641511660885632232388559051054994238005555708168762069502100879601654219118459279053684528628495044320083791732113916554720630490797585597588482683392760056910020615166009110967243315829465965818266027088646693452469902268391685877691874819935912516729843207073134516134378555980646615311627659475828540600891303622472542531971798493972693435244583459183235883047573447888905489281150516270072785231599285089639995092831003881592176236703903764692896099407790736036575396488373167045006940824472499450534852448469016725919179584191830456623571069859033649475874825895141572392027966793295753791618153362199732936439578218921991262222003145732705196916551733390207878185425713398233509754837425168588467441234714884421311973834930691974153915801156807682579018930824603028585282905275842491233866912145051432512311209915666205677756304914829103466734831081226884869717085709034255946030384289193640872508711727123653667057661301958684510915336803627402317401646824730845074835084715806654809774419664447112019489173026501093497776470617767584295110686166688415319724877110580223622753245237942614674834762561256571561548051935618212857866627012372092459540888204199100352387253347257784678628407147037801386846841705099521727449370191154285132695584565243194641163430726833635646808584327056631520882004540157879554407933275005912080)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [5885453406941626200443771274587065745270668097546592229889,3307908780684068553995091122690,3211666673355196745085684786210872366706301444,371650791369730738567003015965880394988449485370458709317859580594340152909353856358317563534206151331893211873980262455540029958,36348613611995264138558119378983432,2308641084819890700932639740295612485343753,30830530399282434243902862874024459,278644593320595867425281739901218278747926050733860478624069801983688388483597,380176407275727795746611374063621244163412610817038862,22068687851214777970012095779478033,3763492480381030438511077399060,4605887303120431452172668256827622797282600737692599029801334166858221601478845451456158065313120845652138518,26936753373896624423361110571653656,25962742157029449979516414812232268,4605880581972160151325020337181266736389044986802164737580982908840291953030999917926263991982836065952176717,99641144941285740766375142852618590250135326982042343091477089,334985658654310536871517881755730975330,25963197756447100751516811624716945,281811183622982011441178835392545430163,37684467381499113011344260894008042264520993744574767896660151592567527947581499056803301891958023416196686571358746551884438,112498021908509621475820009055347863115289884623480265897679513,676054403464283838483099225883581393106402429625666114048080914929390761059739928535852146290487869658574274691177139,233962301564954213651421275933482195664,200727545634010967032489831789606673106,334985658624599976076242709947388533460,281816538654496022417107622021683223253,8478225339785099276955305355771702993265118467468681872573370115841990532092993494002889851509649,904032306555553959090758237076506007704358698726202259,1633827694935064303770956226439034533870684122388253074602922120489122490410146139954200288149,36348613544294680118145767019420567,1633827694935064303770956226439035940039567529396927329200569534476706499827486280466921790361,233962301564917945138836955728106527642,10397712945570617615941737457233477653778472576532402674587,334986226631124635123293915403310078877,1508709613137665801482099936108461378678161753276816287,80356661767205336419247791762621884832238187176470805066390435,43242859928264339102089824987945892,122767824984567293142695357108508737068560932421259382978288803654086177939789073145943728804419705765,204715715834672573900997509266607872934,30830500654868174100515509490850728,185631939644418413812698728752427894909058838600617,11285532918920906192276002858049344048889076650,1520674927042515682409854930635960743669192872205720492,610769278558225062052054149495548993920812889665474410840666407678047406659396788035372621178842556305409178549197741,575683852328263663490748722425911350780568712050010226097452314883880639004332272073791414850012772932526,24487568622627189143082147351732081937617263536,225985960004830868458990729612585245618,5138005863614841830040916079569233197956512745035874041757469126112399370824787555288870157527295048001100725,233962301564954213651331188545892686774,34401432941222511394496344577285048,329669071219445976476398262669708630969,148891467327258772351196487494381607869,82977532836717522870934674287728866377064425166864434835047740526892674654948910745626337477915896605493176671168,69453588510942876296991347927208567484355075325888046849775266677329291859968381957965061782748896193,252563623901301425181817647341434739651,76360477402574573772883830537881443334393421483805683544061828604980041728784808579568143570111536634566063266756,329669071140206929054262294993610218437,69453588567986350900775357838801792858720647512658767023530438474017226667089739760563180930693438406,233962301564954217783582022648610593735,610769278558242982471015792687428682279690964931364749837166264809281122922153350031982924296163619281972916316642248,252563623901301424001226044216209480649,312791155337426094369593286395728427774856435927566170125405340842562735242626290720895134828673300792022887378820091,6459061066425123020746652794711351551341829316004570575761046623247468759800884225991745093763920790227622911]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 101886854334543507006643976278730358657877455346740124514061446051580611696404723592919840299197962544086176676475004875906919915597252855946394366990130912524021072792858544450225172405451338049858318411524490217915710469991098755850013018016677519592506582728654273863672135075138484293361144311296709432270796353751320855746172146517670149813356195246667281909969957882176414295464781898639986087123769008255891694638624482307587059106369392529189302467938181046370091511086369278713671006245920037976940208667430063503429206889539849171356867421801486258547080051485094545886417550412203113966662320015146406273420120537323954588063575253419899422504432557017188107898866190100777779251725538622477664525199038126383984102700380295048060642794553904089660815468980269579473119619652571024562519125687650849883115160624488972155515728438278095526019430616887231986122640807450237467121754749964872420021842488272780011136905876914620469437829854111407767728748240993549098573560665210871822028847808041648340300932779255426780757057416127929701159813830161538686740953332492371465300904979995583848260030118015701576988119543129346545702857509519833657226202128006227871342222135387876394862911375434365596850278749244805417488214332068606588109333215100674167516884509961778983723509372747167669947441173269038945554377867080379704499491459367922917268332966073524490988391235848413476037882352031360439653776608059952241369082389416742504707343596100669277842468120243848947194106661676707833452731973685885010044030257738677517100895506154638841326846557224692991247191095007593644033900725101507797046125186042554364080392550128287189359507456855720731513389070774260435758511320917197715044314957619030686572917751516923482331139029682637406663248702539579278371649362633711896657092436480248086561907870775498385445562268885347669390732232728681602715145088026781615463389594772334646466556464205955071003870517791015273875994734974736316470688376972298457799217591723102847289427406442138622082642783973308514785383931259201571264951439562710761589351007169351250683601084801056649344139620475446159280279341778051068301776646772253290950770615337672148084340938076482428056746135059166392084917053228898116125640264664473949077620707000062426690074335206853838905442769361184987213001701138226940657937869374187258523761059986129144312245567196562888404860643068615702780888652153590868245000087511861863490203016049517188947632401167198858874318564801962996449254278050565690068969080867938703108849564140895030011206868742226371988250202136797783050493585672479543749714762397953079162440334128759603609816025637378297002614620850468869610955552739460119280836604541814016683176408453767870221625512736064184269588439607106225371562058260070376445213977588933440817276651239131025727066207795041684077985992872596493552867458787631195187199792200177406477372468670663891704182445763832256132036183917515960861878950029389498687456101700529986479441159586986522222202365056857216965298116626423787899398656131378457768871738652782618803151832077)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [25962752060549764136460023461878796,1307705524235362103491457352333503247477071118604857828405319833852946,575683852328296256066370074203291645911583262100587049591750969863890817251521942174587628237311707290643,8478221253777206430990607925630390760665176917864693716927636004207607983715953975225998844730445,233962301555014424824607958922659929166,233962301555014424824553915727936789583,289791906470754029510015992413751483472,4599945386498047025108113586667706170353206015544563750619454092327036417579576416228071839681776775109401649857964383313,303082807244587406208585174108722175058,329669314529129430709013854405904571475,281811183622982011441178769421579328596,4660951425692828078671022909440082545386287727316955817466033025035543371360564276611491870142620186771037269,69453588551685089675232213636751152746113471308804165054775302548640531674446633979355385490321808470,568963797815975158644886902781392033827062454261207101289279385034823675325614375788006144980904906431581,199441857291877966768915554985233609662184953731490911478743830492263531868471732232887390,199441857291877966768915554985233879396365922894198428430226341633694586887833985786944607,60127351070435823462028990015659603340702577863768075363693000793642433211235789700255112174711059919411951541345,40888090232352581659015770458275017811403978771148772525293930624847032314534680334855774989188521214920372624482,7339764534965310481204710695270947673425607634575205936909351179312731072975242687791565023337699547740740708,4991221952191477253297823542269899635181149752337496646154044265728392053485748009576204246808270984047598693,7339764534965310481201229432616079166930519955546365509275409401749687352361965241394671867800805384560680038,4991221952191477253297823542269899635181149752337496646154044265728392053485748009576204246718194593453677671,3763492480380742175149576854632,334955235183432348950657191594188945911021394093250744527207879678746888720668103297386229815087680156867665904901226,492563259969010265800941498432489167932273304062950954668914422419171747244928619350700573782388806184406115128810603,492563259969010265800941498432489167895217120525638857048551261281869537644717840850252556791780855688744852372167788,40888090232352581659015770458275017811403978771148772525293930624847032314534680497164579092117888635858805955694,40888090232352581659015770458275017811403978771148772525293930624846987702155247775577903603722131805362815343727,40888090232352581659015770458275017811403978771148772525293930624846987702155247775577903604460037597109826985073,4991221952191477253297823542269899635181149752337496646154044265728392050160730888978876827936392603441929330,40888090232352581659015770458275017811403978771148772525293930624846987702155247775577903604460037597108216372339,74707103424299607929724854679001462354938792574424768950332623336512895124422407900591476224607050524356637727860,40888090232352581659015770458275017811403978771148772525293930624846987674916707442514965019379300310700810935413,124955075672683657493047109783567372079888861388941035023367469585703252757766822617869539337539001462,1366734840804053956537292051786639048023159,35374939041074595559646182563781752,28559851227771186676115851883584633,1377628530141712178045767904393275299601531,28559851264043978941092154455792765,40888090232352581659015770458275017811403978771148772525293930624846987674916707442514958974454928222790730488959,5659071313056726952654606272680974436792021205779822165978008175281864513345271745645671736716523801853006255086790352000,200727545178449032575217684648743705729,562242102431693292501546418069778173496399703728019786490757559778027760938877135603635462401440037837954,5003631275502838689747557344024114081374307409781414020866820807124222345135385495663919697707130889336404655001569434756,4460688102808745235149595802857950492928089222,204452714701770811705240837615538529693601956940021467133002044720222853797228642120701027146431321953976342880110765043351657607,44045416305794837099736433105885524335847793619004042311536804842916853043780173766813997322532472272099314581004106273496200,24957606775118507288237406661950646349367179869162027938094658910768735815280213360624041708476680137237447376536989857848457,3046582858290833409208667838804997946226625992954097198441655110124061170344413056680179800164610786980402314577031830668,270801414913318285522697011433688562212412270455809339361284875315167581238868218322068629704303784979378293605385435388804439181,568963797081644032677274092558452007824335907316920901050951222447871793567229710610273199839164682574993,1236408277864387536907269320242600003514117198504609351896599205369394516394716296149224179182716072336530,9119512736544658969445906408593870579780840478832685898410370429122428694452236920330248558410965066151206035,10073608160796528718269044222025568752704861710761866462239321242529960553756134405679301050483614613223087253,1676351158135453029134208657396451941024630504339283094,561542322956012383272413326710582409255598284806264528965510886824669982852488036795496798091576058158144524539501719,34014232583082358616608751840467900200392389016911309017167114818950372504,41216391921714895419078755432701081,40891873363220765341768491141438620,281816538773349146078086672142931598493,233962301564951795799655930492403621032,281816538674301853677060103835632278779,25962752094399687247799226938989822,568963797815975158644887139923590791850630681734584399082114668531752270557489528597138193186994409020672,37159741609703309695206128017841519,42269779647145509667787327188376984,575683852328296263029077738880455845022665156074677773132443987555569576129014030376080280389166158683545,233962301564917945138872984537205317018,666203903199587000151702811729434355402965338974472558587172106230929424804402815269002649569350226465854315122761115,74708332739553950819097110452740299062382625420815154508006839699966273797313637794945670105071863408861634469282,666208862037120037015806768441566455132795951145337574095552525819063450732356629071245394444017664131410048554474917,26936278010966315509361283783237030,47373670764668401065383,10073764948123368522144273512743871684818894836423300696266281684762610069979149922291071619153623061866061233,719027515827586094464021647122597377262913337985190693719573785775679295759644468986598659944062956707257,48253119771932689793712356886560028471504273526910797736832500185837317225595441706988417316073788061174342983113,2528945550554058747860861641757392690270835639202522355705424898729951627599886543898447216493421851892221359921761546128526825070027,625545331550389952132120816108340831948296937579922474201629229403810214846900845228159077369567629759777146975395276,788459602868570601649496500621566867689740042877057610815652787499510468345970979117933916022873790717389,44707944967666227636220714019072055023646068540131525772440489922755138747612450314079871092025511290408888500627769607167439,10293940815258415399482620631839074338913029419287267710380641125580059730326044636994198198215409624523316697,679722789401922122368426068460341273058704912605403100903882817836801971944094315779843290967831769664948283839192538,3179086843055015857887421504987,395289557171661395244459471747533854550049744851150959737503703953998150183273207046276633821983136599278151494901214,42269215117471162128214846781693407,9266296647968023546182035266945939439975280522051254909137464157332741568094136537428522605546810004576771554,334985658634503496242735624572009979363,395289557171661395245761133671292488869964891990995771786997010780041383746828713703085252537821459778446639224692197,38483182627592176433738433217118329491235196033562757622293008994368291563224196929324617362596476611806596537830,38182514079275646952932263618128724603060448166803991488276020428750944374149996652643501792449336481232715881959,38483182627592176433738434212007695210600704908669796451132173368337591348561608226320155428262739415748407565800,35534340885145104439681203564354533661597691404963230779432045724356756327634598994266208295501846736397637424603578822139369,573444107586028820779002222591380102432685133688031688979417788155483440643258045864711848104815166070250,4697654129344748099821586086066603232136160979547755118323085021915628027964416627957657123546580837787082219,38483182632078227770519081699947889621901304067938090815725696343779221138286138489922300924849165933308270452204,63734749180280083386994991875064493999523516260963289463321188451298983789535559046844815418669864280191343369709,38483182627592176433738432719795144959018851120421612163773672647612735492357919863775649672281508836057332948462,38483182627598191473482277525669808962262104278209156836554426459226877416776289496801463985322656717082017766895,38182550829014212899740331122895736614708652639827678100619608211657765207339748988277003366794003718826425949680,573444107586028820779002155887899254328138352898910862511763116809925604290349255078505253979841353588209,4660951431708335000429169179331841087489559789032511534986209439715467094435645640907652330279777028743994866,522115065284854447754337649829243480766660118631200355006264427411200238303127742453160501461962103468473399912799731,38483182627598191473482277526094819659102154057547359040226926653375124359196713636789990246239308891192947744244,568964344695422245558207200798807923441952463862563257314221401910423345178193432297780255510399316762101,610794830756592010237132130926869668648984269588187422730281216730017813910778136979329713412450772942641621587041782,40989747231610226662636835767914031814591415091790468575549051189823738201579447618636420514146207587258419238506610024357367,38483182627593543565692113625451926790099876144098933212288189779713567901649703681423432180483449070916313652728,4697654129345482357602817080836947450747695894877750659241455914435607509334427367803521238473275451816123897,610794830756592010237132130926869668648984269588120017923885792078395039357069116045911780398142418623133686844988922,38483182627592176433738433216571931629595969032170715450557837959926851643103068153622348187543453255855845252603,207305853298793583304736107240915454598243658079283185738714893676455560298280441173304869780462343742854847676579474640280490153562876255743]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 547104949965142047238326921660859800136875597614206546699525063227605134564120021708363038601524476303307701063571639163373830438092697553644037311737772876545015105660614328642929760203786773375199824159856799664143618869865056940735715963055736581913598712829714202227523328749770705646607100565956000467758407548706443376294146426301314457502201021881651393288220428847285220366783277395738009502749689353491193844749743212738997150450104607017297610874309650230604878239888723647881493568115931732787722268706390808289831156282062588788632776900874096123145362413581125873497575933341697505102068711889577774984595055726758624510182598291787601177147758568161843866437107722204627688737441194089558555201511862148745517928918729987984072794133850789298823236967868999969218467806353640958563064582844063556509546682347072487339263385987379488574243653471799404064849158685382342375034316375327389190349425572377509824261227547330198890242693619446239295597850923082630659016106444747905773619268852163250646499884354549866754883636933822661409733469629091192091801709028551396230618947257106734071089089395254944586345876701411786077338395681367074132445852492536262854484791677753558954169828553276343097155003440082755910487304740952480745276019212706249662336301176109025723268565870368752520149728079199101774220212958519305570774546327421200511563167837827836899244985828857085085876766071263661743423816507063145454518553112339625471215230575164998605445547552370930536628204569616341116440176563966870909236648577594648022304577289132296401026863871224959207483299833720434509855900948343107622612214100167091599660979489085208494998087192306211721271489519528200792085791967891898215886680239674773634860840617573979524792479136228633058292240548030802473119974165144926070871338195061998151902361677914285209377191599032222722425321910533567426816030070499767832118723913165015074635822850430979183108081691079964423556980506443841347214845919401293209985187153031979573336106874658980086106022368032756508862130832892642328692532045165034223297530343228723833738060619854945728113720806369161472932330033392212535687579294810383436857670311838665118990179289858447969293407061311967852236588886602533315243960217105247646607708193208062218406660024282819464074363357003581076436108438187594855848666122763945648750392425822425608769674254770773439457135572388616352890335563571674341014687399899331584134207546851608567396960255729691561056140441582294765127443239083118320594860243854431102892076279411091634624561000634662321833779909722328421910688570134568802066967822971378816573267431020224789177270549692517298999934364078061614673127006125548196340680990496409674939075732775749815579344619838797806446422504337919048297255370533094709609066047150833684987334202231408706535298083041172096653623425457418866522085982468238764870807002987085003885014207078326339461751018501113119243645955092058823227823370793187798835942442368365199482163121893764731543770099799384831597003515196865967242936422747137051956585056665527336932686581153062364387996002509613733015868987979468304581871854333535539167642396144237438035623961708064351777777809669363648300378948294583170578463337321291227026382316056942869979914907665132302381873034074553773250784752463553021523583367819059903506710461467349975772582909)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [217312732224344899937866216250997370016993525707944500998949894759824621866211978768301318685228877488654457214720280411611700771,84332147149622813939745984584689936273391426111395456940099172393060663645531294146703792008139204192602867998300,610769278558242982470815523530958392570930096170952863757246776465871560409796739297763079816174338653860999056170589,5568289090780637766386785955687580142218419606037462318767319512855258476763964671323907453936054604630079122611101605749,10714344916158707357406938778200706500752468967190125568492291250424990472105705482457459386851239,87771913553172130672025859965292772706594989911827141399762716904516475329442703802105671818380681190,87771913553172130671877642471020187675556588591508013705300973218203571700882854127814954731140390894,45369979449572746937164998979076570842956185457690196108224210152634021703756074232222510619108858848585407424113591074267135]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 232995820462794403033491376651170560126417376387639547114484959453324841492871465337354130499886018563124738249054605085425272729200560431325447668122424818339118626388561762226616964103428879554699351814816843262686398200422953157121961863514153456934063228399090067438080972395775171559043501734898858459215227593407700700236641431598281963207125591905894136596735626846890011778630933782385326751714592241564287743575033904549498116219297704028593260496038175057024540922511006647804636630890666879357776556987479283370110580656745924850608014242992290977412252345577532998936827865312984461614437647891933918156331062982924830523131122027919792035963355809748154219195173180599397104760787260401987596340962022620713310387688639187916140195479196207707730184757161859164446825548028944357578816538024663728490576263103357475678117831281140991560455615295351979333483390683725127945861733054423409926685423728531214528339128678978014980418272005428408693797021852903332696071610745745755582848177545877739389312674780039162624125683422776555062640193157320397771196845659380100328223964191784360844430597348374884367307459710521828804041236447227177742954892716269817553264076255576238568525740369523776767794140531649867918584779051219931388486228625709368278763145833999776282431510003693589525833813760549174682377855655955413451005329009362070171406302027734763855543025644982934599148956429440757604937008126826727878672000767653968528637199572620962885914604247929814012892823315043941414703505586250581635487161619698664721135051675488715778486272052951689689485208670309777909082602364686708159540049705145408495140672395626653899750714972154057357612557605883609846856520189010047599980266691989196486239941702417366588435780397284463794222914137147668253308223320771486155809179960631967128946676569311944531798684254290374111726657020683830815723666569785043132326491554673431127134969900798025576698938999912455727114930927710999346129642555826010518593202148281879829559100305065194380335404333368729172477963081622281915038467718388870379877812533730897525166205323906534761442520227621010358764508300564670905812847738970444955704586887334133553850754554905896493732202461580267974435708387633666994329361341125443230497502007879500039054023726669128571594601659343399865331467818142214801393913422248666499529960223635510808172847818465446555339643694909382411603411377258593905546039302383745785467741403947309328728394962571989891755348158036036752146108366892139728538033914678657761166555419472649969006244972331520496712949665554544868877677763149238261494634167945469178671579440727904622230777176318802470501006556995603863353813991592888588786716454578910941956845736656899842040319939023127014695247101623859689228900523561153491547095095925503313252)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [10714344916158707357406938778200706500752468967190125568492291250424950826592377040308304072515597,102052238062825338714268167713283300848436385192031986321367114,10714344916158707357406938778200706500752468967190125568492291250424950825382713116723752267260177,116208409099013667189646587754401835740890690724838242376982766583497595968478301171583482289125957986,40888090232352581659015770458275017811403978771148772525293930624846987702155247694448265189115450109573810200932,87771913553172130671877642471020187654164225828270348354440159396444739685971953642785610694117138827,5890273409659585285849265333228317714537786064774682162950748453074332119101943631468639918151999860617879959,87771913553172130671877642471020187654164225828270348354440159396444739685975581158348424505345548720,5890313725886031362878829224473972777505177799839034878664313615904570769457314477553735072275857942471877119]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 994910165934468765678423641540470985331793576730567726061178414097378422003294078618415859779129886529834626957049850440739647251269734316114899926135059912974988430234947411076887815752167169607717057420824188403348768082552969454852309735498722905200005157108840129618783997849248068868085252115728187537813123183946626884868346855921546144292247705681414666768171069453375144756848509872801619406356221043424593384873093028909409797873000845377834186331817701117305862614562034043574568049389695015215405156108877004750668741843950213329512397450293121532965675477210146761837699825203088247313477029694689342227528424068450778387584101187684896821777895275214487014129672263340566564964016126060115181733952710373548579657656854855002275368023443160008222663528646100276190137385586533330682553168668094675382861810832497759207459810182387545851077230548400977416866652676618512318458310172375948719712726278834567232754189844266901478212308692354060786614068032185648394665889060504137180969961996755101621693274736662870649171156019108069432967407044606227618739322666419171089907935201587120204095822732478506679341376816323123680245427168960174175608199841545076436841678954797907572918061005144466080550842877146825574144253412506061530444807092346007399361630906953010975743407834724385949520468273071975770610870635938214411913465290853528105804499198275700783549039660684584714191993747722359236207923270904982706356251256536948896871826044788699280701952082484244694009931701912889689455910408093487147758177149883133356798973988499151760577745707266859902305160781968847428180534839423042250139986829842641619418417810055996951108247021113632207891492680785808860363693045786454438300420724109134789847288315569584954020838209703530658706103137137379247352513722811085457477206375695651496525888071717824635260299946934869860981693117234820552284358208583378881040068239153903086587204096594962218615685295144260941535424465521278112636856407990325506580211011179308343672968512299525562905113397618664136837505119191979214473408666695416277696598514555805921975151669585303714001837507770982079932603119176989196188824563756815663148093625383011978896186600119812069140783175995528372108397221097439747992368512365106192241038169922955557662420172703564319259355538833392319096407608685219746201566024579916540194385099975253584262642937319261898657450513118748204402605817853780822871793747091074337440533613989982247158802582619814010304688048011641924941250410668915495922409807698409407957124348066382717600980876922048871902203205599536272411961177825560985154189429131278402904366298217089451614009752872908886855890188327119339430800936228437805874153606071390398643868745927674403805847423532823671592429978318542211796152)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [33055360824658757878022615842920756994621303324932152342013843654140594294752299542720004276936476334481379582378837507416601,281815159004974888111431009471082799643,1113221769597736690606189747142806467258403378763755602832931617686659591542096102776094505869360213631523,74556796699002082770026141296268341867148607929756114084191180854339672816769802497248026046187949269868555117092,13364630300459275581077350427249839229243026060363548598822,38483182627592176433738431227339694393332117079162052529605658091908095986189592592391974580695053069253292958247,788459602835098024991302357820219149884684348399464829301473447905552855919982826716573697346333332054570,568963797815901823855887132274413582132647617668195135850354641426113872998370945745621605340331743748651,2700651025271695108202441393321888502424109,204621336309722945621448038459299403909772506571310,233962301564951795799655928293380366895,4660951425692827915692229366238827087521130896788067002532871255589964753507690922680255733701348455692214835,281811183622982011441178789212788630071,69453588510942876054098450849302927727365468628623735310653537563663043734703628457589974609722188344,568963797682402634112044479471534992312407400013807110854289833465143348498726644004598391097407756673593,790699347577275829201859800100787594338052229653142433390625223834364999251229131421905377240204351480385,649255884387178847676768836,561516770812749880994642771811016947179667832554060663592062887626892126391018528661350942724451504189282549602820678,568963797081644032677274092558450572207169298924324585270125885692134369000061613116221408096870115418762,7339764534965310481201229432616074643470467212213707860628405596714611170730937077931801850367639129784689292,233962301555048275485372888293210628749,60127351070435823462029003940953123127023634946928145374694350741666835884933022081805730229474084265403084808846,35038498446891999929021250298142056109141206911685645956687381313338678762552348120831129168992505859586727486983083737064079,38182514079275646285350742968228471501878171755873658906086270468407518523007018845990720912058869470348370354832,568963797815975166602241129206454051507746929831455991703197935632546092295987600079242309235109672362641,625545331550389954319671926292484710264386659160821511451822834218344252912013144836543874775383520149565144362492565,8478221253777206771886138689109570983888616294443318682876967393904858527854726134219736998847126,568963797815975159639715819469441061332395455775964230296811824469678048129491923575009351059642414899863,8478221261734560716704839681637268189334229643728245334322087104037380008185117991229210480452248,5084119701715686570271008768652115243238759049056109355171324642883822347525808946362421634751852404632760956035885277849,4660951425692827915692229366238827087521130896788067002532871255589964750184377534399201917113701238782927514,568963797081644032677274092558450572207169298924324585270125885692134369000140841278735672434463659369116,9706655106667064281169671303010990384023270203459090040242746094171149732681889608534114304769013710739055261,9486479239532017416055032497061990037706799964498935052363937565590005136577395066959392523670441644829811358,5084119701715686570271008768652113752301114900772235022660065666050418133389443015402774237013242643684192339271916561055,5084117238639342405827668242890709253846046360038367466907803489252444312235660122216458459139715155473799634243773637281,2562385144524194672588104335294194819513824113706093660578968668460174197310717924153811788400976389790111842889583665826,620619780107341603640916986545377234481522529058856200692309794329365633041361666140525552620810237316881215370928803,625545331550389955686703629281867162945325695131017209247793927242709842959854820712557526585316474528715797923209892,8478221253777206534743939931086002756415238996650483399380038798672983375045594086013647496258213,625545331550389954319671926292484649555983777106788045218638245983378420336799424457183835656245715808806231699727014,20991059103942201877100201592043936275551681942011142963394456816040778553057693571074957816637854796862368266512669295616680,44045416305794837099736433105885524329382348682419798141939749722159853182904480235630365792708419262927926938648869190345385,4660951425692827915692229366238827087631612763168171253184359188038027163452518402871759946857192463131583146,8478221261734560716704839681637268189334229643728245334322087104037380008185117991229210480452267,38182514079275647820750339704620134538246168515802994841221680194876292134295241599975086687050773892532954833580,38182514079275646285350742968228471501878171782838543694165683205579155065988764229476833443556423643263676818093,4660951425692827915692229366238827087631612763168171253184359188038027163452437253429932227082134299722490542,5084119701715686570274836624306698891632101207329174639496297610176831022080987076793194491075734324218913332416852632239,610769278558225062052054149495548993920812889665474433878533752759841705365765916678275259206185685512594070293291697,568963797081644032677274092558450572207169298924324585270125885692134368918991398242090077761671075570355,4660951425692827915692229366238827087521157861672855081945608427226507736582626952847969021330739186995667636,568963797081644032677274092558450572207172590536237192620313528714173307688219818894730233245953305977525,4287251065323056764399898945547844754574484220081620070337250125097120750000192174673878723523859786085172060500455957174,74556796699004270321124101234145587668507002161921708180746754840700061090632527476849440311984135002457771188919,8478221257755974825426546544394210204159662922924596127943305364513668193039842015128943476187832,373681720600136875095167877286793242330576705201366486185060663763662458444171551611689404061109196081486629002461719694963483321,45284896247279860025886027849642706495482067412354252981609607832014423113260192371486538051525343777625656160444807987176122,69453588510942875082675060126763985865132971060098215975357163780778121205921894728325009123448038075,625545331550389954319671926292481856828637165275170807879975662437067935878841854721527783844333376240568490744980156,4660951425692827915692229366238827087521130896788067002532871255589964748854743870609126572455560581212119741,4660951425692827915692229366238827087631612763168171253184359188038027163452437174192096387565304428317745854,38182514079275646685864615453917378412575964030258048354445301937122445901729551532408825673372677985820456624832,2351395859370680934941572164880294821863214120424808054049726855121929775705941820400346371271584563006729846165850178536226949276353,2562385144524194565075708202153800814886679924561907100023737404301852850714693645600607209430243538113062203821255664323,13993054128821055062172733954326341398704910448064204772825421478666767057158938634200630738509541504810993887197832087502649110667829956,4660951425692828103115454625453915580607568588362825873484167081489060829917565576003011115871457901946184389,38182514079275646285350742968228471500973104306487844884749281325792099122022082187027220386176144614159827444422,312791155337426094369593286395727638535973480061534444185996691339997603997154407408439045907747305203755873854399175,4660951425692827915692229366238827087521130896788067002532871255589964750184377514586115478767831193086960328,4660951425692827915692229366238827087631612763168171253184359188038027163452437253426304711609412275740451529,4660951425692827915692229366238827087631612763168171253214291473124247664094014710187856866594258173053477578,568963797081644032677274092558450572207169298924324585270125885692134369324580166774648134880026135995083,4660951425692827915692229366238827087631612763168171253184359188038027163452761722462361566920984435796058828,5084119701715686570270188549630321614799184441796992380794802667976353480094235743468522826030473557191474559430659515085,1408686130622419089630862143013060001540664348417681679614995580821561856706316349088726676782402668749157540846201745895343714837198,4660951425692827915692229366238827087631612763168171253184359188038027163452274944631873926740733311171273423,625545331550389954319671926292484710301440127716762693987365549421124383425059539929548855268009947032097345847272144,38182514079275646285350742968228471501878171782838543694165683205579155065988764716284380538686958445597403751121,343915361929642688220190325330777282014301351637341268687432999128908825522117183290410108553326839061698195608389972769743413970,45615424231674984325361977847881025112048853092135500624588826436119695016686198081533120641066795135009234798532355982205651,620619780107341602273718397342121511381297588776187145191372902115130755596558851078205831830858740307298720053043924,91052789640346648558436395811696619702193979925561327311727505833096126660334249737036241742059381461,22123733193708083800154681260653497764673921751,2308641085631177171886985717294269946143448,38182514110632894597074259930099857115533371011885986561531672921067481536168312309715341661542507975103152759622,4660951425692828103115454625453915580607635988229493750083653749026778378994249668864067467302660660971807634,38483182627592176433738431227157539529244914511280426804179321972104971304069804460578477055672101354060290040726,4660951431708335000429169179265137606641455242251722414159741785044121536599292732116866123685652054931514263,303082807244587406208549013370039444376,1633829188361797480517665516468828936035870314958000675161876618677090513013734595245660808089,4660951425692827915692229366238827087631612763168171253184359188038027163452274934728353612457691111978279835,621853948683808031190804027622753575257378549389871978648034850172857648414091537290018060186235939620262671015846834,8478221253777206430990607925630369368302364631359645504804341281833068660227818463377264887309235,1113227785171371367030281167012045468155991582852430023179839897537367636484801046171209387671017310233530,612000591251869111222321468288219436831224110734290614443346688548254637649333485041475020842248320907311891980854203,2703691271601398297290711606204,336186547877118951632289976056080162604319408800130489290785882091106057484179054107020515946808462880830050416042949,40291454508312743650249,2754040200209358451771719483851411178853047482656921339432119864940014043695184481345646768054894746945117379996642550750,3019453755637275962426022443695020482544702833032016800710938649122771393285349889933625181285793507991981317469115971774852759239717597808183050652086066379099823639995391]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1062070679959646554523510895001732820462968526785377059573097588289902778952164755885029468771481221456938266226545861364371055107811413565223147955804379377055039667622226907874163304135471372425498740275850717831155985540259192401408827116154924033008409738763537796546630403578109569386277704843345380514601589826690276579805890081011476866764217221163094867343303108217608299610979975668712613120737076839327063286157607536398892791583446949573847430637339072281491898277810157071252803591477892119237448059914992169806929673057359759332235365947162608957519314985574638579457791406890990176147774017674596290203825718216831798803943352651460829392477006204416142579062963431349858136579337170961099847630506101739293149000448044810429517050981315634077049594595434961815222989893320045798261566101029608166589129550504101904411561679105175501491050074968249679818747691523515371630648166046488612113599518136177371531325660679950674662799952197684252146465621309045599595144331536325831166137207430725760207489796222587638726864615896792937372783334755472896747370783658215217199784650529697431249780222745084046776003198221049848351664677778310938633327419237126931286651356900781335266850764625335552837720536709601167860625242579567863815276227207704297011945534581324896239140136297714406251413127124551482846007433338914802278942253249371708811062741806471161436426573902527198026639193741224296608073348093573669307249816515010303231620128631027386117298441969859619153153584092461814878038311891659646417740759482434601513347159884509928906422379857830676664414627777509651699258321004502339984488092026041640380161477556394754743009686728648945865176509224004688491552509409150498998745123516777851424192050916514966731756744376805573744882191184161870985590062897860982766269332070610708666092087580942502476249974600535481070592262208740829959017181664603163765947638743106068726634744460903900394860720963634705037627848862473670445382408513866627881266524807609371834390856405008639077114467636003105763488020325777719313736391751963384970111494071611953888605805656308222808663244082261721364398238410196543475790559927883169636304514271422801877291445929997134330482786564719733064008125336441736162268177942672882234704879615318279831244995693389466305881604181439152946190705319277047779725265929219329969100257491134787332762502086655732047579553869972508229022444678702685465347424371950275907952060439316526835601222123286892718110944150617823915370047182938688210646518178501341957960390252498812792934798346655855517403629034354514383033788726879559981300807668722264590733575641408315647849559911094777125396764136956087798519985604673174984538758912472106353478740489662981115717325265230963634956809283363468964851972633171482212654411085100725046134387412287486869949350919496751030766155495815327865004797574880246402936768931437139424256149789312046915041653537807848586094363833697637611627177698426250309849047936476631675627113824799998394805302988127593324951079686938272246587646732799373178346930811138554323048448806437894287667124633827075773294350363295416594461866231927665992442215024253069429550614859721773197758807070528108680472517647976362175850225500909958323354459906012454779750395241806221709926809315349490177535397773594557317173)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5084117238639342385668598431418267415041600010425159168558500697624082626740476683508406133599384849052297942947399312550,38182514079275646285350742968228471500973325202824028831298424235839551378088868655273577946378212982266498491768,568963797081644032677274092558450572207169298924324585270125885692134368918991399451015897376300250277241,38182514079275646285350742968228471501878171782838543694165683205579155065988764148347195028949741947474671674747,568963797081644032677274092558450572207169298924324585270125885692134368756652884785225111347712002991485,1677026496120563267219174400007322886514047,38182514079275646285350742968228567843610294294447849647385742658253662941813100364966648565897210011327987295616,38182514079275647453497180693995368776563182132871319560754866100225101213486708022245596327360674323265249977729,38182514079275647453497180693995331720379644820773699197593728798015501002708207574228605719410178662002493334915,4660951425692827915692229366238838848096959752740216021409392414337605339576551039702825306467632540448564612,4660951425692827915692229366238838848096959752740216021409392414337605339576713348506928235835053478881895813,4660951425692827915692229366238838848096959752740216021409392414292992960143991761831439840078222982891283846,568963797081644050083830304269462876599669236706340949066893274577869492091301967505653385297350765946247,610794830756592008049414146746094659985539637200407135600508893276062625214612368896076986178993508538802074401482120,24957425206976408805002119425274060146822060244544686235291512185690690698967214499758655909398477746634210841435372070741385,4660951425692827915692229366238838848096959752740216021409392414292992960143991761831440577984014729902925194,568963797081644032677274092558452007824335907316920901050951222447871792187946618516456368759109499069835,568963797081644032677274092558452007824335907316920901050951222447875117205067215843875240637490104739213,568963797081644046602567649400956381511990207865913315125115711534148878813855570612497848403187585885582,38182514079275646285350742968228471500973104306487844884749284321506284519399996332625736094014490282685852919183,4660951425692827915692229366238838848096959752740216021409392414292965721603658698892855497246728320886875536,4660951425692827915692229366238827087521130896788067002532871255813010308477217821335126498377529847254721937,568963797081644032677274092558452007824335907316920901050951222447875117205067215843875150561099510818194,32890096832459391992501263465544298697712313639751942292728770770969148475091072071129108196404305804933159935867827381183892,308697109349903941006204450324183959312946497917542892186180109933210406848630723805557776530011700694875795423851559960992392597,4660951425692828058300663146095226206161694875156684587701870442284841999045929135035870824005467785549424022,4660951425692827915692229366238838848096959752740216021409392414292992960143910632193025233396527193886139799,568963797081644046602567649396432921459246875208264668121310676457967247785692107742480415236932809893272,2562385146327930426850441282205003201069176718091377781403890420304732936732251460543754950712092101818981127669592204697,1408686130870345401470774252009140293838002272159225952988451399966582822861968249773918233016254704747904509363529741356419436881306,774433390934543376036474321075061966570078382521546275296349332591707230644477497496022398769041412236585206223955679572313411799450731405223323,291111202706453291542035149707978849407733551962896168474416631797159163465574158319108293768972366137491877714961547490635130274,2308641084901188711281847429916679013148067,568963797081644032677274092558452007905222330140144711124570383673668777218831782122461621608371332425125,312791155337426103939048904245209757453352764469725526522316107456216312929890761942106612068333688241963719966434726,2024938602391285632334497798613635140792566053972112834725061086765163699964706787541412586919,612000140056446503962837975322782469421204604357143238210764086571992225753613815433392734949620858689244362166085046,612000591251862388160305976918904375411373178623756250919068020172012979237827064477988744405168685170410340095206872,281815889340080464324028177186423055842,30173936521877134435950894302675991455355187069731966281764010453548811602530257708515,9119519460973605974211226447370494109528682530231117236458848155240089116899823353756497382713786572178826730,74707103424301795647709027990640240306645056880529450191764363517739531156891477232670863281661521829161794119160,69453588510942875082675060126763985865132971060098215975357163780778121186114854099758909331630827004,379773847114242552179757093310380492336346388818690549209180698629382998349934706577878624918531837578618632102846855688770135551]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2280236842031417859600453813401395849267622322136647593096992621440825841467858867618510196491582224383843448477702435735090930296395384263866922843881810786652341331021000724426457935663898166359625075137950786917778682956264150730432384218049458309219617125176440937957561604689747901285127324157584070369030991250379634826634313160549788626545828620018836700701585961268254661264736075915870339482350087016441090332195738136570778453773592597530898109735359211459605313377121428449219453313272819388434408856380059534123907674681462513642954870476404243457794447626477683169926375546089949769062046086996596613006028634763298047216719600711573842530930086648886759552644368210839190929424084947166330959255171263763371211424937651756549411352883704379077452763425737773145074715898059334448879537671143467107854304979530537802787694303943830087920812643948278137622098088553913399183298760136080352789542517948402443862647389621358968296609744638374007421491065441876423393330122521489985772182172143156297287394106711789667059280675281882611737547985031271603675219103312707502147024522834502839228103267570642973413475193960572572671138398711838636235629969639276026139426139161009693666010511061752171428205150822116063269052076738411380535966492625864339781101920861316777189293597334435433195462370548660193571136615882074107711067939288165469962936643824330380368670777904784433499623633682539533436852100403786676558072498935732806621068179829350378437068448675569182344523056442488983501434976743279277420676440314167424705225564533714629035815325275611643153563428493578452610144403127638128032118066395870875389832720518386197771862328332104666425602263311917986677322198302374433948761067337660183147696676969434159679314391563961042979598274763725862663873220141386056874291518302665665870824339581854216341523319449829095108327550880434966554978023934142629208043684086899037668270455201295210381390810732113481105275362316096171070891312429669629361687516188321965178742710881507821696172228673336660725908361143413389232093071212397213775971340378527683197463289111328973741956596185546759200588094654188901914256707016303912499470857194991097563970670515237481547118633126055396662280644296786058325806124226655084690016641887878041612449122825404809439537673329525322484162560477668976337020502218405337695179356304947185748544498380433563765449799423212182092109962487584848928341161448137604087919898222040351329042367132158635817850062446101927006222466371264639084706642688994322205031802566955786093725929663635104542551366139256313525289086774290334243706595452761678500498568874865764411904957407500555289635292891534997454844801390224632346038344125514214285092589415746039792869160745310867025589433677228045484872855491410132610500254139733850054486467478748324061388909425985026782561925734284119721874949261861395167005199357123539871395095283342921522658030990349207121156246835331874916152225568608125573236641444880511929611150415973045505452)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [75759250501384472466544123505589188495935951604067449897974721558879411071750902154116017155488198917961145231072,16588309264941210083993248470166974815909906406665172522211046265103778470941562135718148758939361,6477409055353043592821635482425651971381706698710150218020221008671212375896764339450696075047068471581058899,1113222590450879635524620562676247721664626661948304539001117182335239993977353129909999673034591462074267,1113222590450879635522131488502643570212324591404780844132761591399975757271065438204212529600152649967591,561516770812749883455299837190910715811184227605600163501569907114317409437928489859730292790031581269855820184659945,38182514079275646285350742968228567843610294294447849647385742658253662941811106117245544910582899814551164921834,110693933392035804182459907159199547908434195005574730923105626077833782087496393016315366651009535226956521293863484716713094533648702322388072040343551]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 248545574593476852623200340838729821221060247635853431842602310589197695174799718183612364927041037285201404820844514023361657639611797215235500120467366786851558917167658392164588513824611284861095825564414868269610894846543457237842294015057202128983036249133641085638646738184206214740485935364222223606119729460330514551714970478933508469704227506623476307150195829955122580054300308262877806338326124742439320872045538569598326055030773048672866572841977062357785695405742719177798288433546523722227950169529683444324842369092985168492349914055914668211294090994776669929153609752467904007764982682722425939656215613648252629177298822862952915785907666853639769073954812854146468070673890183891162530771352073064785695476372976784924464939500785684865233237778778573470883693924959297496126401180296211171065288626425113870957746548206057996554427585796736108523078544406934881086868145956570890849425125570459370639499860853030642765284278022731914142438959697603569327965606126965455071297594532577410337387941586053244742718607784595821531886804273174126903233480899772416966628466522779968943171879319017304057865825905819297050345280838582699010098466979151590629153995328462225630540686502095815085863126815998967340272165687457479758842127020031067713822345304089907276583275257785345160638661740263712681674986537769635936535524113649296666141005155590155457868178804287298434839974050501140984473788994788604218498997884412801260708646510660963094007468072726575051063339168341462058488520506829272758736989403671610127041750678891040260610923117481170355620128775300464982527605632008324645214766340906942509510588386726929487487703067899814823647323031559138510867852719845977856453774121192868547759383290829183935866013802547219880230165412507478432634879242339382188353126257032192829195428847029479607125020877261351607026598574911148604336913644396697134539957622766740170089587145497794335399914175529846985029713097722751370303460163864330483594484563859041515244420482629818845596583179717870531788376323847838847214379024833810522191689614899523123804382086715627423982915281097486310728766750357169587804751953046125525147749298769973595036658301786305511255982727152496116928948556609114481408684119887345953635802903508562312482772581221053467882575492412084419401047865400066398456817732699646415519181074193337548822916043791252024537992847734626387407268082126308635469636349759497037035747926844434488808685263421608912678667833943743347041654273813625896051546984218663312229138789857807737690841451347156483841808905427547847684074829125493582336632847965377913990524477614015296179912053039528673489818689852976707142587387197149849154032192152935597743183626807601882507999043908101803489185046524657716954155349719905119322861871126771840168330172328)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [38182514079275646285350742968228471501878171782838543694165683205579155065988763986087918199736378555896661387276,2024940095818018809081207088643429542957752246541860435284015584953131722568295242832873105473,2308609180265035880545844371022204915427394,3308064748202521438640576899139,21238985382534417189174575584922238305020382247340994271066037387629040980092599764634927792112792303010621182146668235171928,573444107586085859280191339430892596008339123421119898016509310292758402773437146391598408710719908456539,2562385147830997679828156039558846801230144943104256896185722885403956634206184907328051075864169555030860820765189711971,4277164151737183471561560533342736038000195836917668424501977313904635419816691736593266247842258678581204153967029889125,63885019202879972133635043615227680658216158872173015046321255913245711520436476402433527561660439316834606492093,312791155741119943944404712765526721081894687486872056841558132496717358435897147317124022339171550068582495855684065,11613679040566743663786185532858700742057968944109070748397766833600878353849676208608871722902392034388053820927666170756962590012557540594861320703]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3964656509496746611209992256509578122910861194418661878577528395910805106199509702669899112977794311906307031747805933902926665964367365661964367793094114637850931304675015759720638395435282176282248092601721094335119177243425991227805504120752736143238544550685503564829554167164693206096871756625496460128472715746652658554984008750504272399881031599919101361307925625713743051350086034296289075467236882606765919569789739776837439972702622525812600591503777274366753503540189190410252711631157093103833702578507388135199122524975333836721153684585682597946611993055730578665527423585990955508951147181525143322717671759045374450099470280204137569741148942262436093808855179727676908822934045843598471294844010159570964647458807012398278111754309369134267878734432392867334231718116544180961543457522445293508554417341455836934756890263590178420873390722936441381278166555255017904271359081039147854998991669632943469304972481892383267405566993360220458594216082780105088769803161292962071052219504346198337978970082712114783381359423467968715042140656088160894185598947274412090073043407776698752612221275328286223300923371835812120237512025836017944496345814036990835360799105406281722725834634890104864207779965557702900267517795285892869083650100410607403115376304071561988996230467214066368624390180287886534535088979375001634135567121377134684849095244206055966724272279687966106345787120100456715963397945381997547813607739190234813375932441230327990207494365525662650782236168155665592509732908613427280609057550288634183620969125310976035634930236604244913919888153533675293411873799450085067907265140093604604996947247316773714073605774319283022398612813973789615477997892267249001190046808507291244704624363586953550705580796396810235594344947132486601451216438416874822257552480919695400330394588998164748548960427576681547247949238930034689027058591839402877356238916400480474860336341012583398194895351601096933588147757483070168498410774664611943972984192853483525212526917045158449510268062404480362636988380474000732395813226581689970936925198115948813969011897133213173311560763131678625482158192346269411247442461413246445500283784121839277678211664453289645419123125855649638984328529429757979233911943086669136042787055767441602617068559578380460639987070520748223784739677416043669688705530582511492228266858546456784168277750205642917738999435785110391619899523513567069376371843062539065662414595032962834804145478690450127669301041067155087125191874149673252843278781252351155840128744962229084409801571661851294590929080049490823976477177589385012635646447311566021756738808293029037929048009223819680495998532943998711484068799989031029994691586008299482839083028731507716949261349681834783111659267183796878384552973844053936458032759475528031372285910374966604335346633280)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [40891804018022546440055358974863899,11539956792213669062204276188976374877072456810367929035724606166238086028341483274506525089717437449791980999949928597956510238852098590,41649108596454904383691461626320477305826099369620648575230342141260700457176857485620397603952773808873043121028360755587617,35121180904651199340594176740442110326246444459090378598986651053492726699085919132591378656862780365573813563017772268628530,171958756179494517777204851442023925969319378468955283156127390237007062586220257457119955661914225986053836081813822013110856389,69453588600580915815072785221615811891418604451915386812986161086125984794711979391682377671113812751,523346077309992731718404517083949092981197539597133956148613757803024259987384729384105397327926071588443031339117331,15700944332682349036735242934979056769063234324,568963797815958862357076167603532147935363871641672175298539145717272460693125723295545820133505617734505,7780116269236138526246261553091571605068209998438045490404449221421622823685174765114578452681417729058646965,7780116269236138526246261553032282435329883784092583874285488791979067190873108748467026424600836494304848860,258014509170308062101124899932501383838836024065429057023514260854336631961875277543219786641892269587367448971664502754095297213732757239589683643883335997240998210540,104211139471800262686726720298510158548456209947708100133990056519046981841957873102375780224960270719256540406051269398907667907066990799860,1917404205582230069717242540069163348923538928720818577713284609505818395126454347832493487469363701348752716444486886962055528513396206200189034387456080983833614942841855]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 19757961465001691407776230858206963446744000540876103539079585803802839960843342932723156101229502345228798502137170060308973237682942385844544441771486046814091772005013322281451797333252721046612972682565496432581087235998349059938416176888187919178475967444346734694571181580299409838303774471100412827859977350267907245578875205471789738592194128859041190270349794815216997541729665038237692967138977455129453587618492781650702608626349375459682050958902821928974492675616987716057722103739412429173876452220122100911063973914101171288615445918485770980765391778492197214933190166614889431700876336019199378714945576581726650644202296743372115592175404845984797938448984638329579451686974591476987903138914000143782428038503095543331450831851291038344438724425914994830697378722000683257793071145628374926453527552838927283563028447272661419224834858360238262963218685958853100070861126751583933893264801327798929502833582760518238132715327461833301502318050738185822786430549424831793419667152452323382291004157331883470639195583587032926502184989809399509868950049682262635505541807421318515093632488540600517514628592604668079821211908469162838219497048341231552633514550423792454892774114633881948830592798705465408156175891653064315341737164433638446988796470593076486962075779838151266792331235377104385506103059693418223604380920590871940627708155126517810793746686633718926109248105561336600532840084266065478592732444552227773470765026262713430237861201175964504348737776309427664370183163218773170405825350166015521828555727953700006612614516521788320344754592992210439353437291557218603841328397153861382211024854189593065058128167608322802953643640725621688294375263774757116707944086736790219942674752288259966033135611330963392129320091372494958622117415716570067642100655926813777622202363281432201809238737703516329768105442222156112817512872301351550548786881403172457420353458421257857468353377974751252050434533666362688650514498481046649603707945996085984255766762662284050558645857388725010221498479229436377096259329384846863745725165868251526649711266939795095011157865468435151569754313391934959444482715287183681384809169369978395303617309569627747757575597981628138652119153756565809496394471545087730613955444214022856699775509742684279087638472047057076158831189958679158207019098750470765289326434549539859704961916031287757087379692272495003906386841786701047199786311154604705202209456947304886034638458413814791089942429969441363537657865791900714455610931382876990904801250288829170634299209976590887034110245947860436063042181980282007641696835858137297119464536912368104295192324733634536408977014237234090771183160071782822588078074364482887391990121565212151737386238269027515227617157820825567032389826592897083166237081657756005703013282364687452983684489184961738874924712031295585672437)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8478221264719350075082125777058782397737217452739217394403350034725594236971161023835227918806522,14185323849531036181217415293215449406503926587422173311317801082349211646865427567473133596290555,38182514110635902467477313016208920092192164515101396771705281548004604943259376299691336904068208108191755644412,4660951429520984171625702077187813509428924067095131184278747679598741248057566973492008248109160018227604989,63734712477580259089025193868646006803678508192712247310345510253937756405604419155859228277316106299340551728638,63734712477580259456160199323423364142423257581153386298667148854680857069180121243077367546531547463915241844223]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 14357729350689986494939339503487298026818424583026354063787078979479127412265960038953690160528122264089926919110285948605205688419574588209909922158102478447510899118593369738590256312871055978674983902616885178637527049484546964987511602495854910624365475707021489064713558649534291453759984156538466102355433294245931340908309642333044607005426654472802838256222453860945979827381944280366822208151470250017551139731240495687871523547797771612795511535901099613102868479955349559671117048336292044469717063035509560368882717935157794790797412047993483465383279390779931608860984726302088590280720553880232101550473324176421916711829947959407929957703800650713573158352733304115258040397582964518751309430188318067821841668770394606498711424781859910022654823037056324430613289694323689515205833281719980984090956239716656906785128370078149108816128144210874682659368189679813537114894732946485646551016645470905630507940791377848524168990777525216955650574364998611695058511989585839631548713161454402196147180382049597191501455438033148830360770429799578494614118244724151783671424067161894314815648132519965162056602042731037011415586172330960716720973932202864693104572507064205518654871987478646027793520064549309421110387401924544559883544385174933269754788132717980611632810280746772427310594800125597345328416878953467715607194959986478513845578746469027827442607914158158183006797395018613540625931573388808590121201761962949107873478715295560227541966532994721146860979141995963827407227207185716396734099091375543760835781101819188309174847493102772386123239039079271808190530601318452820322474731254696165422711644049081934880254347205152912505037734230607319206813285259094742762575332567057932737153612576456378983388390740918541396239225170762714903194630143571406711258164142347448451340114440688067354820516940472021609249943398057827659033671258520795093582114596663047315770863842441109437670490944536789707150988979846837410349074610821631643338923627224364431095076464142373335587478664542417084467313844741808430172389457440831861692017235883861703337621357319271036169615202002257899133600493286132490464478787659316539950195562309947356944702877394863465941807464646288006912335493987515007064937313316872008994479441811555665885696137601060484164296778325370262522885311060377706022686268806582507377713920296861773153983277606902932429761200010949721884946820495581155985194775425493163584807887932569090842038187430300825868809729365828941520829585470446993066838898831267255715331242655991904972814978755793397084567873419677999779608578649686610490557537595307954001648674765399887499641899198979572870039450589342181536614093382360355367836773183377928570986286727023165181442393424935568228890918933077638240566893521967922729234384)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8478221253777206430990607925630392407375035863953311891565683187634885550002153832644074987957787,8478221253777206482869083952768347206655437709764048844750695075298287294169727785309641518460445,8478221260740278516580776207547994547085944852208907586314805260321569468723450321663659612417566,8478221260739914243885266397326503693040587960533081196363001075988728663199930332045219830279847,69453588567981377486048909127460115069312152162252077877176962516516342311433893861692789395644591786,949721224271989559229462846129897306099059977648496701395050377259931961776867424160219362726143288520363,7780116269236138469207759635518354432745884345669540943506072101311005510679968255903905626131386879803764396,34401264526974030852446775298764463,312791155557608694683891754006598587738859035451013075095657748640254863354409119771731612356773501967728493602123441,38182514079275647453497180693995331720379644766845577536938732351970498458834682981240810025693075153775675682488,38182514110635082114935957788975774574729279592267052744890923394208174206484021604841053863771077785899352829642,949721224271899928152045374996387045945331484740203206257773035816063483460967105143737896576984933314252,8478221253777206430990607925630379242936842783240227082926732205745555037484678015559469990260429,8478221253777206430990607925630379242535108272175479514041241682660264386854127267113771781435086,69453588567981377486174890920550315089935809633610671887216531086550977180271925921634372011251838672,69453588600573953107585991845256133481678537793614802157659495213966187218495581495937632238429122257,562238001002689657040022092712697191118838384151219783767610823793439365033018093957762665405265054117586,568963797548948260651104474498193984692703725670940062696553129748928730833749932188249853716785428278995,7780116269235571097651343325902926901267283457088050763055621491791301253106342660170712730384895221174480596,69453588510942875082675064650224038608465628708745219780392239965068173169382249933391496756282371798,69453588510942877268207219320645270860721566146808808371245984425124735662915665474552717424696864471,5457542364940466148384213169491581542457488888442429714672407342122808358544982299806109238883885807853135534772346531544,1034939118256998089917843415537529993635988920865409178464870524470827250926688905599685603034,7780116269235571097651343325954801757245601112638212298850578422078451696759634923511020278768886001461997276,620620080775840645784935125687295118868049325140527578240352995941851116848677667248638019839973241279939878185971424,8367251914929596776180131848779150978244557809596795372281853319403989554479486369456491452664496100997181156,7780116269236138469207759756912924496886314077839338247763977249327172185332095121842638069354089616150474474,568963797248530267440306180720347894714697061336228514061747698892683656889991904443350689853709242969835,69453588567981377485908102327450898435608141672497627015562374135322942892278781213869615419419111148,568963797548903444366683998018266127183264881466605310334198377442567175965794246578519044917792751070958,41650076940159186809238124906237775638323841749454334102268457043936596647027374579406354274972022522062630901360880810831627,562238001002689657040022092717220761356882100953459323653263616441974754597682134596620733582606323527570,8478221253777206497690471375144820223684763460017667345180079830918214668829616914671202767843223,18418250380649432011517205115318176,69453588596499881154657607398106472341972360986567075127473977235236298641399098872237907216670240748,69453588567981377485974802190348232704241066731846517616150869726330332350437760675551193330102677486,69453588510942875629080341505186367249387714894857019801348121497602695438351254941307540289330720767]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 11940498594550625816587582695107801651723838698818175580357667557083262457859773173392707573599085042510134236994204063809772949819919667729649168482611159075273966062078033386814555311344579567650415081979123000433556906191345004647622294513076521233525018449027906225481682652537679042018441870096942857800820636301501748921927836678329130937308620608101499996074084674210560974302861773602396328795502265025179171430815912043880851524175952370336125322007118403717467324334201604296365688199801961703426384819434752774561502172595594169137045942891877834948312761515476374686726474589150101505021246364885783348794868989293888158959862973068559994092830648432982904752130303841495561503277103558327596181950029030641341831321537265045310813246287446292968239907549695929226769753671012277589588557582695856586406621759184385760738004999049262155383914860539025894528514811906270691544609307571028223900912756444465966557142675971007561559495242185400984171124122933476336049578208499469255897920360029881337210967214202630502771568969464167384198041151204510649099831026966021392174706157689004785072008786496842767033034065453382415304039436353281319689534129480045692826615658408429599955234599876561846698072731646812785811528212856308465346418853291716031501066630295380965667109682855781416001403295160563261392096684187151132329381128171656391357341672183618169234309094163472315839438785609053429734168521962396180598496766138952045074990797975299473993705180713031205423767445581158744965240080153471553120055814193966733526797793502013444353723374780941692082654177979647429941658328393386754582071575236034123643901479598296882797791637064735640945544010631430272406272026090223325773565188412714779876696624636216772262460461617689733761000395784726152897499220973576279687385524768794057919411283642396134627178000757343393985786131115350739887150468624303069264640908556159728040785577138644600629645527268049440059056265829133729016484311614371219756381977773541885633726968131046330715513987479004584979582608135324077561398148558492041373871424108994191838060783337011057631339146581647184544251936887345543444512345633948471592539284156510437425335858357195086031555959045615654180451075652278046339864580687163424432297578616808795465175734187550474272342378649316425395737463250128895859293146725241269969609471999993130544196918047508269335475427643666721365981563961898277385762857054541734818483310898628865902405709501878405854510784719095604984646182152582671137962742968927655014966361302890800575416295946698591478060173867970433848122937478999982272461729200915451028083167227841069556020016565651059319946616303608197881490698720764169415396751761517329527066182729148168569848199569356816846179177927658454108799364109123353830680801665344553156167889928303997816449909160716767207183154580677852238641047510125266393849851659202916775302010767614261433061932073065684985140007127167116290631197850853406444375444324269280311264685704776234830149946374116760982634321616927200241118417091356950078481910579126422721707170120073464388601243331835899297733947693303435396325818080420163690554585905911700543173217449877361031134)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [126335341539639330372074364507650872592663237919802151691978294876710603538556886576115972]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 261 s16 12288 (Replay.Compact.unpack 261 12288 158676761421999600751216530424011893470670960991425277734032358596166492668440763480287047596065580891337816887828195868531406871029835327138990504015913297296246928553467948412331704419940734740497516169803618416969018621211460631605478047208145403386969663860057518033165895809660867479007942164276491914835697310001697148445624474899028118921802369205132984848803246960141973027280573160433267625819098661459765402519088478045267208245590113132701913936325220835696431514860752868861283361004020606550799150146857478816789883401466202118002006705969750255889810543326518430338427557582028016396152011688151448827272511745371726416176289103231364387744080156168736558804130135312566322221387449210666683719036342666616710281224704535529285956334008939313602030598287217201354918974971236276884143573059678699090879329610230757202814161376571052642053551515202669905208391428589854151243888274723609158592895946729666000441223658649386602590328351058411788200407968744417852020768488287428110127866991473046426664835102626269053236826352614142561218242906014285916792764549372625162230013834272895681734299827471422985368558240477907959792321126882882420385034989035246208398795075463246154908718337243114996982845025638695895363936490048663415039065955085407793233460862084485552472424946756352668138159122235527143820462489619936720124832457609564006761891641040050752055668553071437134676821118657661493493068080147212525674521562152155522022851913269553364633774)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967235110406658242114929642214415772647840549401917265281032 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12548
  rw [show get s17 12548 = 32566525340634699967235110406658242114929642214415772647840549401917265281032 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967235110406658242114929642214415772647840549401917265281032)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b39 : f 39 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967235110406658242114929642214415772647840549401917265281032 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967235110406658242114929642214415772647840549401917265281032 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=72 ∨ z.val=79 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b39,b48,b49,b56,b60,b61,b63,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b39 b48 b49 b56 b60 b61 b63 b65 b76 b77 b84 b86 b112 b113 b125 b127
