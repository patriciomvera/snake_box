import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11545476112387) (leaf 643768717489364360317315907589)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4276485)))) (.fork (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 18143619719177))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 44535522664463) (leaf 4210959)))) (.fork (.fork (leaf 4292879) (leaf 44531361898509)) (.fork (leaf 44531361898505) (.fork (leaf 79715733987337) (leaf 79716807745551))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 79720028971023) (leaf 44531361882121)) (.fork (leaf 44532435656717) (.fork (leaf 44532435656713) (leaf 79716807745545)))) (.fork (.fork (leaf 79720029102097) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801122309)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 64327134912533)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 688339998553290462583100424198)) (.fork (leaf 48934106112023) (.fork (leaf 4210967) (leaf 4325655)))) (.fork (.fork (leaf 4342039) (leaf 48929945346057)) (.fork (leaf 18143619751945) (.fork (leaf 48929945329673) (leaf 48930482233353))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))) (.fork (.fork (leaf 693292363247137775041065943048) (.fork (leaf 35737953378329) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342041) (leaf 85214231765019)) (.fork (leaf 85218258296859) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 18143888236557) (.fork (leaf 51129237069845) (leaf 34636831121435))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4292895) (leaf 4325663)))) (.fork (.fork (leaf 4342047) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 18143888220177) (leaf 35736342732825))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 713101823203087120943374598160) (leaf 4342049)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 4210983) (leaf 4260135))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31338833174565) (leaf 57727112241189)) (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825)))) (.fork (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882))) (.fork (leaf 4292907) (.fork (leaf 95111044505643) (leaf 95110776053797))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 25841409253391) (leaf 61027123585067))) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 96211495673895))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61026049777679) (leaf 96214716899367)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (leaf 747749031476021552104815771662) (.fork (leaf 4210991) (leaf 4374831))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737)))) (.fork (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 63225610018867))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4210995) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 762606125262424593148619816980) (leaf 4227381))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 30239992635415) (leaf 100609005346839)))) (.fork (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 767577834835439091427274178582))) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 4210999))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297))) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (leaf 34638576115739) (.fork (leaf 35738222026797) (leaf 33539064504365))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244527)) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 69823350956087))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 34638307647519) (leaf 69823216672815)))) (.fork (.fork (leaf 69823216607263) (.fork (leaf 70927023349823) (leaf 35738356260897))) (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 802244386511814693861076803650) (leaf 4342085)))) (.fork (.fork (leaf 4391237) (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 817101480593356629586108497930))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879))) (.fork (leaf 4211023) (.fork (leaf 62127843434513) (leaf 831958574084535202057401466896))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227409) (leaf 4342097)) (.fork (leaf 4391249) (.fork (leaf 50033618231379) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 4325715) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 66528305946709) (leaf 4342101))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65426781003799) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 69826975096919) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 66526426882073) (leaf 66526426865689))) (.fork (leaf 851768033450251791294456725528) (.fork (leaf 851768033450251791294591041608) (leaf 4325721))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 47, 59, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342105) (leaf 67626206978075)) (.fork (leaf 50033349713947) (.fork (leaf 67626072629275) (leaf 68725718556701)))) (.fork (.fork (leaf 861672761804897222335639683100) (.fork (leaf 4342109) (leaf 69825498701911))) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 69825364353055))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287299617) (leaf 4366867)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)) (.fork (leaf 4391269) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 62129454227497))) (.fork (leaf 66528037642281) (.fork (leaf 70926621089897) (leaf 67627415068771))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 69826572574827) (leaf 62129856929839)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324271))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 70926084202601) (.fork (leaf 62129856913489) (leaf 62129722695761)))) (.fork (.fork (leaf 70926084186193) (.fork (leaf 70926084153425) (leaf 911196409186092209084383756336))) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 65428794531939))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 65428660183091) (.fork (leaf 68727597867123) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (.fork (leaf 68727329415221) (leaf 64329148440629))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 69827109511283))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 69826975031351) (.fork (leaf 926053502751125314043747418166) (leaf 70927023808631)))) (.fork (.fork (leaf 4211063) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (leaf 137997098901563) (.fork (leaf 137997233119347) (leaf 137997233119339))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4325757))) (.fork (leaf 70927023824959) (.fork (leaf 69827243729007) (leaf 69827243728959))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69826975227967) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4292991) (leaf 4325759))) (.fork (leaf 4358527) (.fork (leaf 4391295) (leaf 70927023841401))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808577) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70926889590897) (leaf 70926889590849))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 70926620958785))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 74225961426947) (leaf 89619258433539)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4571523) (leaf 77524764762243))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 108311895646339) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4538759)) (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 970595771292620742025836265480)))) (.fork (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4505993))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 131405532487823) (.fork (leaf 4456847) (leaf 4505999)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 79724190703633) (leaf 88520417943569))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117108525670533) (.fork (leaf 1000319631452539333066965942292) (leaf 4473237)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410))) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 121506572230797) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477)))) (.fork (.fork (leaf 4571549) (.fork (leaf 122606352326811) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407711) (leaf 106113677910161)) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 106113677893777)))) (.fork (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (leaf 141302345244833) (.fork (leaf 124805644050563) (leaf 124805778268291))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124806046703747) (leaf 1039938548413022026771641434148)) (.fork (leaf 4424101) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 1044890913106860332580175134758) (leaf 105015642808487))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 102816082665643))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390292525) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915459813421))) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424109) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4506031))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 106114751766673) (.fork (leaf 102816619585587) (leaf 133602945163315)))) (.fork (.fork (leaf 101717107957911) (.fork (leaf 135802102669367) (leaf 135802505322551))) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 123, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 123, 27] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)) (.fork (leaf 136905775063223) (.fork (leaf 4407735) (leaf 136902151184567)))) (.fork (.fork (leaf 1089462195056333738122914496568) (.fork (leaf 1089462194798065810292098662456) (leaf 4473273))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84, 76, 124, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 139100906021037) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015911309487) (leaf 1104319288879598739917588643902)) (.fork (leaf 4407743) (.fork (leaf 4555199) (leaf 106115691389089)))) (.fork (.fork (leaf 106115691323553) (.fork (leaf 106115557171361) (leaf 106115288670369))) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108040132263515553860) (leaf 114912724066501))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506053) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 118211393151111) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587975) (leaf 128106595147913)) (.fork (leaf 128107668906181) (.fork (leaf 119310502109321) (leaf 128106595131529)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 121509793849541)))) (.fork (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981)))) (.fork (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)))) (.fork (.fork (leaf 4407759) (leaf 4506063)) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 114912858316945))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085573321) (leaf 114912858284177)) (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234))) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 119311441764563) (leaf 4407763))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 135804116164807) (leaf 135804653068487))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135804653068375) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))) (.fork (.fork (leaf 1163737994057491022557568614550) (.fork (leaf 123710025179351) (leaf 4407767))) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 123709622509769))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697)))) (.fork (.fork (leaf 136904298930377) (leaf 122610379350171)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003676356763))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 120410684874907) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 123709890977997) (leaf 139103322218715)))) (.fork (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103053717709) (leaf 139103053717661)) (.fork (leaf 141304224555229) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375))) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 4407775) (leaf 4489695))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587999) (leaf 141302345441441)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 129208120270947)))) (.fork (.fork (leaf 133606166782051) (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 134705544192197)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 135805190037703) (leaf 135805190037671))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014)) (.fork (leaf 4473319) (.fork (leaf 4506087) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 1208304440598833875863278518376) (leaf 4473321))) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 129207851638955) (leaf 139104127639725)) (.fork (leaf 130307900154029) (.fork (leaf 139104396091565) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 131407411798191))) (.fork (leaf 131407143362735) (.fork (leaf 1223161534459014884902751813742) (leaf 1223161534459014884902752075886))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4530727) (leaf 135806129692899)))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716307)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344083) (leaf 139104933028083))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 136905641205973) (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092)))) (.fork (.fork (leaf 141304224751861) (.fork (leaf 4424181) (leaf 4555253))) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 136905775440087))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 1242968575382764907675556167798) (.fork (leaf 1242968575382764907675556429942) (leaf 4407799)))) (.fork (.fork (leaf 141303956300021) (.fork (leaf 136905775554745) (leaf 136905641238713))) (.fork (leaf 136905641107641) (.fork (leaf 141303956185273) (leaf 1247920940039696207939779362936))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4432411) (leaf 141304224751841)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686305) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 1267728283084220674327277207680) (leaf 4489729))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1531963)))) (.fork (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1794139)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 137998441078801))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117109733105711) (leaf 138000454344751)) (.fork (leaf 117110001541171) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 11677319179))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12885426187))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 22 41 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 41 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 11 0 (by decide)),⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12886040640) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672))))) :=
  ⟨⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 41 0 (by decide)),⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩,⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (leaf 13087408144) (.fork (leaf 112159850332176) (leaf 113259361976336))))) :=
  ⟨⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩,⟨(jointC h 7 0 32 1 (by decide)),⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 10201751576)))) (.fork (.fork (leaf 1204259) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 1204291))))) :=
  ⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩,⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16644202616)))) (.fork (.fork (leaf 16912638076) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) :=
  ⟨⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 136349643374616))) (.fork (leaf 138548666662936) (.fork (leaf 11677319203) (leaf 12080021539))))) :=
  ⟨⟨⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩⟩,⟨(jointC h 11 0 61 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362632278))))) :=
  ⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))))) :=
  ⟨⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117659421818926) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))))) :=
  ⟨⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 112162400469046) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 136351656640566))) (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 13087801408))))) :=
  ⟨⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩,⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 136352327729216)))) (.fork (.fork (leaf 138551351017536) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 13825065027) (.fork (leaf 14227767363) (leaf 14228676692))))) :=
  ⟨⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 61 0 (by decide)),⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14362894422) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 136353133035596) (.fork (leaf 138552156323916) (leaf 116562057658446))))) :=
  ⟨⟨⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 38 0 (by decide)),⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩,⟨(jointC h 37 0 59 0 (by decide)),⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117661569302606) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 117661971955796) (leaf 136353669906516)))) (.fork (.fork (leaf 138552693194836) (.fork (leaf 136353804124246) (leaf 138552827412566))) (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2301963))))) :=
  ⟨⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩,⟨(jointC h 59 0 61 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (.fork (leaf 2629643) (leaf 3022859)))) (.fork (.fork (leaf 3088395) (.fork (leaf 3285131) (leaf 3530891))) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743883))))) :=
  ⟨⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 21 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3940363) (.fork (leaf 3940491) (leaf 4136971)))) (.fork (.fork (leaf 4137099) (leaf 4169867)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 20737818640))))) :=
  ⟨⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 0 47 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543125008) (leaf 22482649104)) (.fork (leaf 22885302288) (.fork (leaf 24764350480) (leaf 25301221392)))) (.fork (.fork (leaf 28925100048) (.fork (leaf 30133059600) (leaf 30669930512))) (.fork (leaf 30938365968) (.fork (leaf 31475236880) (leaf 32280543248))))) :=
  ⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 38 0 (by decide))⟩,⟨(endpointC h 7 0 41 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 22 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩⟩,⟨(endpointC h 7 0 37 1 (by decide)),⟨(endpointC h 7 0 41 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891155984) (leaf 34159591440)) (.fork (leaf 2236563) (.fork (leaf 2302099) (leaf 2433171)))) (.fork (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 2810003))) (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))))) :=
  ⟨⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 42 0 (by decide))⟩⟩,⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3137683) (leaf 3285139)) (.fork (leaf 3530899) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (leaf 3842195) (.fork (leaf 3940499) (leaf 4137107))) (.fork (leaf 17516658712) (.fork (leaf 18321965080) (leaf 19932577816))))) :=
  ⟨⟨⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 22 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩,⟨(endpointC h 11 0 1 0 (by decide)),⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20201013272) (leaf 20335231000)) (.fork (leaf 20737884184) (.fork (leaf 21543190552) (leaf 22482714648)))) (.fork (.fork (leaf 23019585560) (.fork (leaf 24764416024) (leaf 25301286936))) (.fork (leaf 25569722392) (.fork (leaf 25703940120) (leaf 26911899672))))) :=
  ⟨⟨⟨(endpointC h 11 0 21 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 25 0 (by decide)),⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 42 0 (by decide)),⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩⟩,⟨(endpointC h 11 0 61 0 (by decide)),⟨(endpointC h 11 0 62 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925165592) (leaf 30133125144)) (.fork (leaf 30669996056) (.fork (leaf 30938431512) (leaf 31072649240)))) (.fork (.fork (leaf 32280608792) (.fork (leaf 32683261976) (leaf 33891221528))) (.fork (leaf 34159656984) (.fork (leaf 2236451) (leaf 2302115))))) :=
  ⟨⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩,⟨(endpointC h 11 0 35 1 (by decide)),⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 47 1 (by decide)),⟨(endpointC h 11 0 50 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩⟩,⟨(endpointC h 11 0 61 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3022883)))) (.fork (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3088547))) (.fork (leaf 3285155) (.fork (leaf 3514531) (leaf 3530915))))) :=
  ⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3743907) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 3940387) (.fork (leaf 3940515) (leaf 4136995))) (.fork (leaf 4137123) (.fork (leaf 4169891) (leaf 18322145326))))) :=
  ⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 47 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859016238) (leaf 19932758062)) (.fork (leaf 20738064430) (.fork (leaf 21543370798) (leaf 24764596270)))) (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 30133305390) (.fork (leaf 30670176302) (leaf 30938611758))))) :=
  ⟨⟨⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 25 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280789038) (leaf 33891401774)) (.fork (leaf 34159837230) (.fork (leaf 18322194484) (leaf 18859065396)))) (.fork (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956))) (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 25569951796))))) :=
  ⟨⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 22 0 61 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25704169524) (leaf 26912129076)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30670225460)))) (.fork (.fork (leaf 30938660916) (.fork (leaf 31072878644) (leaf 32280838196))) (.fork (leaf 33891450932) (.fork (leaf 34159886388) (leaf 18322210870))))) :=
  ⟨⟨⟨(endpointC h 25 0 62 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 38 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩,⟨(endpointC h 25 0 59 1 (by decide)),⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859081782) (leaf 19932823606)) (.fork (leaf 20738129974) (.fork (leaf 21543436342) (leaf 26912145462)))) (.fork (.fork (leaf 30133370934) (.fork (leaf 30670241846) (leaf 30938677302))) (.fork (leaf 32280854582) (.fork (leaf 34159902774) (leaf 18322292800))))) :=
  ⟨⟨⟨(endpointC h 26 0 11 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩,⟨(endpointC h 26 0 25 0 (by decide)),⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩,⟨(endpointC h 26 0 47 1 (by decide)),⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20335558720) (.fork (leaf 20738211904) (leaf 20872429632)))) (.fork (.fork (leaf 22483042368) (.fork (leaf 24764743744) (leaf 25301614656))) (.fork (leaf 25570050112) (.fork (leaf 25704267840) (leaf 26912227392))))) :=
  ⟨⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 38 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩,⟨(endpointC h 31 0 61 0 (by decide)),⟨(endpointC h 31 0 62 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925493312) (leaf 30670323776)) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31475630144)))) (.fork (.fork (leaf 32280936512) (.fork (leaf 33891549248) (leaf 34159984704))) (.fork (leaf 2236483) (.fork (leaf 2302147) (leaf 2433091))))) :=
  ⟨⟨⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 37 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 47 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433219) (leaf 2531395)) (.fork (leaf 2629699) (.fork (leaf 3022915) (leaf 3088451)))) (.fork (.fork (leaf 3285187) (.fork (leaf 3530947) (leaf 3678275))) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3776579))))) :=
  ⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776707) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4137155) (leaf 4169923)))) (.fork (.fork (leaf 18322391116) (.fork (leaf 18859262028) (leaf 19933003852))) (.fork (leaf 20335657036) (.fork (leaf 20738310220) (leaf 20872527948))))) :=
  ⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 7 0 (by decide)),⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩⟩,⟨(endpointC h 37 0 22 0 (by decide)),⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543616588) (leaf 22483140684)) (.fork (leaf 22885793868) (.fork (leaf 24764842060) (leaf 25301712972)))) (.fork (.fork (leaf 26912325708) (leaf 28925591628)) (.fork (leaf 30133551180) (.fork (leaf 30670422092) (leaf 32281034828))))) :=
  ⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 38 0 (by decide))⟩,⟨(endpointC h 37 0 41 0 (by decide)),⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),⟨(endpointC h 37 0 35 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18859278414) (.fork (leaf 19933020238) (leaf 20738326606)))) (.fork (.fork (leaf 21543632974) (.fork (leaf 24764858446) (leaf 25570164814))) (.fork (leaf 25704382542) (.fork (leaf 26912342094) (leaf 30133567566))))) :=
  ⟨⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩,⟨(endpointC h 38 0 11 0 (by decide)),⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩,⟨(endpointC h 38 0 62 0 (by decide)),⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938873934) (leaf 32281051214)) (.fork (leaf 33891663950) (.fork (leaf 34160099406) (leaf 18322456660)))) (.fork (.fork (leaf 18859327572) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (leaf 24764907604) (.fork (leaf 25301778516) (leaf 25570213972))))) :=
  ⟨⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 11 0 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912391252) (leaf 28925657172)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 32281100372)))) (.fork (.fork (leaf 33891713108) (.fork (leaf 34160148564) (leaf 18322473046))) (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 24764923990))))) :=
  ⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 22 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 59 1 (by decide)),⟨(endpointC h 41 0 61 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩,⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25704448086) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 30670504022) (leaf 30938939478)))) (.fork (.fork (leaf 32281116758) (.fork (leaf 17517445240) (leaf 18322751608))) (.fork (leaf 18859622520) (.fork (leaf 19933364344) (leaf 20336017528))))) :=
  ⟨⟨⟨(endpointC h 42 0 62 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 35 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 47 1 (by decide)),⟨(endpointC h 59 0 1 0 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩,⟨(endpointC h 59 0 11 0 (by decide)),⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738670712) (leaf 20872888440)) (.fork (leaf 21543977080) (.fork (leaf 22483501176) (leaf 22886154360)))) (.fork (.fork (leaf 23959896184) (.fork (leaf 24765202552) (leaf 25302073464))) (.fork (leaf 25570508920) (.fork (leaf 25704726648) (leaf 26912686200))))) :=
  ⟨⟨⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 26 0 (by decide))⟩,⟨(endpointC h 59 0 31 0 (by decide)),⟨(endpointC h 59 0 38 0 (by decide)),(endpointC h 59 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 49 0 (by decide)),⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 59 0 (by decide))⟩⟩,⟨(endpointC h 59 0 61 0 (by decide)),⟨(endpointC h 59 0 62 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925952120) (leaf 30133911672)) (.fork (leaf 30670782584) (.fork (leaf 30939218040) (leaf 32281395320)))) (.fork (.fork (leaf 34160443512) (.fork (leaf 18322784380) (leaf 18859655292))) (.fork (leaf 19933397116) (.fork (leaf 20336050300) (leaf 20738703484))))) :=
  ⟨⟨⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩,⟨(endpointC h 59 0 35 1 (by decide)),⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 61 1 (by decide)),⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩⟩,⟨(endpointC h 61 0 19 0 (by decide)),⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21544009852) (leaf 22483533948)) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 26912718972)))) (.fork (.fork (leaf 28925984892) (.fork (leaf 30133944444) (leaf 30670815356))) (.fork (leaf 30939250812) (.fork (leaf 32281428092) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩,⟨(endpointC h 61 0 55 0 (by decide)),⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩⟩,⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 643768717489364360317315907589)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4276485)))) (.fork (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))))) (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 18143619719177))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 44535522664463) (leaf 4210959)))) (.fork (.fork (leaf 4292879) (leaf 44531361898509)) (.fork (leaf 44531361898505) (.fork (leaf 79715733987337) (leaf 79716807745551))))) (.fork (.fork (.fork (leaf 79720028971023) (leaf 44531361882121)) (.fork (leaf 44532435656717) (.fork (leaf 44532435656713) (leaf 79716807745545)))) (.fork (.fork (leaf 79720029102097) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))))) (.fork (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801122309)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 64327134912533)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 688339998553290462583100424198)) (.fork (leaf 48934106112023) (.fork (leaf 4210967) (leaf 4325655)))) (.fork (.fork (leaf 4342039) (leaf 48929945346057)) (.fork (leaf 18143619751945) (.fork (leaf 48929945329673) (leaf 48930482233353))))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))) (.fork (.fork (leaf 693292363247137775041065943048) (.fork (leaf 35737953378329) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 85214231765019)) (.fork (leaf 85218258296859) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 18143888236557) (.fork (leaf 51129237069845) (leaf 34636831121435))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4292895) (leaf 4325663)))) (.fork (.fork (leaf 4342047) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 18143888220177) (leaf 35736342732825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 713101823203087120943374598160) (leaf 4342049)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 4210983) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 31338833174565) (leaf 57727112241189)) (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825)))) (.fork (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882))) (.fork (leaf 4292907) (.fork (leaf 95111044505643) (leaf 95110776053797))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))))) (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 25841409253391) (leaf 61027123585067))) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 96211495673895)))))) (.fork (.fork (.fork (.fork (leaf 61026049777679) (leaf 96214716899367)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (leaf 747749031476021552104815771662) (.fork (leaf 4210991) (leaf 4374831))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737)))) (.fork (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 63225610018867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4210995) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 762606125262424593148619816980) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 30239992635415) (leaf 100609005346839)))) (.fork (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 767577834835439091427274178582))) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297))) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (leaf 34638576115739) (.fork (leaf 35738222026797) (leaf 33539064504365)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244527)) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 34638307647519) (leaf 69823216672815)))) (.fork (.fork (leaf 69823216607263) (.fork (leaf 70927023349823) (leaf 35738356260897))) (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 802244386511814693861076803650) (leaf 4342085)))) (.fork (.fork (leaf 4391237) (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 817101480593356629586108497930))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879))) (.fork (leaf 4211023) (.fork (leaf 62127843434513) (leaf 831958574084535202057401466896))))) (.fork (.fork (.fork (leaf 4227409) (leaf 4342097)) (.fork (leaf 4391249) (.fork (leaf 50033618231379) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 4325715) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 66528305946709) (leaf 4342101)))))) (.fork (.fork (.fork (.fork (leaf 65426781003799) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 69826975096919) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 66526426882073) (leaf 66526426865689))) (.fork (leaf 851768033450251791294456725528) (.fork (leaf 851768033450251791294591041608) (leaf 4325721))))) (.fork (.fork (.fork (leaf 4342105) (leaf 67626206978075)) (.fork (leaf 50033349713947) (.fork (leaf 67626072629275) (leaf 68725718556701)))) (.fork (.fork (leaf 861672761804897222335639683100) (.fork (leaf 4342109) (leaf 69825498701911))) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 69825364353055)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332287299617) (leaf 4366867)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)) (.fork (leaf 4391269) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 62129454227497))) (.fork (leaf 66528037642281) (.fork (leaf 70926621089897) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 69826572574827) (leaf 62129856929839)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324271))))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 70926084202601) (.fork (leaf 62129856913489) (leaf 62129722695761)))) (.fork (.fork (leaf 70926084186193) (.fork (leaf 70926084153425) (leaf 911196409186092209084383756336))) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))))))) (.fork (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 65428794531939))))) (.fork (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 65428660183091) (.fork (leaf 68727597867123) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (.fork (leaf 68727329415221) (leaf 64329148440629))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 69827109511283))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 69826975031351) (.fork (leaf 926053502751125314043747418166) (leaf 70927023808631)))) (.fork (.fork (leaf 4211063) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (leaf 137997098901563) (.fork (leaf 137997233119347) (leaf 137997233119339)))))) (.fork (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4325757))) (.fork (leaf 70927023824959) (.fork (leaf 69827243729007) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69826975227967) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4292991) (leaf 4325759))) (.fork (leaf 4358527) (.fork (leaf 4391295) (leaf 70927023841401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808577) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70926889590897) (leaf 70926889590849))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 74225961426947) (leaf 89619258433539)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4571523) (leaf 77524764762243)))))) (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 108311895646339) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4538759)) (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 970595771292620742025836265480)))) (.fork (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4505993))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 131405532487823) (.fork (leaf 4456847) (leaf 4505999)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 79724190703633) (leaf 88520417943569))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117108525670533) (.fork (leaf 1000319631452539333066965942292) (leaf 4473237)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410))) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 121506572230797) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477)))) (.fork (.fork (leaf 4571549) (.fork (leaf 122606352326811) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (leaf 4407711) (leaf 106113677910161)) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 106113677893777)))) (.fork (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (leaf 141302345244833) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 1039938548413022026771641434148)) (.fork (leaf 4424101) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 1044890913106860332580175134758) (leaf 105015642808487))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915459813421))) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4506031))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 106114751766673) (.fork (leaf 102816619585587) (leaf 133602945163315)))) (.fork (.fork (leaf 101717107957911) (.fork (leaf 135802102669367) (leaf 135802505322551))) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))))) (.fork (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)) (.fork (leaf 136905775063223) (.fork (leaf 4407735) (leaf 136902151184567)))) (.fork (.fork (leaf 1089462195056333738122914496568) (.fork (leaf 1089462194798065810292098662456) (leaf 4473273))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 139100906021037) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015911309487) (leaf 1104319288879598739917588643902)) (.fork (leaf 4407743) (.fork (leaf 4555199) (leaf 106115691389089)))) (.fork (.fork (leaf 106115691323553) (.fork (leaf 106115557171361) (leaf 106115288670369))) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108040132263515553860) (leaf 114912724066501))))) (.fork (.fork (.fork (leaf 4506053) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 118211393151111) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587975) (leaf 128106595147913)) (.fork (leaf 128107668906181) (.fork (leaf 119310502109321) (leaf 128106595131529)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 121509793849541)))) (.fork (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981)))) (.fork (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)))) (.fork (.fork (leaf 4407759) (leaf 4506063)) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 114912858284177)) (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234))) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 119311441764563) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 135804116164807) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 135804653068375) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))) (.fork (.fork (leaf 1163737994057491022557568614550) (.fork (leaf 123710025179351) (leaf 4407767))) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 123709622509769)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697)))) (.fork (.fork (leaf 136904298930377) (leaf 122610379350171)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 120410684874907) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 123709890977997) (leaf 139103322218715)))) (.fork (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 139103053717661)) (.fork (leaf 141304224555229) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375))) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 4407775) (leaf 4489695))))) (.fork (.fork (.fork (leaf 4587999) (leaf 141302345441441)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 129208120270947)))) (.fork (.fork (leaf 133606166782051) (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 134705544192197)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014)) (.fork (leaf 4473319) (.fork (leaf 4506087) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 1208304440598833875863278518376) (leaf 4473321))) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 139104127639725)) (.fork (leaf 130307900154029) (.fork (leaf 139104396091565) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 131407411798191))) (.fork (leaf 131407143362735) (.fork (leaf 1223161534459014884902751813742) (leaf 1223161534459014884902752075886))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4530727) (leaf 135806129692899)))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716307)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344083) (leaf 139104933028083))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 136905641205973) (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092)))) (.fork (.fork (leaf 141304224751861) (.fork (leaf 4424181) (leaf 4555253))) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 1242968575382764907675556167798) (.fork (leaf 1242968575382764907675556429942) (leaf 4407799)))) (.fork (.fork (leaf 141303956300021) (.fork (leaf 136905775554745) (leaf 136905641238713))) (.fork (leaf 136905641107641) (.fork (leaf 141303956185273) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4432411) (leaf 141304224751841)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686305) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 1267728283084220674327277207680) (leaf 4489729)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1531963)))) (.fork (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1794139)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 137998441078801)))))) (.fork (.fork (.fork (.fork (leaf 117109733105711) (leaf 138000454344751)) (.fork (leaf 117110001541171) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 11677319179))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12885426187))))) (.fork (.fork (.fork (leaf 12886040640) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (leaf 13087408144) (.fork (leaf 112159850332176) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 10201751576)))) (.fork (.fork (leaf 1204259) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 1204291)))))) (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16644202616)))) (.fork (.fork (leaf 16912638076) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 136349643374616))) (.fork (leaf 138548666662936) (.fork (leaf 11677319203) (leaf 12080021539)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362632278))))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 112162400469046) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 136351656640566))) (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 13087801408))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 136352327729216)))) (.fork (.fork (leaf 138551351017536) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 13825065027) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 136353133035596) (.fork (leaf 138552156323916) (leaf 116562057658446)))))) (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 117661971955796) (leaf 136353669906516)))) (.fork (.fork (leaf 138552693194836) (.fork (leaf 136353804124246) (leaf 138552827412566))) (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2301963))))) (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (.fork (leaf 2629643) (leaf 3022859)))) (.fork (.fork (leaf 3088395) (.fork (leaf 3285131) (leaf 3530891))) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743883)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3940363) (.fork (leaf 3940491) (leaf 4136971)))) (.fork (.fork (leaf 4137099) (leaf 4169867)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 20737818640))))) (.fork (.fork (.fork (leaf 21543125008) (leaf 22482649104)) (.fork (leaf 22885302288) (.fork (leaf 24764350480) (leaf 25301221392)))) (.fork (.fork (leaf 28925100048) (.fork (leaf 30133059600) (leaf 30669930512))) (.fork (leaf 30938365968) (.fork (leaf 31475236880) (leaf 32280543248)))))) (.fork (.fork (.fork (.fork (leaf 33891155984) (leaf 34159591440)) (.fork (leaf 2236563) (.fork (leaf 2302099) (leaf 2433171)))) (.fork (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 2810003))) (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3137683) (leaf 3285139)) (.fork (leaf 3530899) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (leaf 3842195) (.fork (leaf 3940499) (leaf 4137107))) (.fork (leaf 17516658712) (.fork (leaf 18321965080) (leaf 19932577816))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20201013272) (leaf 20335231000)) (.fork (leaf 20737884184) (.fork (leaf 21543190552) (leaf 22482714648)))) (.fork (.fork (leaf 23019585560) (.fork (leaf 24764416024) (leaf 25301286936))) (.fork (leaf 25569722392) (.fork (leaf 25703940120) (leaf 26911899672))))) (.fork (.fork (.fork (leaf 28925165592) (leaf 30133125144)) (.fork (leaf 30669996056) (.fork (leaf 30938431512) (leaf 31072649240)))) (.fork (.fork (leaf 32280608792) (.fork (leaf 32683261976) (leaf 33891221528))) (.fork (leaf 34159656984) (.fork (leaf 2236451) (leaf 2302115)))))) (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3022883)))) (.fork (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3088547))) (.fork (leaf 3285155) (.fork (leaf 3514531) (leaf 3530915))))) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3743907) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 3940387) (.fork (leaf 3940515) (leaf 4136995))) (.fork (leaf 4137123) (.fork (leaf 4169891) (leaf 18322145326))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18859016238) (leaf 19932758062)) (.fork (leaf 20738064430) (.fork (leaf 21543370798) (leaf 24764596270)))) (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 30133305390) (.fork (leaf 30670176302) (leaf 30938611758))))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33891401774)) (.fork (leaf 34159837230) (.fork (leaf 18322194484) (leaf 18859065396)))) (.fork (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956))) (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 25569951796)))))) (.fork (.fork (.fork (.fork (leaf 25704169524) (leaf 26912129076)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30670225460)))) (.fork (.fork (leaf 30938660916) (.fork (leaf 31072878644) (leaf 32280838196))) (.fork (leaf 33891450932) (.fork (leaf 34159886388) (leaf 18322210870))))) (.fork (.fork (.fork (leaf 18859081782) (leaf 19932823606)) (.fork (leaf 20738129974) (.fork (leaf 21543436342) (leaf 26912145462)))) (.fork (.fork (leaf 30133370934) (.fork (leaf 30670241846) (leaf 30938677302))) (.fork (leaf 32280854582) (.fork (leaf 34159902774) (leaf 18322292800))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20335558720) (.fork (leaf 20738211904) (leaf 20872429632)))) (.fork (.fork (leaf 22483042368) (.fork (leaf 24764743744) (leaf 25301614656))) (.fork (leaf 25570050112) (.fork (leaf 25704267840) (leaf 26912227392))))) (.fork (.fork (.fork (leaf 28925493312) (leaf 30670323776)) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31475630144)))) (.fork (.fork (leaf 32280936512) (.fork (leaf 33891549248) (leaf 34159984704))) (.fork (leaf 2236483) (.fork (leaf 2302147) (leaf 2433091)))))) (.fork (.fork (.fork (.fork (leaf 2433219) (leaf 2531395)) (.fork (leaf 2629699) (.fork (leaf 3022915) (leaf 3088451)))) (.fork (.fork (leaf 3285187) (.fork (leaf 3530947) (leaf 3678275))) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3776579))))) (.fork (.fork (.fork (leaf 3776707) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4137155) (leaf 4169923)))) (.fork (.fork (leaf 18322391116) (.fork (leaf 18859262028) (leaf 19933003852))) (.fork (leaf 20335657036) (.fork (leaf 20738310220) (leaf 20872527948)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 22483140684)) (.fork (leaf 22885793868) (.fork (leaf 24764842060) (leaf 25301712972)))) (.fork (.fork (leaf 26912325708) (leaf 28925591628)) (.fork (leaf 30133551180) (.fork (leaf 30670422092) (leaf 32281034828))))) (.fork (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18859278414) (.fork (leaf 19933020238) (leaf 20738326606)))) (.fork (.fork (leaf 21543632974) (.fork (leaf 24764858446) (leaf 25570164814))) (.fork (leaf 25704382542) (.fork (leaf 26912342094) (leaf 30133567566)))))) (.fork (.fork (.fork (.fork (leaf 30938873934) (leaf 32281051214)) (.fork (leaf 33891663950) (.fork (leaf 34160099406) (leaf 18322456660)))) (.fork (.fork (leaf 18859327572) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (leaf 24764907604) (.fork (leaf 25301778516) (leaf 25570213972))))) (.fork (.fork (.fork (leaf 26912391252) (leaf 28925657172)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 32281100372)))) (.fork (.fork (leaf 33891713108) (.fork (leaf 34160148564) (leaf 18322473046))) (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 24764923990))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25704448086) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 30670504022) (leaf 30938939478)))) (.fork (.fork (leaf 32281116758) (.fork (leaf 17517445240) (leaf 18322751608))) (.fork (leaf 18859622520) (.fork (leaf 19933364344) (leaf 20336017528))))) (.fork (.fork (.fork (leaf 20738670712) (leaf 20872888440)) (.fork (leaf 21543977080) (.fork (leaf 22483501176) (leaf 22886154360)))) (.fork (.fork (leaf 23959896184) (.fork (leaf 24765202552) (leaf 25302073464))) (.fork (leaf 25570508920) (.fork (leaf 25704726648) (leaf 26912686200)))))) (.fork (.fork (.fork (.fork (leaf 28925952120) (leaf 30133911672)) (.fork (leaf 30670782584) (.fork (leaf 30939218040) (leaf 32281395320)))) (.fork (.fork (leaf 34160443512) (.fork (leaf 18322784380) (leaf 18859655292))) (.fork (leaf 19933397116) (.fork (leaf 20336050300) (leaf 20738703484))))) (.fork (.fork (.fork (leaf 21544009852) (leaf 22483533948)) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 26912718972)))) (.fork (.fork (leaf 28925984892) (.fork (leaf 30133944444) (leaf 30670815356))) (.fork (leaf 30939250812) (.fork (leaf 32281428092) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,304679413665081591523086338,29856974738307892275596510602104836,249914984625692740376979467474434691077,244597423605448176702958263867608043531,244597423605448176703030374238472605711,36348583872420101510567642270797845,249914984625695158228834904699001540631,337644682622688423273183280481670402072,337644439144631823594504201035474407450,200727545178449032575217684647669960733,3644649027684030516660369002526,186104251986542214890497141950568992799,186104251976636276724538841696007622689,305741587804228498985678562294759821346,186104251986539797038821883895200616483,43974660955555465882030788471492644,204715715923834479875035254791665913895,22717804197570936019325552790081580,2228539930171862519384753442865,1677031148742581712167152302959373020729394,2795589178279578608743152335584827031729545696354209435702,38944762041267400733681391961641017,252573765135816230549585931142220648506,42512821916204311943080085215842363,180786690887057399296261342489443831869,180786690887057399296261375476134842431,4536095224758256227553485590592,32886730854116157514563312765433374896712696565828,334986226631124635566015799560618381381,33207904784008811515976,265862476152207873676006382408867254345,38944762046103104174287087970193484,22717804196366732980586534314741840,204715716399240931661029344854877540434,43567269502090665129625028923592788,186104251986542214742670987781759832150,16876876378826627694029421226233981,196739373710084838569004015051107209342,4753999269073820604872522731647,22717804196366732980586532435136641,3169205089899514502266808701058,139864739971,204715715240452891677689824394535899268,140940972165,145237708934,143085244551,110339657865,3644650234838908657026756776074,2439314167801031911181859215795346656301197,337644439194149424428049649083057311888,3644650234838908665822849798289,252573765135816230549585931148931764370,24989711405599679413259709092335764,147387617429,42269670743487100654289191162679447,310727143257405572244050072,29856974738307892383682901658996889,2951377208353343733151826251930,146314006683,139865002140,136650199198,20122051957483014270628282619662496,212692057483959033993285391561339703457,212692057414605377573633345066795798690,272040336582231908244263075,129667797157,146312695974,3644632100508856551023087980711,101030090274871637800221066389944144040,310722420152270789985177770,304677643984648196863725740,232140323415797669238149294,28337441763843861024944,47375869029320258097329,212692057929625910616795628322530791611,6154882267793533346930356730734165266135311712500276596926,2206991148294064896001969964121238533673771585601999573183,25962752021863400093065534578921680,149555756648164217603917585302890516690,36348613611995264012430942070116565,1644360053834124851057981014944967000494295,196739374185455023761037313553412002014,24016036828635119678110564402598112,265862232723678548598829126245079847138,204715715834702797636837746145349112048,112546911607397776044286712184767738778019303297302,27499590770398848392087193344781086584108820920747506966642229875770429743,196739374353883778023159022993400926593,1611688954707015909566456712245478370316688,3424326293572080415915460761591044223781995292037336536796133728752041,757359292886537017430282625242865570970954195145101742,209004190203027195483829063202642501465242642108880671530757198277,2228559265015226225293975261642,30831758462400725410223732161384916,265862476172014914599720371987679810021,229802647526952818828635997061807613123360821916304164768196930198982787076589,33207904784008811516398,231609027565646072836813234696051013946798954734612588999888076247275558670842,53009186757184922584591135988818218240649761731691849189214999745201967615]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 189886603631456580818668711706858435682461320467944392515390642313965610104697064713250000615137607193103293083942973413453885292575620507830841292731944975025643342810494831102421678866583467338508822428796311148440781733228384405871594054829902819104192244141101611604097931739036353326250764388970200047089223553046506881335446463113439621895086565591022991982835934890364207109991927766947439697461300574056308828747732330246388534684405797675812666668440052650053374438920044680604911926399020993013467439583154712556046848122226212116635080246499139792579658895757398607876228880658726978488836664841384073925686600423261338000900906418611032722632645639267904250493845490855870076679886554223933132677160088769781673428146182952049695128798928586619684269674872908488682507349584293141883791674376546958318369030129793416909622260506966656881793421900262646277062153951173939170697862841638582483059343855992499697876087080796785143682558968040893543685517758972630729394457095192034096467918324587809623205871773005692794970235917799399994918665122236734007656043966671121766223087246915390964784803959645264469478302776465845554126740097321042518844997161929072024089528603979622589423738411371312276647920489271014618520479297448319168335392051118340018641548803188998364216349981182217744962928002307794561099195324480876400173339616453966010309321800798532305189802963139464626883829715386275346168159191193475494101415816880534040082537213226493472841290044668768282193174146528576760687995544450535357233264600572836093645676178802798830413930727140524266167249591848777974063475211277697582270795906690036031999642843237230141939866299881224186811118904169385759172255765984105678189769641042224976875278610936442302631802824573962274371020381735314094251891480173734238241968783075258404609631766906421264190145099777256857655235646287867680593899517827756365449020048006272322828845226573208803597134313343989652424955661354665242774083864305852901112937164385026977414950130072482898361655664420527970484613251507556800222559469257280051996571404863503697487916777724635410588466662154565170679978150837637125055129963429840318214221295995186974092110221802954184184024577261032910613531054755131220526643575961586444033187082478470404520166266775849470051258343176763443297602998372383140692243815081916333637734297396150758583819508032894547996834128635241004364744602916243185964502589852618903122637420955012127661901064444224694502058834752036618319231830086498747789849870255374875755739729923207684522227339549944299579765169523592733109583016542727167848865388596023118674166348440490462440744016137722087983540759414591282230142547229636499234331026779485257061349624889523164765161811960678734725046356806598985963663283801209205827088249879188707771008772434659400899098213112045894288654733192602338080643386472902032244304565997202124523063821700300691423843082141995557199723775598919232495464270442305533599344717455570956185924804329248153264023908301533656409562710689398124943366044271368773644513037418703784023892849943754700551154618241061409104061985635025267200819723914843052064668472943104043254112556913136541892413537118675516368416737907999989747890185412156006)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43162096766047774152942870219264542,24989711368122979023220606944547360,186104251986539797038821883895201075764,751328401830199965595201289394025873053751355124290120,43242750948432238402841872903017193,29858083935000943687662457752916807,30830530399284353119650688324735816,3208861485626584720714412200777,41216362200273177273388948142854988,13684701887986101479492920860279091542251611979582008108976869401399623188467867638639024827306830,12883706749515760072606661587723305815035925011996010982528754782979268485847396305635630875185999,127415832939871681710717316950557907587035771297132721957585438319103679545837322644733059042276315984,127415832939871681710717315141306513253970217803836081196836878111760169145203509528208308918633665361,3723878398533908730527130325844,204715715329584574506237204186199102296,265862476172014914599720371986606068569,297767842154862020708585894520412967774,1644360053834124907879560590187592115753826,265862395022569459364472591800288678755,2911758290802637286683556647780,10544766670267242479508822560052658959946198951089966420839,4575694797429831507103958143850,25962752089563983969351706162402158,38944762041267400895810977473237871,148459852656,25962682735907564155164629111149426,4660951425145815099798308437634969260939275721864894973557403796805565961214246817235629903423219182519751540,305741587853746100557093773290724791157,2504627776457083889428273678758212391048057,38944762046103104066176506045404027,149533594492,337644439194159096572332202881644893053,244597424051106590845695162835050861439,34887794776707811614253449079100289,244597423595537402833829644264231375746,244597423605431251003163465779297948548,25962752089563983807211123655054214,7405832655303098032860190200639126858159774909499028280200,4952060006904763897976056320905,41657524977320113908159717963498964063937754141581,3961659608259324773984574608272,42594189297145527381072347183256466,196739373799214103693486118175708025748,1436882652777240755006518861403308739207581226020246423,200934009304173530858818063818428809247806538429461908682077737573006923815018562745308056,4575714140242945341170752361369,18256317950211226073081385088455579,212692057454238801643915383324452230045,6147417493274073930853086101038109841959578961566107299030551958688675,38182514112874553384027644815468962552622756564999305341565439184577757403621286758285944629161870672149907542950,44542568424457712653901311507501992,196739374274643526250824648695112405931,200727545010123037155373195676716569516,206045106198739534249954757431967028142,19310735824332138836455026089268144,212692057454248473050364196373801210802,41945152189828673927506035142103987,38133366589275718217158620500136885,2177924134394756379912643275982019737686966,2562387610757273638353553059442701878639538459611229896553137322143446764233476508300595403455389910567562990252962649015,204715715923870748239973569215937516473,209166600646522344594740154,999813279286761791826310117152228161210990778504025021,2693952182760441666778899551168,67602167699172986289648563642387677454441407845316,3268289863133308068728265839557,18323798731626827938706482495623883856914688092373111005987626377901484349944965206475362440352713,30830530399284353119650679734309835,305741587804222453912633502745214981069,904031575804392245143645056591249485087655456158094292,204715715824799277322554708348766393301,220046932698750865074033622,244597423595537402833757533893366813655,1481023850745307100354381416260042962179032,1101580559825538042718301262144090851154053824177017819,30506011845625926320801133582652381,904041075565377960457624274094220849208906528489477087,196739374353872897248060642359234532321,17956675959827921644282964272618195771457021024295313648870952617044062640029148738684949001180130,1481004570367263352856031381048371540399075,38944454997077333451023074685096934,380176407275923842260080016913644009504578146004177895,38182514074791236421460565218915440556261693148376655773401694525996005338926970243926301715042294962754899350507,134470283181828374355261384539073572209962262991852,206045106109543777467506061348937241582,32453915510862602248077773164024816,25962752096817538833002882751960051,42350324925871564904188193846432756,42674843479529991630971349867009013,41701287818554711450621881805280246,42025806372213138177405037825856503,41701525532058245126122195164402680,42837340469862738669863241236419577,5189572799381311270169442849786,42675318935560134062768136188400635,43486615319706200879726026239841276,18090175149572978398444526996511589094380017285240352109274668702045929067437707646316600962094077,17956675959827921518294838139875992087217348252593061311152978601557040334576417611940165831660542,18624171908553205919043282423053977123030693415829515301761429104001483998882867783822341483828223]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1695574604861626625203193947349637522267656943517163138373263748630792411514156351588026340502687554160671573011334744079212240042036059429459217743636944699305491667962413840309335563462677621103444067988197550841699229578562614518635618279867791100232184285819467385890131044032667544051375817913939859148776351442250239704785410736798699912587103029794627703690214419163868241172713894246964067204239783787132755480921141038040781814479646859296721464030632784176335812654973848341708949747741269404998230155184437536567231089916135253114736139033044289989982564618790081250644448563975159812768966454380903575207877751462652258583075351517629590857930954303553561889347263734632329173828198267670943350278281252372186434357880716574093137225455591541726956663944072708081112643356061551653338193124562777996172392891561861513527718677468924257200775263233243630806556243822377707621186467221813800745165272869199770427824138517518628537748543138021725799878980348668320386804600082510595888596036343031793891815199616654274991930504122844903955555857621922206605746055171475309056794878417072880908703626791357827007749565734880372034069726452257751328443233258114062656353131830556526734579396578000044398245825789102928190982954909506848203992665117924620977026346579972543959679570136989511033060416563567244557968010340357034171274645542542925929847429649039508343069046584451947266270613410723032608953038004513715283621279083735283161439607052598904190761231988245764602824494960284499648284806135768246745584302373523923821492919195806339050716281488097991132431897635708252790280826520149655903562667461533923967782134326318973564144471976152645497929371736850406004230584604147129746126129951124152270463988436480353653602490147045493070502300446434052966038714849477846884477824287913755223008073754008319970788202092921655137486270240232588391529983530007795713221770650556261939738393525453039593880129856551690224903684166284138835871337126479934843469284372471443891869814611577765764355121732058336254057156872371840895844727318925126154507419265926465070414890366959957659742472940419790890506179112391931481362469201987878310398235359299799549321187833371517419350703704411735503133722251489638949439736819821144206203123701102559137509111218076985048470598380942481863096526492134693657533612106830188112614144393091027429327393835748262598598101430432488963544870589325262684141790320531615130798623740416166445286471568149496243815455730416623295472783139624667567684074917796831972522155006471887807516083494018381830730246418928248558176970548241555676108203072906717606479551162299246361639068960159023356822291045000258925645097548581763319054866169255493671404301987386628989676636008799028481892592685980032886468226802866956227225374616777501194350506980846696759499981820887552951694967962442104585770093135689827679093812508852192902578929572094491400973554141398888450523196476717325585808258156123158322672513047197389707736745542427729150234150510611633597452296011327271276542984761339104810348072713725104185297860272903871653393169827371234982723921947986480248426590593035789654219274849139474484113646977015723482469813898211264100792929361520054485631067232518929843224691106429503407908)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [18290423934190563844657186414207188289363693605913540644175177868266284472182373824626036827264001,18423923123935620724806875270842785296526362638560831442296867968755173205043663859002471957697538,43812262964150707576747827131454469,45110475893359959425771834543510535,45434994447018386152554990564086792,138791064585,138791326730,138791195659,138790016013,138790278158,138790802447,138791851024,138792113169,138793423890,138793686035,41944676733798531495709248820712468,41944914447302065171209562179834901,139867362326,42269195287456958222492404841288728,145237447705,145239020570,145237971996,145238234141,145238627358,145238758431,145238889504,145239282721,145239807010,145240069155,18056800352136714178407104782352689842589350027078529409744246176923706884222385137722492179485732,18056800352136714304395230915094893526829022798780781747462220192410729189675116264467275349005349,146312434727,18190299541881771058556793638988286849752019059725820207865936277412595617083675172098927309919272,44218049870799285927118155486925865,140937827371,140938351660,42593713841115384949275560861865005,142011307054,142012093487,142014452784,42918232394773811676058716882441265,42918707850803954107855503203832882,143085311027,143087146036,143085048885,143085573176,143086752825,143087277115,143087408188,143087539261,144159773758,144159577151,144160363584,147386438721,147386045506,147383948355,147384341572,147385521221,147386373190,147387094088,148457952329,148459787338,148458935371,148459656268,148459983949,148459918414,148457690191,148457886800,18457297921371884818856171352259480864077357125020401804109316478390373082806255240851797570786386,44867086978116139380684467528078419,149534315604,18590797111116941824993986341637281555479698929369944939948980594366284121120276401973015870739542,150607008855,150605435992,18724296300861998579155549065530674878402695190314983400352696679368150548528835309604667831653466,18724296300861998705143675198272878562642367962017235738070670694855172853981566436349451001173083,41864200768830801872999792976761948,42269848960903835281478738002482269,42594367514562262008261894023058526,43243404621879115461828206064211039,164834981778104946304777385899448243296,101032037465407240665561353438248473697,41945350216704183943947613135672418,42513495399111735134625541478880355,42838013952770161861408697499456612,43243662144843195269887642525176933,42513000181990477314493308056507494,8762595218031459531729805416698983,42269611266746657269405941041075304,43487744333112172858460556668048489,164842770223450787612399675505003074666,45191169694661974454170502289364075,44217831937731452542039522345358444,45515906152365159449172146427663469,43893333193531506056603218662593646,43812342201985809133755960339600495,19148456740462739700920832449975408,44542608043374968266413220667004017,44867126597033394993196376687580274,163514354633383332758041972937258177651,37192095212952838640756,25963197756440607443559670334100597,26286993318058866233089087030531190,37159692081219635016118158491751543,127415832939871681832186001189478499477080821977724111238500767725452102349298343801044887921199715448,127415832939871681832186001189257643593983523936526199050907902910973666862188891431279687146038137977,24016036840724377838219262232368250,29857420399139886651724736125899899,3169281252668908119266956416124,3169281252668872081673844429949,3406956073380423186836915754110,2852329912262680086762054227071,2852329916837526664636671988864,4437086614293784211702045217921,4437010451524426632295009490050,4437086614293820249297304687747,3723878398533908730527935632516,3723878398533872701730916668549,3723878398533908756916214699142,5070913132336882697309108835463,3723869935610413541557664486536,3763492480381300689683561190537,3723878398533908756920510715018,3644650234838872628229737813131,4417277155518394959670354580620,2674044787859293618926168249485,3327698894432680633322242053262,4753961791930654664802058638479,4753999269073784576075503768720,29856974740725743914825768683082897,3941850147122770305940413682834,3307908780684068547398021354643,3307908778618033211142551573652,3307908780684086572792720856213,2753282622960706511864854680726,216680227991626147811965585191812043927,4991683760158784831759117456536,4991683760158820860556136420505,4952064842608042356492755145882,4357848779192263241168394654875,3723878398533908756920509666460,2753243933792595895187973280925,3347527697054273456135469601950,4971874301531059630702225724575,41216362200272439403626001102967968,5031297842006212819711761978529,3446541139975180761164048897186,3882383085170482968103345067171,4991675297235325671585865274532,4991683760158820886948710454437,4991683760158820886944415487142,4991683760158820886948711503015,215350837716757361802056456785755215016,3704061686203565761924177794217,4753999269073820613670764811434,4753999269073820613670763238571,4575714142308998702819847902380,4575714142308980677426222142637,4753999269073820613668615754926,4971874301531059630702224676015,4892646137836059539611008308400,4892646137836059539611007259825,4734189810298395324043813131442,4833217762395335503453114078387,3406956073380423191238185063604,4437086614293820240499064181941,4437086614293820249297305212086,4437086614293820249295157204151,4357848780225334952491657991352,3169281252668908119269104424121,3644650234838908665829293298874,3644650234838908665829292250299,3307908780684086572791647114428,3307908780684086572792722691261,4496476307207549781085215986878,4476666848432160529054062220479,41216362206317068411627154429088961,3644649025913053013600563107010,36348613611995264012428742509991107,196739374353883778023249103783383536836,196739374353883778023104979797872481477,36348613544294680262278551577203910,305740695368295163999969028906449016007,25962722379003041012127721604519112,25962722369331634563314672255538377,29856964829951874714095794441852106,37321971173552990736608852999279819,30506011848043778176238358955201740,40891873368057206489992163032306893,29856964829951874786206165306414286,244597423605431251003163463579737822415,4660951429794257004886187111263301092849457588498079452095890621168450234485732549683577020362795972899935440,4660951425145414602229072902699638739778038714401447237964072577227025986600791631912272202844716278317782225,16414829489969283978913743081716961672618579154,175400714450346771851381695739424308123924785665235,4660951427606705858026442808502233156097176030094802015862953553322497620268039980868817071057828187580175573,30506011848043777960030392737830102,4549711394572603867728902718383357571207632088,30506011848044368562144912617510106,137395427083014637159556937129512508259375869596903,3308016377443467717803225060584,354244615838900883189965544579389297898,22971384602131743580026479511051044201768444304615582203561398179002324214,22198442936122052941514085414771764254497573471095861024944096566359627019,2896650335649181557428597256690425469670698,30506011848043778176203183173145904,38944454997077481061004461380474180,303082807254490927556011996220332709238,1101598097845098910573363447309292272316353512673285526,1611692281590177674422203279296878770132378,51628402257457181096319656095298641310538829049124260869313973,86968625658332802554623747839752975527575409923513,265862394982955378107340423002442962362,265862476172014914599450145013847561659,1101589328612267463864897248809887679241786998291305917,30506011845625926320801142173078974,353584789282056866021444330250694628800,217629080951312053722420673,303082807254493345407687254291807212994,303081509170366728758077727072353260995,305741587804228498985678562294759822788,34238985495089327314007140776121797,150108559209486974473883504604150856555845124852741478910248061342069203599802202588931629347803272646,3308021213146746178520291153351,3308021226281116220164237923784,1481023850745019859579198114395175669470665,886073374391403111043590286459438851384822646024967627,47488005385650867809738783000436189590894863530493219662232857285398631890,343615741612568160409747186292697929172,29856974740727514964384231824332247,183031464751641103536660631728175420662917198118227765445862597987239765235174267989104098,38182514074794517297547746203036167367013209209309442581891111316219567024331072958282563285673376696681335395812,370278904031658684036842680559569585862390274494279371605863568881,59303795131343256102683243438141650581883735514267013359347858575783466490,5278704486932765635164443579899,149835152868889099015431677438779968360566834704333331986222605799702067136609619815270877667196704253,265862395022569459069324686621476656639]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1616369626362317653334547373327398031895492902955237525031577674272633706147642985977537872792466607872593429448237671372662591746148791820769493001849597127464487355307816649389917677118590924109131014652149482488738396942134517608928228633084274991998692331103768687359074809067923163781839250146543347369328408238959912245558994091164396081086524768538348489225843475902670193620759686892832391826570841181056815377026464613362640979137210071764291769661902532808457933698524978534481405244746376796516309439591784385957499080711240104192619893541201035978581586329590100257779068888467542539868481744332768416576316647160874457479469702069816484309254491722356031696646471638567230932477292467192356490699939814802523242820258297417118475531867067829649559463127110285618240808016650548710522212075589774939680001699805428055260383397363714049700046281862432555131537705430527804731878502031623968014758996477263000813951524429195996443950233789450021338230313405277139073805058283449829593908985742531679282296664009834509289000096998567402476322348708286405475489052782241888357881041178518864143441775996221796383972379240262049404944641586913341758637554289624614972293962544266184815189020895419234951151190692839507660307644849619087979031726987395683000711543444634591770914762609371951271762138214532467051240130510677958344163179674838249688379468775714830496137118784099131301999070898631329590416363598217511221690510439252607191323965472859912330337468657834981299326676065656037462552774324960840223967301732921332013788226112646070320859540487729464713199630515717744184309776950905021906223856302566416010822063765762240723849060585976069357740506960503813112061726220642013743173876074315987726068543787178866928230276471245774322273983871000798929496913369714528376949672503650505432578497234953966955682397280724209723245987497670938646652854087078100044026874272125497181664514834977804620112171531821780326251262525475113792419426329967759205658848995079576414485004186761507181208726928238273319574462470099763099783061586453308861288162431052684037066340919147217383367226654099243115799621247447566654555330577935545467236324549119848353872882431092033462549503432733632624800295039732979171468497426109237050377736752442173413739994449519580955246342848366698633751632832692263465846675613073733896424321167694590000900484853418991889565008134428934383712454724978380962236016465234396995229364133691173357956127644299564834061844168466095039156550658639566869214869613656084307947663576630730705720116454545256086801385349646279228238897439575448020310086198235520504211093971762262592057660651586667284126528768780107355128913589660203964822560732093590508411154648590406595602528012206658184246896323405393160495419582803615386075590160062025885995796794839480676249317226602632795767181663621371171856922793905517238153131821029231923993946475183750667465602938597759212364967878812398605339617624482854811745886976826568687397415590704805316131853693853520859775408060118907190725001072993180426365934239014365333815205616612817061588973372663025287818781200140095131534608458820530192640868237179832064053816097185226105588459445252008966832259232474588397414812795766821179841340622068108379803551203289482499371714031397564337121159598457669242273404828927311635755554989947325152607748126619802893636044570614929399933125394793801990279935265241853948821654250186860243744976661676634061067191440859911315256704358230200902896408179093957874438604589396735123420694693910984353596883046332412645542567743193805991187611005967245409612143921724572315934047180636779915298936771271273079832423694485344328667797752062428832533464917158651208337639732614124779656999706894220292096659578032336329916308883935164935319357683726219327259189552758714471507520989572293884566060714740914511641070910)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [265862395022569459364706811967606887936,30506011840787713996911619969029633,422945094430274215772216743101765122569738482140191217680250574340,303082807244587407241764982834264806918,305740289611161948329642283204863235592,34887794776707811614198458733532684,303081428020921273522829946884962129421,36997413005813602061590891610773007,30830530399283615249872336041448977,345595066740414468456295779262844568961350184391630246117627966708198163158547,265863855375867962913309200399693518356,305740289611161949215212099532488087062,789934597633484797217825727015686499771841836015422750569937671707,904041075565377960457624274143789021458432763715917340,3308021226281116220163967358493,244591987919657472651178308204752180766,38944762012251852933385782236812831,253903155390880393487528392234463106592,212690516020836410021178806148493481510,212690516020761455292052988652118087207,353584951541336113086410922290035365417,4753999269073712500876392699434,38944762012252443301271329315493419,43484089617517743236688503461718167302166164903469,18290423935186788787826549081705730398216430679118282619591556296715202213228603313927914888926766,69453588502786775705567726397737767262962962182834673347785262537929022455325024891471489573420013110,8377990926147106740780686753288911354328194677920250324267562488599326600853926855801094854678086,3961659608259324773984574412359,18323798731626827938706482495623883856914688092375668812286139635607001007765034851541193827063368,13470597561009150779875443102776468853170017865,18724296300861998579155549065530674878402695190317541206651209937073667206348904954670499218363979,253903155390880393487528392235268413004,38944762046103104012139907586725453,92450505738058121484410518953303835804949174556242,37240900967143111301280301044536915,25962752094399687139712835882325588,40891873363221060489695665292318296,4660951425966267789993757381289755338300481102176290019763066820149475405558884848630546462298584177347696218,168163001309466411317407255848999982686,25962752021863695313050305719440991,38944762046106646003185838929745504,40891873368057206742228927343400545,200727544564406592507241439458740344428,40891873368057206489985562741315181,2693952183647488731954828154488,41216362206317068501699146976499321,2599417775696536220268377192238943586345498836151864235642,4991683760158820860556134225531,196739374185453814540087808143394018941,1611688953895630402200484807072366881543806,204715715923870747649659740058528388735,196739374185453814540087812542514370176,827654452296136916291859421792178618406531,36997412994932088985341109347817093,90987086018850789715595222381055224602848081483404,305742967057593103798700479629672978063,37159860451945310204367207345002129,18423923123935620747042576563696175538232221988612852494715007089519426152408858547414702711150227,4660951426513080479338648914208466200860356434662605749453556468426476313178017815998752531904847243682027157,46408252841299297150888702960072397245341115946648,38944732330706457938591391767598745,303084186616800300898129499820508059294,107672401642184433490555308905949552211531788260489616302347935,101248867491562818833801255342198914292288746921722165474498208,372204042546194121397460360335843202722,32453905642403350847595833979311792,253903155390880391863926667978708063921,372203474559489802933572223882201470643,316837685185763489396931528686422261995153941351825839110398429755811416139935032328154794487429820721951151582888782581206390456,34887794776707811614253416866617017,196739373710076376088194644050213836474,168163001309462782621342897714443851451,4991680133381362016668612302525,265862476172013705378482625205320029886,305742966938750860027394045231904462529,24016036927767332142506126259558082,6155175625520378107044268269171779332393229349281092867789,751327671079381300143742187551609514912241527158019790,750417174471932852887339611943128886206245450067557647647022552792,50423198724267323206698481777558414544516852462526943338436326,6204287327327180405288352468641628853999154519543173093096,312791155575956683884985079785436875513147874306632735060630743537003642738949691996430175461923230085134713098442730,6277847113288743086825763571548691489522526889357731436525,180786690887019922300633359198328100847,29856974740725743986881163159967730,1390248186729536860275394326364942190559085363510404497602836042632335962043676814623746485112618595144712231699424444325594895278369706852751359]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1262888289373714664582475859166496703380516709837545879878912832893879025085833844590344293055223493726905192138613838224560191823430498699324479002331741902546853190997010080185108320382801656289395720232626370910691247688635985712611583303890296529771749031668820936526741041252699343579643610161057813888752408033465014466715130408852029607072114814519757164691015261774210242903763053032724572428486092153461132090590953228466471016484075608301426823368612221422330174667971238383227357721255236804156234944739383829618701077848012917028046807016178099256868861044223666241444503365523267833254124769471003963822865495207799408769499182993730129088074963929541739276599369293552282097276671326861238366484422774234644446798667338300176668010654235371127315868165550707514727903534178114862552881911063725759425326256303044320938357767179249392257744879356900009268002542427015087032439719691298327856690564144023367241711285234723080929339053501121097321172804054080718066487492825955750776458905520066792033994459743558859158376121609696286756482656822619749669714924509512302996772650106089349100445837278883783565240505091512714176695484074795231118275153472384369095235770556292331626782475998577883233719304663677181026251563196453920712705760452192221088101819038637530939476140220188922450240256942172565217644783779978550220167920991778229102953740561159838309005594065590025708652560943768025570043395316920779128112521674274623166287382286695306510981591376315632527219592964661039731807679273902853924506899084879982448041171191584203454235604956233157579212923921708986195078393134529494382117422707860260176368880499136503473986249003838124332734424325103800068823365442907114152396850943739202360904676447121904370798736799035102867491061045459124400316465919540307524674750419475192338788929570395073557864067100185036304824035332700255426642463523612298965310594076904832642862193963771441404148886998041353090900873046998057993245322239026093654455414544604570026302367996023614125356682925187602274706484820196343057274339261887793156642419420867708454136503161445925568912331972776852622603817339995752522186677652506853656490099555791983030061197125722675917719129190957543995241529276756665440460587939793665588803121521505750737090086996004823550182072496411537017617196663697621278516828705343233438241502633860283191831921079007256765393236107635602860909308705989188914633965249459054266313636567559766039533182965863593055955168196761120698722944477113080594417452490265370225638722488656649818400818905535277985277886492413919509134573189926219083418593328676000537737209329321865377258961971758161266698998323939452916178907642057410148492178737079516828692551109374056470663904302542453835300122829665671419218804470182546734827645659933850843106972096422202488397722838865603625573361557843026488882965964863942507446569979049332149207497654414940377412273205874167586060800545124721788242460614416555973175591383314806321948703533450959864444544773955501887277332495487040786362574061451349674611585008197768346309696633868824875933863227156487454832873797128842822554143209451514764824)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1408687486448433075499683211338818526624915429756612469997388771604544982530861999910754968922194185634479687505843213804367648659459,196739373710084838716505899046529112166,5031294214637899650934769096808,7405832655303098032860191661279645585153106096633852205164,2613538739664294927456111094016683511912557,40891873368057206490011954241607790,269408099156990343750078204944663368059641247310125167,3666789717468756055520180534594975302442822852179804280407148453795955,4575714142308980684023291910264,1043087259733710865741764681288877256715688693942013199263997120601760921800993473165606885511,353595011675925481313622101479824365732,568963797515528647427318107448932093655520535234669198049269893273815870291410467490056430790018892667077,1393964740505829846172540442244299096856780,957917871656090382064249314435052416427592565279463630,4991683760158820886940388956367,34887794776707664004217072038156496,757350522984683224071304850840058441095048717929289938,15543196604104555540262160591129654154410236241585327288268928861272984940424607602915,305741587804222453913786439643521489185,196739374185455023465907422772567742754,780531672995944629614440013195722133904371074975838517360333821145957256497301982597444011302252992904752610809539915256995811980100876945332535,38483182627595730816420974687975604999143167446606310390915274430575737739493137749126481082995325853324472850828,38483182627595730816420974687732719508234408905538555372704019125562657535089812545685716648860330603964931348991]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 12112241476418243113969386952918999348290964680292653510454334659198080930561823305939798219080284857307195357003502396187721770869350362504303085346758305917291829342384962909437911656532741340759841538250259109465121515863023031470141174543559137030817964825451376107583611813177351400846126153062161275086113982018265144378804031482786760652527505610898474482833411213561698476964036823548559484687780573186618033772419888104483205956913965162555826248061429879783339916031703049173830726907889564657783044428701386755547364617741827862152785133192873464400385949095377600386033958295152196560051721671871706651357107086419076004195091828732562488892960687348797580584003558743036150637825439098039666509140029965365108085035429299025783615035525200135392511109600005226129352805275652932222598741830627317332248744008628453612129708409627206898646115928708210291802182187940234954021329770210277530102518545194210302900944457643794522940855223512416024628435048982420286544690027363338192995924086763027426778775136628780670798327221421715971718585427944510222579430917299764502442138071212530640051119531543198972073729880799391124921207668209183436391809083927708246981782672838174494681982620072339241399538552902939827158639580698764407919859124268703485251752537233169310613394401180622771395452402318265697301252273680339674515789038709370585032389598113570451036232786774710019453124704412772206430302950691770576803535855456077676645901475404373059512100443107319096580416781395867832937554698313400464417806687261735876166452324665426382305378912231245084550710381688306473330389151238627024772053141947059960881952016758504648162465191085723900740880986648592764401068001409268620931758629618734125234868947001016328350491794761704565831211104545222618500203708257235638812739004004010642801027962729734528741588195171414283808295598251029136782205877478495638034030697674293336780842853569221399246600136469901238749437853618314231336760838979742679633791918756139929706759373508682376316086914525856242095378485829403876100355689570457792317702750904204599059012308862938517866152964851770745172595372209800968494711483368645510378991363196583418098591595993709029636760428594682475391045831770971384103479332009440666298782554773239904456935171310170374169252258605680027542654909349370599936437893080069374563106926362125760255869705697777973720957771166448280376219579493165526573907936219700563229039671969516730777434935043610058927816253902613736186604060077594604988852068720707390621471500243053564757180956899383819362538486725727170410194697590558418581319983280967416011900017652400149229631348141207160084666348472925990829919526508138656456313451506368052556177233360507427038197020664672576019378483615459785764235587449031501770870623376882060294068141035085072358180204)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [150108559209486974716769006369301308457689621686487937391723059572168565754545136148958472810760804901,196739374185465903798283954435140098677,882052314252975424582828020148779294509646996584400318874365532897,16414829489969283978913743081716961676645407476,16414992826172372786782687032019830715854658296,69453588563907305594155042413199718463808659086263329839998766264786801345246935415082072500204575587,36348613616830967308897256181635941,36348613616830967416983647238527847,196739374353872897543190533140078795624,30506011845625926573037906215738218,38944762046103104048166506657520492,568963797515528647427318107448932093655520535234669198046711863962390822962209710698567868902335085386658,69453588563907305594155042413199718463808659086269317612340715445233865580855788336249493024869030824,4660955911744598662436404819919009027347997456882496917652436457476722815251270636376844896027063082626948071,4660951429247210679724589936221651711226024247680277440027327132438485658342904329762274714354312547980647423]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 15104095628717928489102232595946710617428086392791297124455688487434710437174214968796806080613570506289926608507409818891997204286956008097768625876366885676582936108975841265072172742462572947506522778997001539600933713585098486105474366272736321613709620140304261552286425302908402217384785422311309106180931594228240679797278642427277959062117578038622766716151213753162861808616085085541437611763041779923702178038344428741266886892859423513078173282712113520521845590716482897772530839840281632919491110221425007307246520207383766082574928674843004633968469395221710128526275980359259404542375276615040327608364171626435406473383697303405864096864767361413002675046056102438043396334288910406186004107027220127305679327717500906487173943895508653354483842300843258528140879485309139306168886973443487821776952050369939710391910518673329628464860111900916660558430175511747620972947596893829153812487738787250572600273641444098208770462039664309996953088162855002534869516639191536594554710005127127218922695563320787108549839654446727066983241886987732388957237748207891521017653140358886277329748186111109561809524252317684521441430328004696195989870850004658620723418894884936833850921853645270040349886927460362262806694388623307520130867022955218569147662299287443574850517766164923934197320047416336025021276607643241771333232378568140180464202905647437374695216581703015634674937953509085496056503035343847719098139170438217335005805011288955233673568017668765094431332952042249409550018754765144675042791058247612002609268131590344728661412624061949719896325910279159384398054262345274803647464652355930950242039972407592028763466650883688954959789041480631355822652272201144873761350534907118343648043207457408628666836213451980836673232202801523488712209046343626278675532302522091002974518507126324146266805391905731517318475727393311784367969094041808381099102584259782289171621582552571714771003109711921465396863292642890955721049123060628155548695490706194646627310740063380330006767489416560383183979119033667454289508575278987563961347340659109813996692398132908425976716689566500207638572073832501255002029013919244333489376361023268164959051154815964584248682077178560666134248800965741757686746857461469964828256363483908380917844540363329763054675402832765242024832152448857664009178305190875886145816274150040064497008026071800349103284882121050938822792547401604925846055913309082260803536556176419940517753013103014144253639391599001013522014699843862266373557323822833266315289751995430356320883182752213437076582910830839011706732082585080507350513839584488192275322874852739780422065359203369307864015455780025946777109488503532409340510023626078575799297853597208236025234642620663884541226071097619061884491123461868583221670768142708996354265720792674443314620469398274805454556517102)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [37322139518890043049210806425492564,36997412993724048717548217946086486,41216391921714895220887385137388633,134470283546630348015702813886870229444198434118749,36348613544294532688325962169228383,24016036887872780095223363494255714,3308045405389407639757883120739,1365000886417707907529992382267904340492472791102594148,24016036887874255834744861137050725,23366871025125746707152700604685416,200727545178486508242608070025156172907,253903155380974455616898176337311636588,30830520495764334128664042811563117,1034939117892732830432478852968988843654931678543104482110793643210988932542888573611123252334,26449272401930183902095358774320239,13070008007877329390585916222886971994437736606207309880433,38944762012252443247225932884712562,88431287059663199562113333663126607758584455470195,38182514074794517497825049821309864790320820775463244815696071805880891813577693899880704343005542991937301421173,19148842992262549350840910433328247,99062619256,2814859607507293618933214021940750292458617,446096283949101959950212220,13630809339457348391521168549583999,138253991962742876746046859520825105537,4660951427606772636145787066602067013953955090750647532505292396405054591711104795692113718337795743550839938,19148843016445345784024781799431301,116933333942393845466827308889964501684876515515526,86177520775,13202955910313004274641874648840216295363583113,343615741612568149783125404800753409163,180791640716103037802978328794078911633,3971604240612295381216374365331,337644682622696886934710375181049502870,25962128096455789640779783964761240,285803329829580036330057194135986019482,269415772397458143863466829732639541073837354066746524,196739374185451395950524763944235343006,186104251986539796595883853344057597088,36348583901434321181318742463749282,7405832655303098032862185503273322958962461807224272723107,30506001942105612253966901412797604,25962752096817538851017280993008806,200727545634048443732645679314963471528,200727463880430218673145489740817439914,22068856289640741796490969813884075,157129178440825475785569305188822543174088672091310,206045106109543777319787973784808135856,42090544034732784305184061446418579968256192386551908069890883918338936887127844136927591975496769506769828420787,3169205089899388377286107471029,29856945013238510993142506262535350,29856974738307892383735677410909368,1644360053834293268931615558167771929418938,196739373700178900403081743590612311227,25962752021863695313034909334674620,2831114789719043230672243126990002842011044348622749887382710993590545865880444094,42090544034732784305184061446418579968256192386551908070087085256129622559841171554265030601164627881406849195200,2901971893925831704530549098773975979367617,2955855452891219284331233711047477597134502482908696903590985379745665553452906919704945473008847704906982711180692915283149824564421,354244615769565360657607717522465987783,42090544034732784305184061446418579968256192386551908069890883918704312296460569866478513183675876290480830520520,3723877189608053087101741964490,196739780467530425495439910442933427404,196739374185465904240951760211743481037,29856974738307892383735682780536015,3723869935610413561348873788625,196739780467606594905823523565910367442,29856964829951874786206165037915347,196739373710084838716505899048676596949,344805736732530969028067831369061007099954728030633230910153402418214598761037544818651562213639193459278202871586007,3763488853013491957046961413336,305742967166545125882749791263095397594,16415090826825700055800632573809323406120721627,25962752021862366931282223063637214,5138005863614841834128913750783518062531273484686512215562852040857459997127264574274846101006073684226579682,196739374353872896067342901056752884965,265862475865004573717246933364547755238,1719244769313335856959260984924143668897518292457581833727168666895003252100699673667174322818848019032575334537846780853791232204009,3644650234838872628229469379819,29856974723800044570455812294876396,1611692281590009245660119557938603012365550,30506011848043778176200975827377391,353584951580955029456525739244800515313,196739373710076375793046743273470860531,29856974738307892383735677411695860,25962742186043669632272908510731509,196739373799214103545912165580394437879,252563705030939839788697532302248221944,25962752089563983933305310782463225,29856974740725743986942751649832186,25963197680277837977869680838188284,305741506674584039602324779197553581310,32453885800303577860326058170490114,42090544034732784305184061446418579968256192386551908069890883918704312296453258787894004759752627323809256545539,15553690544417929911155517723298052196531191886782983282581531117062215193138292302949689287023876,24989711416483701102559725712350470,40891873368057206742228926537702663,29856964820279139559226904380087560,36348613611995264102518327780744457,196739374185455022285189681470086094091,41216391921714895004714603023605004,2824648595312893698277931674575347770162829132026947427602809823740147679576358353258275287918065927579436523101790248209,196739373710084839454447730584065383699,180789044280397931634582743388680101141,196739373680365814850197616675891977495,196739373700171646552944082047056747800,25962742176372263093370273354128665,212690516010915964745421141548668558619,25962752079892577412450068075027740,30506011840789485334709255892409631,3723869935315211557992236621089,37321971167507476194809173950995747,2504641069548526305335372002714241869421861,13202955895687520849868733438227334231449378087,3723877190198438993646545804584,348267877318712142683245419468543040810,149835152868889099015431677438780008808714358216899054197520082241934830117239932954297498639355125036,212690516010925636152086164764332399917,29856974733472189069193388112518446,870531371773006124158287298337878373037490820576924459120059325745,389033224948692338042875822829891221762124099735742262739540416978741856050486,3186960178779687585527405563932389369271441193178632453801892814421153855780166969,25962742176372263003291684005387578,29856974723800044570455812831878460,353583896776796470836774495817057770814,212690515951494842859830994535776787775,38182550829012299155496851495544514413467897647477970104225191598184421406491003043847846811231577148059175656768,359053624936848659371367747,455767690506018993347861831,2703702151933648721566110948680,196739374185455022285189657278682406217,2693930422095688636439908982092,26167204185453829221438346743617200601806043871408658207383496077081581907741955628368,26167204185453829221438346743617200601806534515025615234767686939953548766236544114004,25962752021862366931282220647488854,196739373700178900107861774218004012377,16552357830005821427888023246445915,196739374185451395507730837582561975644,1611692281590009244450013146703256426388835,344805736732530969028067831369061007099954728030633230908546121062029014889782063399048347018723928044327055241878885,42090544034732784305184061446418579968256192386551908069890883918339338322330123806465722715005002492683460124009,38944762046103104012124503417593201,170161711487537729244126323425338203507,24016036887872484803189796556545451,9024255702242446163540500379549015975399661365344082730428,2662033696037152139920120449439998404312099603493617696176732253754150684219153724915990380844202652508952691523884372267765280021954,4660955911744899035613331380180197135211802210586855732069595870454813552990714868824133832224990801378254301,312791456391284432074706212179445145069767553853471971511041211349821572001591831947497726540047423756978183972429306,5651843622874220493158920202061187490850425110145455656013902911661807191078866962404532242604618351116623359]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 40057607863809402815636327859689521474320364470200935149295166041705859186081793538037697451090855944772021414452881606096382534426703768967427896764403931920126484053536211796167957067194873586074716794688112482999035441457789893217171546278157835837900589854925850101320488387456966726131594768424260504802332573312265481563974028553863124100034207809392476999537229702690618661470532909553555956702348642984852861939466971565837423847399730428298658307857506828525575354888257867488988377787375556115152720503286177689377762833864414616224889268606520752859128747613538379897586622267063993926812929561219924955210266407830235460886231771335935625824333961584038891053920971957923939413288538459771775089679505064669873159360978009717371506328367204643905995151908951274718412859883457626772839070476911338063863058666660897763732074576751257244981608525233382647336207574915341018824954633345903566927872420672549743130482814542843614254780968608317506302311405694006726648169576335892022017063410324880749174695735642211121452071430237143180011004011832524608599643652005511322244896236449609425366382284915718480360600896299325346975318153885863842915095047971720704695826069791678789435263105811167890925791091705014666015622700271514582505596392140310410169059092074668064415090271725957413866442302792468483947758793551348279887512895766132216455583201766502479472843373273729118343595376212409653487906297221274205621731690869193798338318285926127957874984145041306849590409676874044565472993002614992937512612578305108733817027135879563233237280382893917234768395384130137604390368538857416658803493849447394475949576017965565740367578776831100325093398536866697205545755706201690989814483648157836838462642043505242197238961578752441513839473003450639832487474030613803013404212950524735285135410782096744273013766846874373123047812985515484103979383267676713829645952879527302242163212066948610580322615300168244709492583547803317557980391277969070098385649226222523851710715029769826602980579577890524167468132818582426432653517615243420652322245193025150277314775876990531219756574074072835757292200911440541188076191966915801526689293817007168837376356331898963439369602381538019101034706723937065742049451979042994527701682574386739362483900395843659536062760873429927711685896281576238482572203578741088026655123643829642810402829819527400247696060948402941302467315565309597788483033026389047269139780644135198555069156556578011681336642669459765407030420212679672362025368095462560969727982749274117633236560620181413933141111204511419280364681787906607578775553843707287032781533050097907206167405668475796971246238062529411156452576298104019773345618359661056663519956709133621888925096728363203819402926795226356666009081569535657645568612540935397076864095069169531053515545611244682928632817778843256186998140636823806666738120969447841808868965612577936131865355936393765032245122280267958786343457318400327809367032782785972546567560474612928790390395012027258952926420798578812945641246470916767233592080992209669907684452845179066509284735107979722615888243911448750534676468445470625684223643218514477532885530081980060766000375788505086127872449878709759442467584186846587343849468249297193038107636347900626781796834946292802519887809790712425654373463107274515030024295011155195750238575672003370862755311647854641751942422760003677093760758)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [206045106109574001498440136028421136140,568964344695422245558267990744652970606909449534528287606151839655128607136935895755808758725179990974342,30506011840789485334709255087103879,204715716399240931661029333859224395657,3724019842854803661932585557898,29857420400348812579478538015907724,30506011848043777960030392468414349,22068687851210498055109441380163517,1481023850745009971775362352316112852754366,3723877190198438969444136558527,380176407275923842260080016913642238292841713469857728,30506001937269170889537466087022529,24461895493834511054919144328887103821421136098810432060959618110816632282890004098718796099058730514728872714222832982269891,30506011840789485172573072236781508,38944762012252443247195142530572230,487125595918429059119628072290806563644664601463162582816843374535,40891873363218994166107038874836936,38944762012252443193167342312890313,69453588502783294017857685127908216699884811811080644004337071803415833073636827446460748099690471371,2986071227274720587758684610459851540700822277686820319941358427243818411046145540602376696435038061931969409228004761552,69453588510943374288109135834708270154973929278594153383285546290265120428963768579408068421135474641,36348613544294975410161736666750931,568963797014821118436166125817826994601811366504082914790536203274783445629979447254916040386317905076180,13470597561009150968050791407281576255758311381,204715715923878001794837172006498738134,1611692281590177674412758276099764379721688,180786691213873569667601768049503641561,2901971892952276043554826052449351789289437,2901971893439053865579837921443282954592222,253903155390880393487528392241174224863,4991683760158820860555331117025,196739373710075166867227124246249709539,38182514079275920726440450571378376472180285915954594551582532323831155116381855433932692231929377952735674081270,11770323104373501769938123954164867624973720333178089807871]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 80596275923855712470807904148518870407474123306140412014482386686690216289422867139495639937451953616163851655048721929479495249085675961483155206903067113585734507648873958352528864014267432184791497469617956957582566721739642108955740242618091431147559434965091363162225432935171722428661364566053158330576648694790574369673345254798111922227147130519679475913003309736125124956358234014973377433704973344342253752326302087690570153594774835678471500085552865224336807648330082493254350539725796429460846372338522923585664011424950383165870118894024057109238901625448726896658781912113730912855486659985075507292531473786927413246359754424868852307096335021267494731438945328529818595103355309850176471927940274565455146250691245083006587828241661430904334123342010955266339716302650487312514358882975243985871304046409664047993865546380201290554278090772916761325171104274425405859504906128544285702406020117172836034483312887926133219109524931230625635055778610701179092934439256848736912744276357798965493528478653099400318149034380746594774613757501964412388095142390660630137210314611991876709494595413552891314845786042426501960994390950318454516182864289638621088335153359781030421852919750142210369237282425366041340197182276068871953483992911610939615088334689947815141183182472482374736470471978353536207112395470089346462130899941140589649543174916011916307875961577465428640751190821479527451123561455976997046208608796415806061414495047997963650765306598340131411436709145026077193854577786094853618609050181703070281672909896414271015840055337923878920922631704619752052921262400630379734719867813231034299079105995069455530333598327738732274081041046493773935273194136340895136750501283352132768925200827911135718799835422464458551841106637525918870023266705804889517357913585040315263012552250350231708051869423169732498567329373931245977861866439929307788520457803859294564129514899214289775219760553259999726732883118853113901265348244293417034039773893006988635038994286534060308008851910951569979425545208884207765236042193071195700553334426830188131444767344547228542632432680168175354980130629497400105863417812420430809781310911563612905312472217881931187626694705888676064703337131402813605410699396852997588074822421303710759629529423645911000464084628514999070420163183104255520925114070754827471119992936618860782006552706909466475839013133727088471942642993403027146622106914451797627754501238329360562206494555870929274875567439937014871883614206172319384349595002818016875664053386125502775617724498992873199829016364680230502361259493968223009485306021009510917960143833276616895989612993866902966928845000739274266093013188215139195812701368416892443823852542786364864224046429613655111613743542443277562548435504278427128038362907599933463165328088540905167295213491376450287617547617261378017321467276200274666972217587934740373299233891856748249889)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2831114789719043230672243126990002842011044348622749887382710993536502670351998987,7405904491031576252080156978052536036300193104742016360465,40891804034950016888066559675473938,30506011840789780482614431218180116,73926997299119988028538974195310095055545195826336982946029593,957917871879315610108922875606253559101967573994184730,38182550829013666187199840877997247227359846160831315835119499855957187513120009264472346421183591843794815066139,303082807343626238195071916825347629085,212690516020814649356425727430185984030,134472424053356800120242930429734680005809680687136,3644646608061341673967591006242,206045106198705684327005547811048202275,14274088616014873644859870485899556370529165350,30506011840787713996911622384951335,30506011848043777960028201499238440,149835152877050174357137004497283586230304802899427791156595295021223744431644725002324453341833502761,265862394982954168886372903193915433002,265862475835275876673440246468148994098,42090544034732784305184061446418579968256192467438330893286351451102223115059600618527987353919311872691137519668,29856905399157844589160423312859189,3169280052597579674625787076667,3723874771756197643273661882430,212690516010915964745421159140854603859,134471353617613855778234573203020751582615065337942,354244615838900884223001227105633673303,47489407342369670171249490091539455781509289518477279167197578408676040792,690826548481611148966382244282865967695329274476144167589304855561406139782788554135972590209934049624976725044109405,1034939117892732833148675025609152272489244593744138899564609739982033404125272457884513444285,32300702005673331507309999621230496557669352534646670679212539186934333820710129312193,212690516010925636151978054180261372355,30506011848043777960030401059365316,38944762046103104066176495039062470,2918342006501010074058212544765454460199367,108524213413721979672592350405842613943800015462864,2941499083746621057438617543125,29856974723800339772459163562975702,365738052524365536109591071422262301933903339518067999450893651933034554580889957201138433135918689293791885734814177,82974010018363872636737229158981028507924987325313937768268895965555550158023833567832627668385496267605815894500,13247339630629871858390351589822726927346475499,30506011848043777960023795399172588,21806808867979361422188266776885673030940478195435278705587313152283462589467400674650682722054191481012451081171092180095050429686194681,53010373070540325768965596786765232013008747881177588245810000358374154751]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3066383323369210137277319494282735331501809230684846617084429291936441749200042666617251287356818119525269824286063747723805516152196302771120546637155736527470795678238255410096666657051319465973598515577162976735254613094668638038873608255423261865538899758553746018845191709662022052535074399044366138185796620209125957312314362074584854783667112039027205827540002253747259834735809387463183344348443727779402551415814998139356457481136571168229385124910924650945474040489225481855638201567071646306463959275333247462331298060057693743592338655353738878126190429250460667828620710757068305060050184218709078544228953076916564234526527774599391091344362499689470254613767283739503532785711015769005510449134094962401603177686682287378138644231887330895492235138214235688200879132127818560478732582287015624449121754758013684467895340380550401129917697453737550577466310911026532617306279790486771939576663672391223369407497774559268967702552979451648267819432596478018709627350738969943978136810765944843907339490059167186406811088472743204970761180983685083367007538339443298078847034637546949934596607251308795767107314444527956122794004845036672737998093369234846760787567940382998273092536276279165185918423623621490423518988052994455990175249930439323783212207184125532550634943568857873889248853751737441243762286160845187743954931924357093921572225302023262652495883345413593521116495914969901782807585155589532748751675445795302046220492874871099724369229454926062556071124884092041458662160265296398232319797671184386560344347966731219986929771855508645073977860696563152273378512833330767142390264912667841012006274986481729223246773445108264466831543134885425963525033631399569636129805516547616666790654851663807524167719347846675350107038575550126729046511315782082590101315281467903612496720529012984582382412626759249242922357080140236558702477196857963055089278388929956143785852093337153484506357686013605867230035120184923804465044589286088831085589308905250181859071235242218125895480445263179077692895976532792113120220473808723819084597421547903110274653948379582171651446275317479764647703187565435687511544224554995287287543924390463622043687637519167698291309314869798883226636385132913919754155881595036491696119304480391439767370519039652419315985251113392611564143210300830049578055628235587779701459003213572221852593838084391971379679905529591796671758858783137547713707160029416560979573893749729342548369356596659533018023683978077393860735150542273539046356805576212395761729655698610710138598132817466050990243135720478127923234992320609704812848778624323745078857245791061371546686342416944547940950979552073091583663634228747580125336719332039678743925853725293999996533807816047965950561795946984447220367727351992310462987986820191269635186417255489200692587897694794518001333028161312470045646214565575930277235569780849458286021261310850232872487384763206708)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [82974762285909917380123772813026653593183852177193690614514577488916386757577925920712824270705069218398405239366,36348613544294680280292950354698823,13247584645232411431826389220323778929438597715,2814859607507362968965365026380577339712084,305741587804222453913786512211288924870,275037782012811271700663346325200718290732492846809782525566104944391373735002896403309437,36348613616830967290882857672156031,5449921675937105244202289652955090055739089360566222167402046626506318329038830027266055767960477686206407555,359057019408000589192340358,200727545178482882498184913062997468039,150928778231280604977617928552338779043243419419779938204435491102907043636209307776882634255708234686,5568342037677457761719977579216832985919840169969419805754122281401922830046632036086535125412715862986431784184069596102,8478229413857051953381597171346473345550343736206388850516147138341923248744933389064153891709895,2996126126580656327900074683094072495407547854988096041725146126564484749589927848738770895164407166198057378864529777640,4174470552487350935711774623680098992923139198658422617281313207226179266952927534233779106426530348066899218673338576756072548473779906634510990254778466783869072952108031]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1747307802558196747619586960084583483522467426518715815377186139587519765254404313690718730051964254090776984571251820984308793707194099121123554333601228816385438388712015760819760862385056191519795297077544074210673859857916590658346950331003345409738306323883350996602228311466278827033789261939155108816777805278553501617307618159633866913856568419920713646254240859727807602041358158602745103110355248081387715758854764539073818823459002306694384989076970319355601388609227250673894347675418601344687732321336914968982769798521005208198050228033508389083373299687064585856401336474486405316986713649152126287275882353118234202848714991817185095758589720470605711803807179811309609433112871690867592647223153373771471812724113229828787313307488971403144630978793902372453977997849234764543424682396092694380937116698823674940689314233822396119761754617484914918894003805041621249921873238999899271057081520236942461830204097567393160557366433240053273287031691827123965200624287932474065292599189011579916092152417830386513180564694574016418078163891403420025974570581055882558882340903945397752634166987039859970343104478747308225262937184620663741026806938044487729146231614614872171991642706836667803101459806851879130463924008377326044024473957961206018944042568026818408974058047826884063576177412384008699393617377714775870390173168702292532791793746004090765446465462025582031545535140205618126291799150314887657404270122728095848297855651194485837212624832928200837223870524662848231059778201013598550829578717536872994345682420435688070137644198597017716985535220281316094800367541318531211975287932573137205297412511562774850507484238779348255869821908293197423278297671661200450653988679295852320928712080884671272586700508418268120355166741824703065983643350890520730100525805117827667435593766959407773858736820706207169135053966853426283563360712485276982815261036619483872583491011511072101183620813866231954631981737767310033039645787683569708320570220413261635293273355989955223357387024690437108047618548000429177906432463965606356202161401618001380891940699254527560219684664549504379652562478379723046361284071905577143897502739931015419737698118460019151123405063446389799668598205415007968369276111132326035434532341675973726115643010659053091198521632493508106908228982877886513580391675287010038956773036140030437740767577943126498185468860522080919497336492862646017399463772664721665519853383965934102884652102716686426484592837834410737353478313063356668301495018086392797749329040395176971105041325948015719209947492949854134686292225629517561586428204204788743669398678949974800814359128148897791183219645926908266681666729144132069569958162672994025965145305054315177544506186657637920344849300636153495811071537251459364720000094239250549225910178349187384)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [44645758364790714857127816335725378654040934999764160089220416495731355715784599888045857515162974837561750561831,303084186616814807565170953410467603507,36997412994931793837440328041505845,4753995645838190642141626115133,5449921675937105333838339392401441209409974427558634087850830465186977007234562939923251247003674749937231129,69145754588289803814383645336050564743205639050299932219987826782567626815719663419994798944281517336937002804506,108524614990502330585285732283830632303805869532452,265862476172035466043487901105787512103,927990703253169466154378442547320940739615716728251692,2482854357028740152473468802026570443400497,4660955911744899035613331197995694797728921421035442903247272377165426618780162551353394409037389284650362260,4536115777825355249546074105237,54455112777958980429206,37159692092101738334143883918812567,15553690544417929911155517723325012143198342526577650297668550747735852337560832875430792897275288,484814970777868088527398297,21905774902143333542426947486852506,23853123972658047252902510973789595,26286993318060046896774012997838236,203386325559850936588295129537867523485,24016036908433078317917861574878622,3644649027684030461684249830817,196739780467530425347865957849767323042,3169281252668745956693143201187,24016036828635119642072964848133540,3644646608061449813135206032805,3169280050826692261144004306342,25963197755239945819309065552831911,42090544034732784305184061446418579968256192386551908069890883918704312296460569866478513183675876294881561388456,42090544034732784305184061446418579968256192386551908069890883918704312296460569866478513183675840261683811558825,42090544034732784305184061446418579968256192386551908069890883918704312296460569866478507138308872425589555963306,42090544034732784305184061446418579968256192386551908069890883914319628891386675856537571329233697575416748942763,41216362206318249093302270859584940,30994037522091017821621812698260909,5199430377267353556949168989614,5110298694438806177156432045487,32453905642403350847595833983247793,5556140887739887628072771790258,5189558292861519477007419123123,5229172374118651645804191098292,5278689975690066856800156067253,5516500206867916803487610152374,5476944164676928099755417085367,5358072899601013922925197600184,5397684562711358952885683889593,5159816296010221388152397014458,22068687852418981315028874801882555,4991680133381109799695511463356,24502874092334789106400322591860157,568963797315279862810765022778572633539301158538897403870274772316187601664723236724865850080323867813310,25962752021863695313028312264910271,305742966998171982208312261200453182912,24016036828634381700241429459346881,29856905399157844589160423312762306,13247584645229733836846057142770467518093043139,18457473107959397890230486040192606410198987266471791324480348360470293661844735488025602988451268,265863855375866753692341680591165990341,20121338831472439782021949282231750,20121338889511505961515810343232967,265862475855098635551324661907005351368,2003795266946496588842850655980383863055817,204715715923878000761675388690687993290,16414829489969284127477428128339126327112672715,4660951425145815124246221902015364354287209567317290626916024390366287133689957871222999862951802373301118412,13202955910313004274641874501230234908668208589,364510647860683665497886304987774846276955844444191933586591604888161427129656438061813561576542732169414463409202638,116933333969643018812124374463653944861820362958287,32886730854124797821054468377034102546341315061202,904041075565377960459003537359928567758685729022289363,84326733843336853695495735292555503755174423780757019784104744393997858022861530017684883462228953801569147037140,904032306555553959089378686600246694100966922827081174,9024291662490232913635358551379015227388464197112521827800,447606166683197760683615782468577704922341420401486074406953395674,43829788191502278698459,55635704398676391732700,330041766593454182076884445,8762595218031459423623622881813982,42512980422099431470921939364718047,43812263020971992040116267060930016,2003795266946437167717275608908047674516961,14274088616014873714212317979731992635019404770,46408252841299297150888686034963186487985784858083,11770942771933746280095456149244055910325951070280915264996,110355506171332270396682402819027104447519955101157,883690587417443010141411715751191153053456997543196120488156964326,5797046794722860128326353770934429125824163870228904842043767285884391,674804001871624733277173320575474356125901689709545332771627541810353699247051865416094280650510512458012240658933244,5449921675937105333832868715206263904949395924894691649391369081160158736132137069937303535011259732394616317,367555638843032493687063539906851743231]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 52060387908768591047111439871964811923224155807907771716739237417328754012118954248610835752835475174279300984560372788679995558897186524930705918625882469661152218823436337768111817780518307905576845867046322861112735304846937527049621481126586032897605125836228957627496518431084015208285513976386361605691302458550454904519723613445134963510608455658590742845626611145800144104388485231691547546832988710984816176588496576169854984055957101445968216663121102103932748887899562094916300268962413995647809153059980262764308668022311526327062506589356282483842938703156846613093827101714872728811191853210075663376027500657338215965746026435632695328581821304862629811740779032311390175358799134647545674591379491083966592561333181200069263593047414937196139000411861323928417280284492923208918516297672968927759818189145666065502059608360566813233770235871458453817134683737262135286537282953548010634132164906604578605944098291942288533284624110361714718260743442625467274673892391702806732443454062210023336019134164204959452243405591481513585476270372551916881151987475112305936769097188688655309452416280831694284892481308370028724647788003618199723478466164802399485148227447820991028834613603906449402714222292775115519892517384307321298775023369431702003932574017534902558465306123263840345278704349346911636524732258937342607012254482144845450316433390131854269931482667439895722542501040198524370140605351294349751060473061388222179230885728031736917293773883763218286580037049835444229319019421727584000501671892935435501226483331752894977504040712833126265384501174043887989190793533518838134368942333836388103080873595302604080320346301782169354151566810164651515606582893447495705990963674819621710281914229589266036738421544621404907260177746636610358914056569792886887627172997578380713762636410715292870276332390339174935934247309372204557126725745755459310700665336404578332012329741932453167487226171878665176019203830356260048923250958751638401864705177044653666087066983012641669115438885690355969710674541121790919451767064684777292632382516406941186097080286319487841934019983802574471280953120507628889813572089029614929302784418442169020045711976796196431996599315629925329301318602305194336244998365434752758378531124985473071088112259760937372039795015999872327421870452213948705418517799750870254092965499529978638947796532063959867347705086845114145971116560057077132832366093355240940340379089577395452866322455337319262774023913601053940986569274575049739432306143084965853564002121531840307003612531796049997746145491006115524389438746762728023970957624115776954273145655884093821998569759377548387873498872051399261427254511255806053875628351918260384662484162036377010355266707306362754657988842677779517683169544480490679004044511048407849331525536386510435894948293283185910375854476283547663816021576225996667268872347340922279549750615981779279460499726329836396987881323935476814535083408178347199537480558868097882351530601686762803777249414881839764009674602853478819680781071642255773367307545426867727756701891861293854883999927005422528264203933356686052724451795867309650252650083290183666512775176073644549)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [665273642082166178446395106836702136807671591034414605273874609787694986679253299241131486838854346974764,4753999269073820613670762751554,69145754588289803814383651304293652063462884898007685288185390320062132410716780735251834307662492250808407664269,2901984522646476960621228546986305709516630,206045106198705684326987515821158082391,37159692092102476203906832300877656,147921308484703962913813311715543148357868374925361297381196265724825101764187018122953789766123169625,365738052524365536109591071422262301933903339518067999450893651933035285733143824931536787505381222230000125222168419,43893570916712940227541026560747364,9927283414817623959797228604516654211016741857942051118997976487958059211709569125803007985951342759890954090,44542469367490657957002076502632299,3169280043742926342063968495469,665273642082166178446395106836700701150063415127985028968565069669810099590031643298703040961456684246899,5449921675937105333832868715295205800967243150395976756983012882137887376976814155413002846234370307312953233,81210161386983176079882215190026941058357350479490359981514290731177990672611284582361200057332639671,24989711405600417246976269611575226,196739374353883777875567064802651154363,36348613582981044467807019990558652,24097958833301447425773591923271615,388070205934956382462781378,1077386674576071435300963253170635908531075035444136720352542357329240926376614143238892476433262724818887,30506011840789337598651277476898761,5031294213900246060768500819920,9762162701433476832100094817221653950791905391489664750115136080316452704228239399976352433733610185726994401,4565828759866812840356959234036,8458991859569199636645061158058227720856459486513133628277183012742056183238668916610691437699945914142140410,45615424234137910326089469781695051424569620368343280178341512145283095540985102785898915537741186624988373014109930341378043,4650379954730082093873465961037876079897646130325266448314916834378473964105324074198498023983613718000935890317415131135]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1130556441393676546225304972480997750854703803983123273179489853773611503751462086742863425571306482936201035287254705667004784650814102978106105255230786377480636962027379893440775199241596003122780945086038791312914685053529543897270132270407849648953133071890181510592542798636575924597578486247370498573388848642123306999345752026482970417632844939284613239320021958586833692810911205589219141719576206903901618464696881404711733003642599928690992938178122377882215929917618412038189460267770256355658116280790998376710501113850008518322774349230536491905812175606214983816354898182524876345611512954989857173121770477235959260219030900854192299811447453369143370494661915936528846426757205993819790812519134179642813881603525601194488682655279650149223497782438009911327735192500684974625410852687066599581013312228638715117103404139157896540559432152970649323213303191602390258582198158460743503829970435328927127159002351810685975177966442243804811575498055789980931323280786593560770046426118357922965389457277332796517097084353636435471024462535566435056041513593000549068140701087205671888188053842231707699288822189551462466469702603616307278019256509399501876119302073771953748785742106967736835198530110087705767363268689564392377846461122770740262683888242192934140980627447633887263530002740718643021517043488843355354465727152440371554346052629998251551668146667547204757283760078113560755669335179796047257694580634327674830795786457990738820876285782059289228209529412289647093493267139235613214856865303851649534795355885313989385681116592366693445867405389220375588571632161356315455411168573288310316771014690216314312661061318613650987187315635578028983418799861905750357205391597380037450663386779438239619303791473857192255676101640023143227794158705922674075882133657610219274003039771478143160747328282937517666839935001599801459049233709321918367457474642023664896890778312939941670187193757769756899422061902632191328569011498049722103825994655535105739658660753924380670266839547927140380546489875840624529180691423330522050322343324153676924429681783005317926979836711648582694553427165045548596849817119371848931312494881513039158041602857534539723777659346327033583884415157906640320675376025855118296726020856452723649997881143796546357215162861014859528102893544120118551569230795949269748185818035520902751618423076443913609118052211988751429396085104019854095488351540354945405503907860838160491548846271109192280082450505192458501605744686583886266248483031543873652848647066903437155793597320530909290076729853657330015132311789306019591144103259245705408647658202458562441865312086483873867744273456837122497529362005835266737778200274665806770448371507503702021174301144049018885930838557063163309607157020847265684087076456081641457786453988773806289452774601585688781280527545860303898706858593)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [7493747368080310910407089775625754896253593618,79734286356,2901971893439123215611988925883110001846293,102823143446,244591987919674398055284643804702353432,25962752021863399894898354881603613,99063212110,29938559920515541402553065457264719,41946538709272731258033875858696272,76360514105272758267020817682276561548988761556535382542489516478316025219179957387961718085935103891585093445714,25962682755250377395092883033860179,5376637732640971327898820543781449349090233685096453477392484890652050535499271973546169547885299775366223886166589024341,360820050377071305671861353633035330090985016101356723296659343148823330707947817894903219535360459685956424724438853382094039126,8478221253777267435850191087853678350711291049085905514564308001301978408168968429918632506665047,5568289091081287881602718479210821707100783736370029318645204119297252873655408054919301213103172195433151002698965952600,111665537269694703665118419022954899547,1644360053834293267727412465343777556867176,8478221253777267346902866763521956607221543631533364449933762652154779535672349527597603444861033,212690516020814649356227553649929005164,5457512813435818798765734860129812788761006169213018114827224027417136647564572898491033772405891255777611636145178290289,2177945404801116451703865372547618703943794,72151925796941502243122447248986808300107146924019557113071163030934808090213355745065174872713996660874925942899,72151925796942049122553237875042776417426603718387315271066199369178885345043212081314273959517172833605426194548,8478221253777267406212844438995497713533681172608458535537442914300170134411916028544792569948277,8478221253777267495152024481620334192157157439125336258210035198574527119594039695122817989322870,8478221253777267495135738899990196037478931535112862839566937712328953268399859149729046481447031,8478229413857051953381597171346473345550343736206388850516147138341923248744933389064153891711096,8478221253777267495146596727437334995496677549203054012529413168043325218154690120872447061371001,8478221253777267406207414365731357951774606956637753003929073530006380458804436813940750960142458,8478229413857659052235423636846274822720298760258288304992323656165107904799780599166408398579835,1034939117892732837671803511441816156222486195646010300082968515983617936916584333193620072572,8478221253777267406207414365731357951774606956637753003929073530006380458804436813940750960142461,8440643870640544810857946681560529875792604852487953191092897213273282473081845203989643168174487937923262590,69145754588289803814383651304293652077937669115684309089367317783036887666214548865797236489021526040813485795455,69453588510943375198779652276361927405230414136022745469535006907884935703021359173368052269294135424,69453588510943375320166813455932135292408199564637987894340707396268870422012815784488392659466037377,69453588543536945830854666522265569981675865883936235675942863935774224055360073114620018110956152962,8478221253777267346902866763521956607221445527873506207017314306095869616661016934250984910203011,8478221253777267346902866763521959898833431680043147092752499686350766311718472216207562018760836,69145754588289803814383651304293659493154508789753480081643599940964861676011926242794919547098214422562889377925,8478221258750742737331009140620439845675456913251666928374690032556501857667913861572815105403014,8478221258751106987748301464821237244782986323046662379657012308716736572494739906126291081996423,8478221253777267346918246173436799763799276002990158446890156576403851954140549261324783123015816,8478221254772035414403853014490213398676625685890796197897792418114937782534320623538808146733193,9321347339728346045440389003089822684775368715020328446765702693994724872180479362033170597222640171190691978,39667998420455758853551684635665498250577506926544545033942584042086187024657323341621731517699898367119828870829319036971147,60127351070435823495375272429942850612377170214006857102658389624938155086906194192510153103323140749002381830284,8807608129509527480780424545248829933508377163867369167133538427954165684293641195339578246808974821800650893,1030352034990300880231622228711950153333730509800334324685578215701157931555253765707041899002433955276942,1030352034990337547874207017162529867051260835349315430907654076079054839175083599866645766254560813361295,60127351070435823495399727305689677488371527312402785343005749737809690085541761532042830329894614835968996386960,591099242406805964763277190293842774698444040898382021432052691352195051790225089807883239099045522447756950847465617,8440643870640544810857946681553114658179935192476417770618046628724245825029944001423501797307903475454158994,1030352035057148253826025491819962348739711620275481506248886219495864856038741284751021804820713120573587,8440643871188158495342800525447131625389767938754622543790068263542143052001574303118035865688024103151315092,8807608129509527480780424545241424669870453067121015288450553189425510022915595433313422616706692863842429077,1075146929900704348978407044180726004046324542126335794160817658450331202823139019125005428936547684690070,8440643871188158495342800829041025414766738758134189019490391511007877125387357472987934676339239057650460823,9321351819491303499389703042298965789555728181121563073648621268588953973160272089038939193451100903831611544,68544527687103256957353854478038901189227292842862994869351838300128802136191062511706166885939499035340604287129,9321347339728346045431934386565122223768541153993405902522171430031593208198148160779038776986833932821571738,8367251914929029404624212680571386716550096506122159953806059205711325564891140068942283227070479492215580827,10128658852009237443404007758661865377424141081845504347739018034245750612822659825306806922298917957673265308,60127351070435823495399727305689677488371527312402785343005734770571243719348902793779347372645276715505707755677,568963797382029457682686341763888640922781967418895191690504624587774844873426555387213545596588814084254,334955235183432349224998071344025103648684794317350211205410800132189798873558240173979840470369768334742058115901599,69145754592773394393848227375443543139649156671857095664690186463757500446873904211545256000983399015981131081888,69145754588292264538206777696487076514335933334030217983110299874578073071569964773930609546732368111749654751393,60127351070435823495375272429942850612376618033847673517000275301456873673459836296316885897836287494404679248034,76360514105272758267000447322513216688126077099651288760879001794379365856673595983468174272937470524523259472035,69145754588289530408043053427803149983844675028265346478179941069540821501081218003650512251534694015617246275748,69145754588289803814383651304232943675055615082218075904779082817204312452494169505758117351217185281900823029925,69446368038885401280234701568249544761499017558917240987722322192653298312641573228392933072322008840073256216742,8440643870640845192185504309606158699153184191651328770518469801962198354328188138512004854919974071358826664,8367251914929596796551984189124795682215285626879130601064810808251393922197001996100663962613455937463232681,492563259969010266074314566088209898693142433797237083763087837221641975327668426109907775094273365814093127383885994,5457581773409906779104654869709113207377246743066803582851938667636950309407662599050286175151120736622129261208217430187,592299588153653949830488991550492844367227576869552336421720999713186006500371417773820682949039474752568401783269548,1137859782681682864387399245987710668714427550216821456635491556104316484295947374250699152856496570738861,1032591779799326068977815640849925562762013277678877452997717865532019157270715961162768756564387149490350,8367251914929029404624212741190853130119515494909952711366482480221496054059398445416163924273133745608960175,567673334280936518371561375897255076902693683773584620423545075146686957343164222482244911707719080387753935242373296,567703696294495063393679081145515686041769363919110770197550269858531598907131643994500957631206918111807265570924763,1032591779732470527842686362717671397367638477156920766442301753675804198294118573352035769148972217444583,1032591779799326058036582845153208346055494120911040650650187139256051650307850367751323220117254148565356,30506011840787713942824443169253779,8367251914929029404624212559117522053812824251358488987890438306336960157066790901699147183673527275163330964,567683404886584383526627718545405574418666227162855163729354595747382824554573480299210839382128046869369828094880165,15386816557235698170082073206105524064341260944278807588006901522993637706034382358278527822965232,61388778417533842626835261334284945207377304758770,30506001937268728167679700815882739,20563296211804505208527195967458890317582936570,36997413005813602061590875504650747,168458403114604929770131063648250085952619291650559]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1043941123739088862404230754438315005935951182665439468686140991370826095261463942613377631249018940621362762294158853025279899050180348345944922423190542985347305027940394350461898797631052955940614535542197378736509468549939021024643418136800198359278271786426257506505108477603979346030819493164334187721164148044185514404363321478168614619687358840563832798090912038753572890429343466150321241150869903790368929230539108122883459533915393615473325263509650067408818246124721955242371872931760765253890217062502138623754763618116336228402866643559832006945948046977826113629708712902246099875544950731103507525211483704129402563265517159548650848988456495731621327288815244057825674008009348329791078177698669285891077930968552315482143619741972230142072683551937932203249145633181915831298559399824762407879246735674055053362425898219566171233790984188582859743261267561957780328675721807866639922179010001190598674291538453509417078511183508796745991493842996089231199454037146814632345408444709470145096903324498265874699287041884689591700015944003447061183943346168507963731273220640128409319415901178173953741756661725641146298720275688337144007340459102710674771890447888373814567223877098669205746082350649206434539436805142891458467230761314325970480074983321353287753728986279697082015610058829859979870031507163611460174613923655374957014417066795889467506369918824344790357037221118946224484297740832488625640408425261982992729833788436408267888078904605343361830679246341168677951747664049893045741475579334745652636644993717322117520323767658846119201482290899422438303080871148727324822767233192319644941841978590433004357466772929459229373129367323008102130097148339112902421090999484883711270030431604547098892881939418479491040091058127720683254273388699723689622074547384388548431553472301347885705081561892160965538246889504499628202310659819314263696430609419468037788630868328356109015897572479626498941975204078932962425055992709799589832081105263179707929530978556307485813037377348784980391574306410712484436389927431221340077258143595210522205362470995686717443246094453784158476402977004774712505348419570500621435421050253971951727666057434768051030981372913759143675105662802664558483351628402457946697050547689062346207501439545223402304550205289209995198571891725276636491104297194553518602623401958566491712073733755627168173167494299270169470207141757167680914426398658179204646584116705911575951668485018563709614091081009564368017418301144422375160517909334929955021117525534993482553166749962258692731766294378872275919044478838376828480734130366933840218079362386593274015815920750429566204222462499639545862079903964026775654857178103253190673060308791533948785794495275023465218533448473183991253165025702412150853296236937222385682838602001846992106810842802008277492410246850686222133032966085232150852691118126580849096651001554171206444736944369832553074548777470605804795030093085960991270616369142749771057663762368138842257919638855546916187631850500694636802848369690336781600641272701675958188169297355497943929497705128383576168137675101421933461046753728434825899404103192905770953919866080493902918679756146832889170371226259155580207627405695621864289732605)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [30506011848043778176238358954813958,253903155390880393487528392232583801365,147921308484703962549511002377033235198720884352823763177045325044738535972659486700463912037930805782,196739374185455022727983607828269148705,343615741612568160409747186292697934407,2896650335486922280599383893298847459387983,5159888844695209639769773320784,957917871879315626062822910633974637382914666137922129,194387434737612861030036070161658319362414793206355,5279133648366686291943709846102,7258716076169727321545649778172901950622073161659141171800,883743013771136959699151272264453783483364284415868284104408672857,64284780483442625395964152784056235250158006090193306229418597,1481004569150229626816968326747570483341926,99389828180382568542418608468330082004716763589223,42597625844085420423870014295222908,1379961910850093869435867589233317862600573595280321162,30506011848043777960028193713597086,1021393056021610034744166572151565942373266978335088409048283379170437876642181971422933652566425525660319,25962752021863252519119547878779622,2069001871613459173593639282693170227161908,37403942492706593169431630946872117,107069505600510984579191535567044435820739812610088184703986540,1481004574261485996757152102446243787320198,21905774902142890748511584419687354,180786690877116401986188154424785021883,15386816557235698170082073206105524064341260944278807588050460324415509399189440115643914714721212,32454083870705731396463146419366846,25962722369331634455210688206875583,10142324025361441522929803233078210,1379979449092967072970291449222369611018745519815109572,567673334280898441343845863971290507621903232826338764868921912293380596048234611609775121188545517079490857369971663,1878273505521920984057794745544418396442559442014237937455012549922628285144919899385598618579,567679797561875460518638748589513846983163721289545679392892085347661055978378678073729805909080302163705906709244894,204715715834702798374653448307358870495,4242450559833754342345534604658500797907160344749114764257,666178349771873440103419086538918113545656929172437973040829555479563514068652764002692292569607240530438205730827235,61389491818129038011309318877225190331991940410341,567677242310842698936200158477519952616527415922185840585822044057688032891829039932382014541886359959572225277930470,60127351070435823495375272429942850612377170214006857102805524164099726783501454245380065742199877825195296271336,12775697019533010758309548889652850609198982398276253527018,960866084763298995719095220484887620528316991672527854,312085186484230301644795850901105253913846313564503034978510173414584004993733519262667058435650181055274224474183782934704663551]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3230132672061423641731488412901758062196578366153643100441601629766965888196844530338158762526085409091701269986770717891287655229582110685853758181495230021167571591317756426195046922167454292607882728153136859312869732830433005425514578039071155378737597997194644699433727593565373198205674607327566219757031205000744995835303052179751924328078631718293801350508007226669935942542851728750436474900313934613757169694481808981516974923770045204431247291384263868423010602667792333706146994488357869580581944372720893149389436374847625159915226054671822897993477189972881397992621493458913479650220297612015334178450411166883076795483665709812415603774459917692556372258216751200547023766804944562810154156931252253780071133136685995468479938272541189732868064503620619369069268295456919324584751120263141866418454855437189794107940724260330028911084142021035045889203398039704313680353613256882678655625009710866895657845770962118472041612397876592716224469699908082603161441676433777557835179669965396236238126048665784231365971166322471259218714549303480554607113106461121034685361329583762219760685778574288042155842538506176149344933069369078527546744202340537306390192450421049241741942126131454425497899410168677702174136706529194766251832528271069552483841363507421191874010411026282209016161455185463281585585059179367137768998671132809871981096028456986010235534405849275593280445960519372143806564609537593336424413633497944307553442065050921718896402050139274078551738116283417853276957179875539483434030705866195565596138988581366587164707725374224390144656333956261359995919069215812292609599513409119682471343124883004189521316768112776219133812985888039051015509255868010716291231688854463449077258614712506830781897638860576325737164644258114518195308443648076032611424722439314409601338597242001209092069617041872495670543089921638355942117417568965373728577070578665945068951379729385565053863449105780360887069112541470469895643084780331488274010256598219771536115067235828982776252286871820698590405767973338378911827223783254762960949685216349985430455180229311105677488385779748411736827811882779171350054092569578393412691431521872473089564386672990719279866216242618767368692241205605227747866507205117735056005271162845494841933748591752848709975934567077742017462938336374130198103842351271530410421124898942655484215399443199843939972379574669031684846329699699186257734793823543989791109572267343506483563431832777296061234330470102487716464593754478331015259751227037007954772151346616067859760742043835598528293570797033558857894939786315856794478598440835789102083510794250557320448499124739224208074597814248450467577875325889534711252199478753294828464759184191087052595829046051332727712342057604830376369272543248467622565427729817104496545064806130580643091923808447861286379165931520010334842933964904049145028742029619327693120850967514912717885791225627259158660830721766205985804613957403212697131443411032379480457148443983242222714944905940501539317448098951279152208624)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [212690516010915964745403122748622679054,25962742118342052648240021454498915,99755203720420942364847687394837394323079843392614,284706037646750979804315091411946665553356689416163523608497466494,15386816557235698170082073206105524064341260944278807588006894875312195651577490887023235323505817,37403942492706593169431630946872474,42090544034732784305184061446418579973684278136461773504457836701668515847040975916485419211576412989883236330652,147921308484703962549548068511121999705068017099216412172144358319518963559426568122363609147426254171,126048801236874839409312355465323579312109080744625087513598195810933629805679803485501432341746265481,1032591779732478684441086719626579584082604930298118076505722962360520920373301929649268303248172601421199,126048801236877823470325483835358673546497149852295529585110270863817458176679297366300180429022539177,8458991859568465382941382407180939952804699589002183282734880679754484646237884088556595259030846565915930111]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 497005243947968482000301087037422559690438638603643645991299078575749230937074390502582307749267976587235005403292447174993665562875636060686259500954612204513062372490571371989380757505857458584907479844025645857287846547639194144048935061841752321729868519523490050325784127624062539606034727777213835377411706313570295212737828358228456210230276141522994607172125856717655829576497025966470020125696693894261671997866849929108505451044933599434672994101190844532493478266013219146612743337675751798361966109685018652538865880863368952628432555714746194768800635839863579963418266401995010600839323934159353144789123411690486621524028032141391343251841676151959579220847278227171517944325426281610924871401593535715860102512518224199739141076438900237038398548015370430551081487894065579343785031581928844124694690837119861583184598189106639384235496726611891226664848350296763517674969091607336262683534541356197120611018016040148518968458565103135265189641114457758667759167841264557140895244853622798899024986452732703935578606583600519759797429589393413368037130986671515586078996406558489130845675542410785209761270288227852528562856292123068454032572111106727956513595356755675380449273754253724271775609219618484912311540920448905703638268015438856799601833414152391232632706562214055088231467396973281728184628269842657667217309249982794546362075589926934577565791341536841662398639349646782259934519087572427771196718261682338095562917308671000485351380317376067711868962505659754038429025756243446364829896720590575905768518795094673404812227190275328829992847851027454600301020623757803813259718185612904407031951295061529329480346591475199898736518093343307544061649365002425265417940085892513202745720247815151985428335059747310157466641942805039646484290568680094320068725127753927253085278432661815401715476638554116307982993217943072521958051033568950307056054154611384135136682620951625007297499713374444028577757380299712170590181973925584871073649589538834197006715295507196729855462488021255336992652695956341722166723002780093173907996274595593493458265483592486337526272909677318528027559855932189415589710464841864249076659796240769307895070881165118725477869256584846497403262407390623010434867637413411507166725894301463307280722625118211306266121456922180915656245845611682594498186644850246846265879280006310489686678245268762185685213346561728475772930336601064887900563594902423126752066067814385937345175342367703861808039174983919302246633118464251052866524754326754588992517266684580406766943597869359567838324673443909825515774219239324388795959078468646045308870300095914245418904841167689175513370477242580207033605668637484760394693480122561914697068621075001661239411223730498813106089956890648266597255054357236779360676)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [366252112566903271843007535672002120038162586438719677870627911296937555673989511252464361570125142375399555763770222241741123130,23237964558637550778164853645565588445547966091,138253991913213185178547718289151766158,4660955911744264918537110234017739286724385223548942335513399458503783470731834264841642312583431444898295439,568963797081648130125786848849933661245692348678655738570284329406289076221110291974892729225411402247824,4660951428153585317336566572482657265544810438995226365180580659393116345590844423500431833926719676837113489,4660951428153585317342534815569991997574875823372095744671581128653966840476290225937976573935423553320103570,4660951428153585317342534815577407214414549892543088020953739056627976637853667223621034650623805302723686035,69453588510943375198779650465785397773581072395538631583229257813670812379730831838252097494682021524,69453588547611017783568101045499115303906621376644853659089635710578432209564991442119349621540105877,4660951428153585317342534815569977522790658146748294562744118153898711342708159680535795214901633548241972886,72155595394727085623287326852457973642992715062924062262795620952786445319077335476878810489720339597411869634199,568963797081648130125786841434716048576032337143235263719699780369641024319907725833521862640948933144216,69453655358316969602042758477980803754691547542720194891233052520595295867249875818157915773847318169,568964344695332614979630735451683258408778615348008435741334598266867995950209420367590242761576630300314,568964344695332614979934329345472635379597994914484136064582064000941381733379290266400893976531129446043,4660955911744164781918605965461053709062431996158671067540261849266747499831635973957488535808398720965389980,4660951430614309140468927008994428395839094169280989487653672669839372195892198359311034284777494489489059485,4660951427880178976744658325067897904580788404409484557294867632587801707145428079213739087103398357080583838,4660951428153585317342534754861589115520842357138911156436615296078753120096930186818838769594664640657338015,568963797382029457683414894478757021825031512054235164142873018322170322564044814336579474711544837811872,4842031312568456170333022384548596175907956952736659950596220884069288574112657828709332360206287032437079263227909615265,72151925796941501508868752523511336287829744077727351633251299462809149486607732486947295034531068669677048802979,1611692281590009244450013146703256426688164,12177148891652947066021446215027966631687073445,1959754944575300427508532478706169240648069739876882296826019824365435048001244711955295678120,568963797382029457683414894478757021825031512054235182101805137844305381450924038754265220243643925900970,269415041646639487052476478322663701749358368716336812,186770164217064526460952284630459395762,690804603644619989611093494750645756088407937091414272598508024931650333769924432785048223049847258920363967465500340,72151925796941501508868750534036265440037013355799659492203234163486820656055724644974030048480058342805558374069,8807608129509460633406829899174347903309720325124925613352775357802558690064926108594474649894715675501506230,5449921675390225813411664872033903642760294872416876741870009050127101193632808327727682302723360676961693367,56670296388592740983966782226979103419025220523868737936648883201160018696497916777999313356266289862186876645050,1005714842826414294133696414918095735286766937413821409342836810671281027153474411338807172930120334814917,72151925796941501508868753020773901348202888140825902138199107377563238116630163572352645416313107455499246350022,4741423215447932855260662421697765612334512161474651581644445719076997535577930385418918640995760257144308376746920816327,8478221253777267435850189210538232103677214907140310452582855488589882261190014566990388217884361,1154357429420146075486035416504971318570700,137754246291051006773520417238839767760626071482062,1481023850745009956058883831352976476483279,136925088326930760595301629074065338065,14604592812841521833684405522443986,568963797081648130125786848849931894358187650293600195580783063857243802726757699722123748897554694254299,568963797081648130125786841420240270412513732031755216585185896601123910674597720224468290656560113364701,2582562669242631330251227888876026301773285536803330443830955331641236214075612016174676916850706078653237882020715146978,304680891188065929563778788,4660951425692861453468460387909711524533717449468732991651902062714604601810467042729673274279503919235313388,315254232121984841896125769502216611067359366014892203082392616432399077519661497531473196790631392663324517501873905,84326770546041052895469697607855410036883889996862644868491314022009354659727397776624786514302395107547232382707,5546274849882225553863759474420,9456637649848261047737182394934987887930289942,2941499085369934520517666451224,665273642015408424488728533132554889469160915615765194721975126687291024138583491453911427319897887190829,312791155337428344778250842897326633442740235154699225184825467984211510576375320579901701276254141277946853799866164,38182550829008197893448698083275541039675565968606384448638278103906019672154785211224219443579545945270835588918,455768723667826499756601144,29938936276056856999527197572902719,2562385144524213002665090192476156279776913354957352008922446876661030328823795162788187159115381539150509068457699553093,94535325958626838842501085080222956896825816255283817338007617377259733377290179673294507800307742268645565794327424576044455894491464839007,167496358476315308986971961634729799558,30506011848044368562120718799253409,40891873368057206688117553503121317,18056800352136714341448699471036076062371738001560912260508615285415709682301543146999476833791910,30506001937269170889530869017259943,22828553205509627530945715030676873459430258220979661417796588586099446279485538807732,5457333041331352357711971874719843289102353104909722095151176877278503099898396465693943156381099720865662610266547924917,38182514092714936693059217749252744067014890935033864336853394432236886210903051078760890630135284219984572690358,7405904491031576252068858053568042216873254271986556252087,69446368038885401280234701568735256451431594047565747445926390216611638518389734980283428046143781075201804054456,29856945022911246256150563133108153,5659071313056892091278840159510564924897707087872713927039138113568525632772076583946449047547659329479329375797326753722,120974352615259122691546873347147608002,19879361790617225818272896542850422942159587590279017457991322535710994392,164838876476180696689183969887014924249,180786690570103643547223396121772732378,108528628961250020844504315131020617947754912657371,129132441564,39667958171307181100535212042621068518411795003271329318700764681094065348285153688522764153037552217305825387548115690696674,41383068744703958960047194334279434703199264727699840288698341,2332311860402012351147278536650144989743383467430469536884266564169712,29856945022911246148009197032615922,4599945386497735098097068380025635339358519991150576286138650015046597143358059843945998851614139183110385494289081806836,591098637510306989078023314150790033722191399588073448877329386796604289589422231201867355714194102232157070762815480,3114405128404368115794575498843794367600107594268675485689,1556484491091957805862646773434024489358184086563766853368529847808108354809588589428021211135]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 8020899504000841788184466447204663132147364906757014207571153470824420593998197561483969314298469545992416300643390802892328825085537567620631493283643409543752475969864376680655133353015429530265689880079652074607491996011443888182365930177503108892711133887929865326692812566532747995370939431564547226017326272166824306038242090840080216990672903264355263390585054885412848530289401784810451696370144489410752427987226392256399281965962297501343341431163454221695093731858869310481890566840713705496117728573828379369113714372652065736387119266839022454309204878298905895201236388203021338841776983692574846900568319951741940571327798215054209587029680275043699564233340573938761332269172562979460792728208312342030575828259015820759885187746754916561389494656234767873909087923212138968033879700136914040047202398666150299156477727455252244774500031631648655136294088860075392303289552186078492492064847079354158589084480739403588457641664225453436874091544534635754315437474447107747991624509576918274544776728987583166616385355217621801678598018512674381714193566831097828817762156088904189617104892133612380832296391385337817909823194337276902552809046768909035276565401900849397765125587699508922273584237972647225461187109567754873429399101362930610552148155074646048613931431712327626018494032507590755263339317407207956788657735898455990461378706624719966498888576394351141626673012201374611082448688199736478062733963643873869018729429107939640142272489199215808394464795092095044477536318419598586238667336050413433376514178299537685759351979147998176408011424550939855279270585191131245262636440082120498861215468967692456495968196007139621815239888303140733361520012071042714576595929906486721624402449425394930560412918250867685551964226288946676971587591720992361927348996747765760030215137659970792686915420937382431237951603541060276155379009390279817363621040505580715045812194381563172682440657230443996211914475870452736432550905224774775407397017286399699391455938845290313077646675594360689911603598412747634363450125718894907479820037662644297645678251875022406198701645900235242148464222826063768727444756828371678572231100080791668835982881777422792388257792438633907502312243743303667925686082048014373749721842620445137294013391260459737515108796415049912266248788611310623650288552424524403341059863569257232205541063785498543665993294803515034223419618073617438317498820589444223435928394006429279430062679887040063374672299954761715547840223441942520318411197398136084264435505527276531812105521496307331278743555609813992824196643719990220668713546852190057023870310232047106482416289521604885261198118426280784746655647566581770315343490682933962616631869740271594445413497764941660805214018056900693132642726981693870384615800834663848354772367993855010065263075478079337001026270100105764416615646468585945341195656299500185503902080723427985005924432639022789723045660094691982157776819163985672255448935618064436940593273659951659644976902793719666210509287216052993602267963601238901116152802294771174548071248003747878698303325856589022754278731117506871175296767135471707964693858622521907211430137440)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [190000548228998755598467623710208067548606455388684341054945939804644643687591866234384384,206045106198705684326987502626213244930,2814900155290158384584053951477485707276306,150209588365210657103554112963530375197809923939796353899126855744201546059360406129979421,42090544034732784305184061446418579968256192386551908069890883918704713731662849373678134094424911394815661420574,877113390002290948326907131509970642595721003117718790441850220578,12132547385307178685761299984929150615064686628,186104251976636276281600811144864608293,334985658515652789990601837771732267054,13069553010992042246355860416995210182237063697913593573429,344805736732530969028067831369061007099954728030633230908546121059035859536528374221918123749041799552004389829980215,41038396957650107019142547518654614109157751261088598389865336417857592989300496782028468039230067347492345851963,8029183034889427869910162629712108445911003196,1782784784843392458291260731496,42270324398794924303762783808041080,2941563158437869562961677037690,14767376976243259226904709573685372,204721233283988656893051901059554652289,1154357432746055126354507176795687071821984,24214367870084868377241466560900936475725844339988045034217352231539208162633443145759094954363609410850560223724783922786865403178102970,178640605980342364853529242498374337070048269428543274979833249395434981758004132922304339225603404796570484423511013200404602813479311749309,21156353388898712164868605025187573069293175769509919396913758477920820872622942322934872051333638409256843197651397086654710,95279745227659230070243993000091030345841221242596439691852752221187264470518166033287365584919579317958553180560513544741933235140049350937,2582562669242246017999330391142919818510415719172429698704144357406140875652353318891586403221302487096067193321346412830,665273642015318793909666281958705900112847727913486193188164029063702593030760935504131144641643253182751,30506011845625926320794537317675308,75530330530726167151832826428577512783523104360283389867176254,2562385144524213002665090192529122696727903217851538431099536079181553788037139778861645208720209716339222858967319425367,10275447243743106421209110289069392801928624229114546667089375389723283736351442198448263883920177370109161905,312791155337428343411219192874361131699794665478357981831799824440682525613068597396724289384604359539334366346981832,38944762012252443229196140943815113,173312846961858250054603623566701381690375713605486613128332557347890265861977675141899994524832528835514780804152088550323630547,69453588510943375259495464042213187125613259650407890004685675256504079876276852037264965173126476245,4697654129344914986046899126626772254827132032182130646854772898768908083448687285236503875609452677215400409,38483182629838483195227502802673915234250068712062977205347831179261117838812473686129460908926726315083194020316,81320599337386894543849953790957650045045209100631305524981852051933644969763031568442485486851297867219588985309,10055271376608059527571490448159995315843872469782346225281536041341466539656074184299753223425029585123979747,18824324472458768444223765541564900,315254232121984847911298947357585089578433917435626943428028682683361323202695537299527548411741258118838906863596006,414716968723058703203535762982033985777342300431310403530779636201,11062291284866712863655608865889468765595808237,2562385147680690956769008423452812424598590639398484419945824825708116238197613587337504552639029365788647291940191187445,22896972682299081110041539154853687631108195673714984359387048867483612261797612721088180489343401091537210090006953184749219288409289215]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 213299058014200149811062596722153936641997054779034627931335150297288404404356839147988181659774609529639362369776283339055592051424188446257933621217104307951131333193291884538226223931875500195273201086060171534212599086310789388216579830077986537103333080276629616973179949003888679172568323807836571613041647941050337608321892241402756144739736891092030366586817235607087261241453914728231147050343187894296472460714092379317292466429740212483804375972859917932145129412896922140893454220599530515307432466649486972791090004568245609608501310179029275713243935339137319051522237538934279194207429675448545144060599928177180562312228638382357987029026598911375665868183861533583854365701103142496806942628626221657328657596906462797828925780426969908056865717858568533598687295666022343782110051843823194373581374254884207855711423078840798801792878144053136994768814018070692805337462927943546388309642626526492655497357277952657619746527344745172332349450376267510916681673716616983136522893518047007995009757138487399942910730540383037638529257230751710982476412352909838433699932841534503759495056447024963476035211264499129644835321333283608925522175690786503664443580285863169164975163515687170265021292759064909240652428901004002116934990363103659156686674602603435648041268856521516475401799318377862587291422959348159546600113386117215934403131687660079157394340436844053982042903389614251164813513456951925045637226651889501113304100500711065593957872704318239458846015740067644727550067575392999766822637228848244307445120260698556284724464276775445463112475923788408151946312044947588706593150412583813360400861222025891137364327879717530431990775961578862363867742319264522805198598354381528833774919370401999070944274489833690354459098914688799737927413581404156515727689110796738975307130721092561187591709231046484039625885177878565611141898756695509353861966699488434502067016615860811151209750257861194211783100529334645985074278917871665373224479307642543260636604417957295433002151280264571402382367642227899798796294001497830390847592759692147390904492501324040644144506295675961810821547856966633392136174299943324332449730697162960290916746278033674717157435372795605683352871918211448251435078419287154771694156254453410258231670215253613377028288824376117336724615198203252558060422918271107535260959220785535490777940786517325916594105242766293977780687053541629081150115739758069166651037344495046236715412905858191291423788211451662709624496760035449594534176636403571300360007047005932660701277474223639923175000776349999336675981199644603830855266163275938523720488476391028865076762621512572996976046297262812612562606064832415642327867643667724576257848964224962671036180743445530310358867863938764826170401788735286011528541875834377586839891995320647241747900615091268698476635276158449771926404118677652532421288942541193022294306891992169010504789952996821990568542282896623579638798229495373373524684193398701461957447081844311373990197477508744)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2528900873747464027699550093883604260192069531583595681008260254358315116502053425344365363595342356214094326697566334835925027238448,666208711785481262791408416978330117994059868825104382750486320886508416011798958527366025186763450406684616018932273,28272680760550260237964662098270874479873355747790918849303872844840841803,38182514079275920626283459221337295375331686232682558311085910763482334417294388570387686593182721058062140027485,72151925796941501508868752523511388163590348092549434169799231675372242031664534449120301618086966589820948820574,4660951428153585317342534815577407214414549892543088020926799196768595688289004373988465610788663439237689951,315254232121984847911298947357585089578438440564112776091912415924963225074096055658303549996274049430714215970222688,591068576128549266411956124665386988275664432813437933489783554188838615782708837056601078593251175764086637180596834,167497332467755366648252224447805928093,3733735970368301969457898140319,618752704344200151722080871946699386249094582165169572991582974626,244591987909763624186083843461717602979,16815703892949183314858960153636462990597862058,38483182627592176467190647470656824277651464907409917095968721578370185534401678440969825964551534547066060649149,50623747136910075621283625074216897947877151164012638473663169,1372160748021514107955959494020272506712774,2057532671439355759649417871749819392378540222772847236856554565934445350389884873852098753324,44708509834827059551148380819336159624089080350598281225641859281921275782095190599065649306047496867747600405182957012235063,16821940996632270263728340039634801770747018278725592027693788788780101516360511730583565869855566,21156353386432479379461714929092683997108347710756053689986140817672362850906973099146268207487301864524281123605691595076568,750900672413928890507655305695902550002212300379192914675201901452779787695625126086055104472476794851268416682817969736828106042909200313703892129931179007]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 32755033059643712195133601431839918806310882974065581756242407779659330590046370418322423293189701212095033516088021422191566681217844147117373816020382341719413032580570250438307592551268845415238876793658446933190033974541491964907023590795381916274557779413527621642733360891342768327218872017737277616022439888232818351373280810649425358291456577772697869003138511557755137241376078249015126961163646754322550188754662760339930577827877954716217144111625646806888840552167276628358828710173638283365966019552466023935300178630249175864151741504654096218613555596040213541663806271728881154774060776112940700281365469908122248317888757571332233783943291976307749505877768041346741858911060703250741174842146846758693814045822228748184500539184469539048657101986869346008344963669508262851437771804937689620804626933079579510925647723585976749819691544853505034252090148744744461984526280609966689159959619271953675171221040995543730730296744563535613492428664787388114745136602525574414549857012940524856015937478606269753804124571395580278861446538930351913761717055897993839122980040573426564514442081060852664850545021478709157178020496942240004005167837641275390103384988178469276864820433012006555439001185830604898587869881982701533994087965334561483137442651699955023444314531076940608350652735661138910917902284128992165287470525889476779672735508105312925249883688225474803802522196912257765185294765930101570199196692526264971533978809226231148358976487869886515382601447518781459917153144766061108307026750478813579165720383736296157848300204228392698304197287147966040833596282585479533359003724659477673729795684379208740538299974058303938175590202169655582232390046684914309849570573403259415493829614730917279181480496420479751854408350289374374153320254248707113001334833647837989761290075648181033938836753748599009063084531927990859493845834213592588589170844478102623382100758981059456214339584750508451252132137521425265506618291165042027726012467693688232647617646648489250749511707499107102564480784020245425195717173570873789288152132748435158189834135094181000098775561301234373290828794695353661180293949199943266857426066432944495333161571098857887200831477699066303722986912303868543763405412332425440194723506499118158609094789933121067526309563153518596182144470657355116768807818313451550931223153148556873657290701724427810513332596027019569558022777745229493120282439699404964466887095890959359556881964563796971568585553918654221494010999870729197122780156586571762759748637719361841117453455513102767219736577954575859195901273487025724033515477709400195675810346577504517346134812708252053023211471037723605280551398340187704956652023370604172023829614191794164174834356948235858738652347603004889553578271271043109563709205787433744936877279348389737543993333116255826134528783445794754699147609276)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [17201286002218911280770969779352591,38944762012251705233330202360165469,81921826238576995850267070179765126017185829163086330206665915066301900800287147394107841559054903432125658281054,8403947892784703666672173547265339257817725253991309809732330394987979777865339078862371243850423831418221683,1372155427945475073750765505226260838134907,9024237776924909151973038054256591992318516038627437884588,4660951425692861469770219239868158644531831482419817892375773467122835342989372051894786681249329318843233483,1075147476746760331226419650594310227866385121307609336811735765142966564811372089955766609538107572335844,607226136796366375372270688935253240508198685787365104567428691178,13168797100311467401855676464353956280776284427941039944995,980124882026183578412880335027730003834148,140912772552032865212322556941645165862,38182514099434170919682273393979058477290118848521212681112313945756137297113502895872722505037297199013897024807,9456496089059172862883842097022919493389169963,38944454997077333360948881503827244,591098637473604286793068283051438497861344083893081757092353807345974493157126597249784783380816157179078194424296752,38180582143023354324571206107239182461568094173703352903637237250878608862930678482157289027295394651110310848197197914289459,39667958171306880431998095058104804106235113077550938763112807402983155597944709611862574971187983626229935599140357487572280,30506011848043777960028189687067973,7405904491031576252068854645875623870574072389060069176647,470418572277822004653237399769694198670634373842808214356181574759541337270455074713454784442373645066926003752908128,4660951425692861404575617580729650313708935627196964925797040690298235797505951861163705582046660270781216101,134470283181828375572433781619954354900143692100970,16714488300617575247801397398779245,25071098550059455789207797776299375,36347989615260735199092076455146865,40891873363218994148061854039782770,23192492332953397867265841787190046756668144215947497779185718476858167969711909057915,63167640486021625378545097991003209037883061063704903116202706033698722578642635262637443,13993287052708310596115374367231850942229301824540053220265646512617313193611438214609724049640425269193938612010757125370073765596214681,312791155337428341770514097941692750545021654594350550277521513069103640030960379987582518993563464761104431287743920,373700230167262999500522348339628228086217354117033451375447978745105391390373648465313709455467527084433914933444088872537535929,303281738853568067619086674341552457413262540450831640803797484726351649312525025378617056943860332428034948703248068745676043736,5476950207682244258469408519641,18056800352136714193234825247271345920200877190440390208323034913395787711795835616870670894675418,6344164439050007765465444649699130751549116268845085603157086961604122328272474429359329975351537028173905152349057968049361311584626134749517297130,95279745238762772086948143424537572669327095014643994444014125567061792439146526562961972725034275734863594280465207208654287304750394357240,3060325610301572770359120311802,829308994003644063298008924411763930261769443253740568859323402216693810745518069108843738764428863268725176248767662365792819891651991071471103]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 3878425008888911273551201361929621660468971979110160079121019566148133005902118408200669470648084547235632814373944283177170864288436098605284350783884460917155116444119329786934273719833759631769850381174554491863577082164368543965758044152115477574358687150466642382886335288171931774807040911315864298432575637846324902554364795035829999445858444705217832464732754758897653606002129074644540338493339635308175813992578609264250259203607016781994815694299165093759005982494975368414163261652067962916194227399156527951595706432024477311530330870679285904985032901475969574958803051187738453793817026645204835558773410538681301836667055935626352048808856192352169663706731781724877349677563522703798394158432490489044580484472282665135387061729298244227977763421617234755904323187214949345381213775261770154991910718191697923774057896975298280595956603262580088633436162481172746312861420310047719747169086259148910578801613622880499641225285130705951220149577039478069830046291556993597154453932074427648435804698102181771264553534834964825417482786171520312425900307871270712542357789715913746874245269806640313883900915993400605891911229254743389754763274433036328367733909385811718440119639150662546457097072102269856835773190795381041685954864006532991325511799832682111053808187333729193109139406296517739723440266633318064602228136873363162160547890693898140618639133303623865088287157457428651323079257996906081929984711552862707120797786614800622754926108797629937200283638576403009343482559401933943471360594265990127798812527254912700419902549958525775861122965574211001375258790410307489742511570108148639816397311562269155069442900434603601232210546368260661099802427127098337846950629070936796812910677187202853768768079684046460952588534585607492833136746281563528299314479534419746701695415922208946076274186300016586321966618713354578613574815151895294886362963757934559425984821531169107951891234572187074825432862596454899522023034045746313925481908450769100025491056281655948922051586615802599328398639796861994197810048641052004538062609058859583975712896099473771601077387270741758843433549645738253636506087051570116881156266780191084678710593917750388752643144377657115450441168099815744020698379071670235362851883952966540795845155742821743905130305058058453821235619950109616210414239658588380134358739336662603631225508488570441277805518359621636051432357308422389952892392799434222255788565885066297577621132510125511395335170827640837518681839401409673087837486964502710711817466457802359663861445323393765224617979090466255130728218792138635300531280427822243056438527881789409216043588791248169275780519123245978940032643156030103642129022167176074682058133289807144835097178259487527298151068591281334420424233605794605371948186431454426222567843200579012608284005221690191018449876805812960295275687445887488912823448451595154628794690715856813811798177642077203669834694972216426782311397601878609536)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [208516226004187920631697391975400610897381630905569392744684912452359694147280428031231815877195980118074510873519897178416461456,4064389316622474199072274458510112043745570842627360410711126488154813950269037236386012710267684557069334036605825032240929560266120819670335437902423154341632,1641592417758575977114804944107430790924612204696508747772594041204477996854272047629626332922988636307893247638612801190093408810858,42090544034732784305184061446418579968256192386551908069890883918339338322330123806386489715459204031479688574861,13247764333598466981726921531977709508840503184,20122190605559227364356644617631634,17201266187924727652883608269272981,20122250090754181502035651380164503,1121690322195735973319340217531954862012315,2783106833409340887774589138845,315254232085246308890183251110514838052637842257078770856728761109749032526363119087888797780984448878664287646758819,551666269263601984892532844861231930566491681472748935909587193570203587403003532176954521990481875786196655599105956,171958756179495753298688665298196242107336017138744705079318319665682040018155253844500509664578886297912639403084053015248877488,38483182627593543565696194661022693806440625035745813107442755910532512757825316040719218462496676526654180407221,312791155337428341770080197053532614713421119984237420680677732561568606193842002969519311882411023381282716586719165,30506001937268728167673103746119614,2484484004688429609937211556988340729625064254102108773489711821303499699664514605268792246292511066226903903024350199313401632634863,30505982130228099601588701602035699,42090544034732784305184061446418579968256192386551908069890883917608186068462392677825749559138664025738881120246,110538361438286322144060925050273163711859747117984670326265934991366478249869475604346518234544088133135901216283540286649522821225060087806,447611993746354213641298240307736826285733374650248704923738945535]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 496625287843991186425596934584812845245720004261383552332127280663629906048935895948990868292466816482229068537706693554043889129239246991133188932146234073061183300570436152627594466461656991599802746584299810636111349849456510881838406209005541112472561376790998519052543456396323521045607039921384448364344567655446229265740727260754197268227865784180641694423883479209836569718877370264812794196436810153172474952020945360344758860335066931302819662021339160852797402997686245284767896958993419752030238595259989635218267283150818362794821050946275067645417057862893493729397342159799728399925992491308928628948763399182992497881735099793473906637206552413609743694327898493065572597961708215902421374433730920097839609222526521976874022710172968813129193177771972254891564834898486481144587868150124415317566324841108830143749054458603853216974261788510498447065422211487195466375971613900212179373685005006899602998937566656937383768896880413245325637593432042715010505019940552137075563366195843399506125113663842315668154180647146544250849895887724350057761451954100671168252774490414552288837441624012957025092099546228089444598234462075622759786233342084439325788762137042700700272207337897518867964084926872786423762268197033151816519977532943502877745818782843041058326828692642701373725843092500281738350437928941068251465514549271165098728277344598631306940353132384689278484855228660436631504089373517766217325650155207247989413160264960031408485323057231281452252261746051737335304300228522699035249798624342899689058749369620703693185047862747014343224905329315672714698048775678071177885380186374193374711419843797610577670800078220145977182940160803998205963518650671761041657327158548118997443697231853281444399505653604434509819943945558762190504298055036105501752391564484199069688442488370852667754753521476946187851903574224421181131454507436699071791810992871034224043103350089045907559232008115778635652573131482941842128408500704246472162032768895247452502509669931052105659511794822253235779696256681024881795309812876850721623937245251223271102928288658199024166316117618033059882937995923276159951318851976313792623440655564438298428124143290611931138075520509112102728112116214862012073963385856352485522065529556258007433207758914839374761457466548743869266919895141131025233727658921735153312265680783486575065462716267709149098422583488385297151746491755101740447454788761242527708330533411503484857609898306667599921749463656749106417014914021769659820147229228814105925790119282604064251137478369820430738189623913560601338945548937361355497126780770055270296635412968042534158392344308447575041900182522254217215212939786193375654243123013121260002920833574657640714403329237438110650788661261362781029591059583228684133766745975253664325997841884056882515280)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [8478221253777267435850189210484308919333798985138892112470451112541598006873202154868454300170256,487110933148297466360927345845379636944031776741899306779086993518,285802113053397515004530094914728835395,74124259742005761284211008263568474283419409263350233081952612,4660951425692861404575617580729650314371543729575507606333729341245402150548631417281234706394614141491984742,1101580559825538052689377539030666222915945108418607464,69453588510943374530942735602017250874704395453421934852531082179913824661239022433360851115683461482,616655778060781795332313115220236823572936705297365357,244595152748048361155839798322220513646,8477339848496753085966149668821641830652891462308571118826148077992055287068777466949968018324921444930271599,16714488301824730090027308998474097,38483182627597918067145765160780566497164836035036157300493252639978751943435048688639917924825165668392009578877,4519252540884175267007477776764901990479562546923304058196998700026248431685448168922891382060085017243041501268496464338,30505982130228099601588705628568019,4660951425692861404569152014405905795588895021399231012990060571631025087985988725812622031039059928012667362,4519252540884175267007477776764901990661739636759812275070759364738969271403782518034870045626810488012560049772129532387,38182514079275920993438824590936536263905487658126098906991164145729142178365522334398005283278059744180121483751,2582562669242246018001791048208300706925371840362689096119652023376873751292905116795780558602905854521946892016073947629,754366863912736669029913582872715692163714499660560879,4519252540884212016745769683070486574009491985313746746516861924663787934612064259688867415698352408897582981127302396415]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 27394066241638588412581642719225865993805346209430566783077572175136561611786333248694075288099390562492373958448020025562192503766150659973357514055089385258324370415886581907952867053651405018214951901987454305985610157826277480384166964771505822926441039751049206630138076374361185272054263466905859671208510435110443451667063820114712441550557750394650407238493801165907422757795388068127941387983430009524312513601881772812146474940003416412559333547480434001054104904053979649336764446415909454447580464866780267851839505922113466769458241740372420966762152382465966355435049504348697984349195330191409583616387165620549946379998360760229940505676495261948455637850138183984847139773425526083203966856039529681415333264373941129985940847564390795575286651051176685742477739154462565101254388907004205271083206651087875687571912984276261404263964512522659963350398802265716704135217606941734067803969834135911123359210435223512253294722209609502787441154848549587517897636691820149022535573359769684144569634769730856932569203452633530574456331344046783122024752011208603452082552370790623436026624431689125678729007466771811319963989136336093391544680894417495672750441534265777475769686798970514885634143555279835621996338080446178352302418587806099096372857290287556593534942765864821622095596955879217948275927744714333974130099710805510350701626001016085613874301193494816725702972967504517006719690220404498099727636191719692451652840483777435681662074946491939879380039851126639272080817250741607621768064159911658727237812221098093714294091444862100889969332566354900244099489844717390359785694948313705814511064228296508968967825081489548811552482777026819888730990450700718343327100628891565958965666867993319178561370111605885010955722539275223377682107839046149781556059709523465925356146713767876161228728625809457749235113918142337343990227099219737460988819151480568157495636578257789985404983662334814033164227413637999511026318074515264331374749804244176591949325818796788273294264075954319964956782438959392722323193164834893217760440236312898616780157242427854373013754393555922481638441513701154929890984195996498855672174108570001305592337889678148807502778570012393243544588325753224194183091932593308226446469648242754606562010972247243376973804516646652968024438269045566446523298602391078811128517436109741582608015375751288446033032188888434066001590228149384227901346591329750117126013137081472704862551893809622572354229369439944182908466091234765953257726355168403719795876403876375859933896828535789068236189633250452502958486499325171404772408555965838138699809432506420875516076923319253122049274292185511002496730384776233623108430772084365883353923587581935083213235447454765269379990895526685147986220862657619706297909939368248119835606173439989919167309938683972194504312641911895400743663140029217902192)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [244591987909763624186083913830461127255,39025792611836539325793686252108417,37930559479656249834116,30506001942105612037756732144663265,72151889094243864628509955381298453917877236733830323070621899398167852597049252642493971473600063632996443470565,8807608129509460723037408111500453518851029557754709360573565312301796952773238937949723544244465540689672951,568963797081648120675734567960162391810172806054317007543584068639921362000238261883767966797442542844666,7538454632042734230404010680856951630183016440225545192892468351232431662725694813961588761325319195659350966856949492414502837968692042141452647750193240980242,2232717765525731053201482961309047004816378374254745710026250499067890912488950044641702755091,7258778930602414096108858056391588221814516252160412465940,561516770812711803419814176993373301990182595950901197526637302344325668542735395632105747509866312860489402214038295,140913745711578420824692271570599328577,2562387610757402067555993390298406439638074010024454764414265965602064220736149795608026814974250857558078898609162664780,1372133491951551531699563201354615676222350,46408252841306608067134711225609735357974847699858,127620492594183703531805434545313463210,167499928071442651478546424434592332735,59460950088142475020070279242459050425899614855715773988584385,44645758364796729863468352662122858933073707237910008828084340312636885144206910805284168106218766407485368679375,4660951425692861449394387645987037723027261592578537136661688235651415094335146217458909948030706407000095706,4660951431434461404507601860594153938343645611387942313599333526486263296656588209253945690141832741839289323,71654690906982641855010110749867534678574663156105551466724145801889668211177982889645727888284969265672606073235460183230168804521241524928341619368366393890505334461703520092823884499198292114400197631]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1006159812504722219160436810191831661316644611796699552189134638632452960438070544276163636284430884237977917787513396754607450873797875600428161994126978444797691444173244779941984144844058463139027802685219495647453629125445890822417290610491243311549266206123481287251388022430067483427831766937227233743077976316870880908367139092816790674520624003906322515167855719315184276216213706870284727948827799276960696650964633151809435182180767802119123777857649710282389861048027691221058418617253782984822247269183160931515485132838930819358302733244498902404886434517496937215123170639551693242142301504852139172000488407584634644280508100063441670833427132723213823208134760435942733052285046828744242150357720065553192193382587042069159899888185664598455518741948941876302848475857539867925776714887474912605044289907204855692507589989099268295963376588234642169354877284029999152599774781239703438598453722180047624668866001298937785929995084035300766929713052931521277868265496075718760286734502151710320550058409984686632443733099988249673511834638922854313448104351432550885878692352214954811695272396426297572110398106312630535216574388065468883680310565650983168122821869836506532205835350351515720160763754459815810483420012369415413220058643703756989784437829036314014456551805658865913049419334597609570279376494240768539039747080424068546896088410277085847868494722414264019894501498168298887493388291986467432677176499281666197277356740129674523173734263712824410906158595646028016875915332820193276002085651835002352922369334980939735657060936556168636159732927744564121884496526784450285610647631117871570659394130977417810049700445848593832877973883890017018192452911348403987255001560341842629334985900184422681708891379322967894216472798705536319286534693016262135777895988032006163393455349050471274173447569426961549154147681808424656681475895092816421415453641291998655843814188771379102670501870626717372044938518167920110311082683062990762979254210959911806610377785217163660991749879992120162099089807644495607637463808943573496358735925783517045340675596761767612502876658527853416263737937836794152812977124205617119997439327189303133517671763744275464013831571060950599454089098222195643796033444589040051924610444788719241961394369018874424945095927747714762082720259996431591982122916229413361861500912065845206474814950327978998886922820874661350348729788055513783566035484079331080397285233789382461731518510712802413175650845301226569635152240807137896398176291034355052109410955244743757733084440833320366832213043627897838258879426682002540796977733472457561807024973214074227785983778176083766205050235115830222513604636332157782386069601793723465514174057026019062335087561102803220432741436075471703795682976160876164732275333012314520654088102460037846456267531051745508787786133552769810157344558638751779817626084885654515344880227546325735049930750355389)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [14274088619341188988257275404322167112843443282,568963797081648120674945314258533422245692732003411709651603975205882318713753121940599277892936145157221,48253119771931322695166058532393800328089983394887339410626815427639854804230856443164874301827518804024491097219,20991079307324637737418697853324496661170103969229611780550864872453279314583427073397192976150033630782789759014153620667548,1154352777122041941300697570309846831479965,568963797081648120674945306843315146967930341925310698112368479002881224132994438270104063354602965286156,38182514079275921026813627000433120399193571190665612520767015679779076960150332962542254176449473484384446299431,56519989663295215657381855468784585849273176840738605464923616578982180451569138168407181484664111393620315192645,463011755321761441852104492276365870390648633554324733736472295614616259278886726192670077503332028728652477843488078,568963797782527026917431867748309806926714552171379676953043643369905187580149925469002354992654026128767,312791155741088584236270261213991722780546507468754639173635787135313614232805982859645047476922364350008928266993107,26527433135319482435013157728205236373586072145148965272890838435882658017804573735985881643637574230650344470104521064955365,171958756401410318430026512434498581523309830046876090917258832751906714216873070107284266246924818204720372849797085273335643646,75275363532810277750526503318798192528253591502335]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 720654833292204859058312000243524713235270581177185350440819113998179231846245594608353279415571919845913915127804719151273929183542609324191767491200219917962397254925264636286277345833649456881517705261504919401604784079052342227769539687690326791466628693850639358943051998641437569615350614873741341095386463690386015436316135944689095458011699357090353373751429668578331366512117364645056637528469839289335931290185924995475586457872018383615403943802491286062366781976985709625066367418414304734521443988517779769967777763439708942695353008570882932237295302939307818825292739880729062751808148749335225935419724898045495135720529064697536134042056235368941091919998449922522225691613546314840706046304931282643379567847118702547847729380597990346810989225418710668752654635023759449585552486859799994651315334122979599188708884662502613090570460530561956429385100396432391186228104060863360846109573832371944253945804446255634893310545843206964685191107455043995458382617418622139885357195825251221662766150019756775428924337922886524431322876238489356740281654612422665177397008925448571258054872010209157376264772893817588308674512615714742993995073172218930314008749920749838316583552866209697830278725411058947979443092630183643063768416018021868952045752219852688833033462819692548608002359588039545763761298437924906599017917098171417051248081975777478347537320233999193971296052812578264553116856653037259753352643502633016487773789922968357965408787522690360642693558103418891812892435735365843105753330135444147654917369398188457362621725328890146339828853669230015089461284630444138675143181374823734926785334600857633047023093122488035263287045063911506678003660848777474883147459856157522385360128725213360977187091949213091807205668252386175472406296844088747092294329637774921878696259998260301488011562534822859008185835848390708878931002161403497383586473856603484287751394128747709452936438646673253248826274627731292414404344543031230101672082500328860178304543560785740726316888942570938246783381429139350964769768234370437778430241031447187266554705830062775024532137101414193809927560279999484069977265022801208547073090228311899258423933409448817321767997984219149744685045485155497804287111474324236188222216163388165062459676004090103016261658988178231682291986306077961968933264609060321651317795871117516084619397075980890623282899619028333213604347653046418556111872721415876895569779087553526953231918975728189339445824674913676198828915221895918700730076855277080049757486759842773043722696076585085285143395163390607728930320163935182676332223463051816889292253806134902962755922997487442096297092218757065229774313037336990482551122408802090467209927939688575161999825245221677320057169456980802867447776636827270327976046482114482644060904)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [140912772145964351006474486980887232050,1677079001518416738743609779890046857166395,568964344695422248045005745234774616193250588430337381209960761684669318484604328216386041244760932466293,69453588510943374105828284526771868526358684317054528578169980347031399430294754198206301433550192305,86383268001267674336054996286085846326721170405114363755577011,30506001937269171051664865461288629,20991059103942353009567884554396798307051074101633242030467160732574453532019516637683309913933339803783793053458327902928575,11240697265729331804156592528905054631750057667,625545331550394435723434538453210017257082528416655426726302280456159687250508818036849798008131498827528280144461510,46408252841306608229047321319541738675790741585612,47371563053654512615117,2941594590952405942802891423440,16714428880702844391774112766705362,3179279078495198955583523274453,213357807742454971205278007102643158747,591068275460016622355105267477270414668819985974253899789943510760410618521079962095185468541898596242740852285357789,285800165773683075890510620397005127393,212690516020836410021160769756261564130,69453588510943374530942749172175771384795419839640268051730838282307727111752582724962826700128894692,250569781907624042811965614090527260389,2133488241419446843201897366955773942325226175131470118630,6154885262410789754812506545413178521960051613177848872681,568963797081648120674945306843315146967930341925310698112368479002881224133162806578518160406122785259243,4660951431434461404507601860594153938343645611387942313599336084738565838141769442725444491214046409047260909,39667958171307181100535215323563954182634795795022928249121705509302494235421598183203267020187643495893227408278285877100270,21156353388898712330004989787771907644381410418854932132608774186134075749661385233991546476134237149175761572595051341659894,140912285378089370295122160470866706168,5199499298584370930953417965305,29857747258833801269723975709638407,39665920515025673063962640556848372954607462068502207880644430999798438839713955277606705847597128781057613701802798566457099,8807603649746569937200532354362685878472394567289698399396213692046843361821490872701874156186246637349355278,72153999119690356533515247212720146571648655838352809715827348148960363425271924528937204177226261637188374609680,3308045405387804292319843401491,760339657780783627020976555209252712450159829667200799,16714607144068501486533702535626529,2562385144524213020582501317217394211255358473948126842039182811235881619615133375782630517104876136469933061857148518182,348932653486757012514218377358037040936,4842031312568291033950720724318519200635806002808363194921141924778482745441281930313748238864926359868232268221457219379,146526869075358584952716503862397557333749566586682,60127351070435823495375278895387757551131734367841015749682250794198416307308038358698329265613964947586914828091,591068275459996464105312539515495129023909229625031719371669326025047377412315913489356180729867427671914073580224317,312791306084509859617437941434177931885244120538275910796576968062837317010302746971347541980805905792336923277246271,136924845225330047798064499586089631553,16815458853089688723569809985718076696085151558,774433390253071059735745154119050707629013934464207749332568173265127106075529289716488456849545860634662067345469139997981333550797854202773323,15578613941691196005921510479281997,96622201537229193165588307948439567358584792442750995314327382,20122190606767415188096556566331224,39668179984900612728031598718251497838213070935250262155040713812924593537542598210247224539985066693779156068333083378696028,84176427118042336472876327123745446111133721855712755688342424382875409873861494684946987237902240147728461053789,2562386379444304769986051616228785618003919835449556261245558522370763300948623235867834502270284284609804047169850818405,7847281165733071547641704979845629449909082296541029810026,20446709237798127387787334641041259,1101591521132577415210826726435087287651964637688577903,50623649158974801655411017821867839179282077787405655390830458,2562385144524212986984963086167016465624530165904085166288812593585715962423041443618473213938092793148957030471023312763,26043871829302539854562700788285309,8403947893332317351157027391159356226021503842250824930057893104300884311202524778361373961400970228067843966,25962722379003040868005932969017215,117291216078109980071141112796688797679600255418253,1154320875163365297010624036938659954212753,21806581507710518259264161549322535209046189905133135245707418393708114516762652786712721546566291905367253034199921386232085509086232491,8807603649199156509650925706556849937030300858147714937481878204602211089454485964258440719693705981689184238,117294962608751839419677506006768442099928513953775,14273827283148413413031457953532224187858436084,47375868976516587864053,8478221253777267346902866763521956607221519081671695383077390177458348960753424168374436246962166,9926830974349724834866612465639941954710422995058563596219652093653801100925278690919866280666093683940114423,48253119771931322695219037383821986304812588870533406004859458392875964989865645855049832225649930169878971531258,1154353445468141885176594178883287623155707,16415090826825213277970147000060749493430140926,1742365360838751332731578078632501930639359]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 205078764039576602710686907024293580635878122433243574217393446579117461989731192359229452545652523045209745135929464402259181475312144602355322813990906591311861273378661819273988140731857157918199415841528166434033541049902128823920028971878834630044471813893725221468093615983184055670521527633176113695760846782480054522303312947904216553648805014231901434423713453343058631406682766402798237119430986513895908511517871223664668671667759306272905009228736209361694807577341792621214401457385777051585047774918624057175861071997319337107451317383857696646400723453283008135655897506680550856781470800608558800929413980892978229726414719057361765988783786365641641034059648750523307455778497724498863767214816521858978070974588107171313114393530521265718307260603495463854649099801391394774657853407460130827378186388226962067266341832632043936264529343026182856308496720253626472630312173568650166501995060716591274841926185247545845803492114987892571883047175848004973177341265313854723968073904157471487300203339465756224065644685850311554103849413535710323130694266781528595843375323479897228480618208278665627207115255462323260911021380005003601322105577580174443668578132349292854513154443383834029811878580095144372734690873589717392239042985073822371678019894554496008401864631162142495761321571958568946884672768773847107811947498818807083117143621869101502755609552358097899804871047151417361704369688717131907598886413741215930260887159809318644891518073379409064436830425728868191692053420280227450997246467427532428234236379383842019936523240194704869654245917980670840217607521696703083411694461768216319223575372028312774969404178059076966439005318941708302747116553201411956665633949497455810055180527373769842454839946465468877523354169029400277804206433054995469907349800877444055197057592778088954787731565000034340006948679569395852536689800021520865681560863484012691874717095509335509989003515492145594345914490412287083393073892702178118895037914619559896563097998941317245250897823664339178313583455401481283289476175764533724755791284476431720072341701337654116413192662248935706192520036478325524395109749252001723256033427472280259690075956900507669977587897331814435335658238848585280564447335688789284027198369616600845901069451884479252061568190991898079395548558162653338567879178786554883842839405492693464092393805978254214140671961225666147874536203831658409077557835058734431388993741233396934839302179991491601414310942649167589376509130516906538271856082967267909203511895591156799339645189281602780017698046257171832093213091185811407449037839640254612587089732149369393490130186460287355881890397871866593900538994756665834559209675391825583570789605373145287392785597099224113167434732612151742189140802378023997833923729236135440940355820279328961576691855652217685431065608697478649845165379659816063651222828900737826649487044049464703516442444916203679257034963875156687718976955007745706391352348873270306635811211055475788222553411275877328539644435104571006141492214875774772700676833195117905839114424692842473329401735136944839729318724414)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3723874771756359772853804777492,1075146929833856964441678152606487802314990163561000356291931144456645093523391640867330427814127998189732,305078190998520822697336972248773378214,11240697265729088385530793521557145443867050153,1075146929833856964441678152606487802314990163561000317379449872060938822935955858686500095650866193875114,2562385147680690956766000653280092439873608243715544133473362438150513463983282007522473880096646000644454875376518283437,2989201166607607103988350965054294104195246,324943386133169423836224882878449256138853032366973188793150545721784425025938763931119643358589772690285194983708370493941858499,116929319873622233331550571519196938123198834983225,388071239078751689385296187,4842033775645038854153483372885659696904313853853438500276144187922286337067751483832772456665778050574761228451163783584,39665940690084158293225335790679324237040139113003068935178073387076414591018557441907098264435162527314103784209426759664033,315254232085246308890183202208221978673211730200135597012397198451421929726946493593288817177024408168060295407845815,3114405128405215587671587239875708555851561073518678983106,39665940690084158183132916171218462455111407551943957149382671920874613610493729424116426814033030997459428667858384475767235,171958921685582500029142136007608278257350053324856978095079067335532186178857692669602621350544457549381756059425620064578159061,216635810912298760121783249175108313294815663771116556983411989026016747090600514168241246952381898201342087245867631726785839590,6590742118423176921043927656094566316810915305814545494525797948209694147825983462143365880556942776954070994383358623366687057036152772559732781455207630488051,140362113387480419666749292874574435740735010576882777125482592477796145289568084425499846223562416824639410724693244962350522608630489493509888948696029406935069945265569447460857181538206207]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1107906708653538445478233052779509086926350853937610707392280908056412838518806516860909271716541687591918064390304067757319054789904298985186021163893714640575889712966932228925157483214363330114563962602135270843674694317540726959651286257951344782530019429595146166579742131119257491884735781407233749858525200245550411627160041580762153203716014697097348023767549104580968647359537236785908956970840068906121344370611968298047600718138052998421023730179260530325660565574592421936163565937598587521857137686231567099022962405165161908864153101930502451560328895441207084521753122581086893881803142408581915504069996621624180354643554375006652896332637984359704692885346367000477390925506354353236047630763058203770004861370672184617991508430046006905208741988344217713265645678257081423721060055248331243210045425928620010105547232856437538142823281627829256941297004892617306378641935764706118713282030489449288946686253159595288848682893285907871253243912274975661779012692192085622454524280000478873710016719816015610757559964190978558399204060709651558596033095118970428168469524901949154691701384118817211949582058809062807668218778021582247211602919933434744587090987915687552454789654756405238382606041043542282496906187973543802141639456900938693313927823818575850763457076458594646882893537472003184175125750030458391528391969886322752341544794291517097003559888394601645813694811178039504463720528960786437420502002904315991303631095170505603732136746179896066007318403611827490000484316000606178219826610857009023338094069306721398903191147582059755978959241839083976218986543228717099600933724153284648775461949864719969895970294383552250587892489244623741176759142550573738917580164591110193677673279020116317488901341158688630804150886640662266552439831168295042756802819399734806634389700710592368228824116967146230450229183096099811871559043020410474778940563196578466910286096682862442704663734562169300677672821684071636317513511011153195099242744345556286655969866499988835114493784387509438533156997520799790414598504292848037615897399985325063804481227553065254032508102232523970744448080782086013418012160510967297825544901138071763922515608660129069032867052619098454039779625340773808526989469101491999428411006942044692939779269797582281670323182046707839502181388128481205291613357980655386198952394439970647591207814347163374505252944411521877521580210048935460989232217025717694596340142662670926276524561089001149539937517139634947592791422954245579327442483299128921478972236434620598382433635778283544706971780548208354007876308361104919583558718956395145636270894200103434473969289614593064442447694094687309671440648981375751250821662461052071136513658429865726367348503390608039603155362714799278000795373513445975124880821728763155250828620895294871997879679777675341966217499374931411244)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [304411954229588241242359682841695076958,167497332031990796099714466293111112287,38182514099435811424483603669234699067385851098164902282987736120638369003475146446785667717215103851113637593696,45676966701299251781500068820847607351629996114529,42090544034732784305184061446418579968256192386551908069890883918704713731662849617067049338244956482181871551076,232140322857474471485260398,11539956792213669062204276339338155341745894317414190501167116984047895421399912279689649688985853540592349623812111624261648175299937031,127620492188159929616978456490724344600,98213107595124116052467907093930777190829527501414185523921903139639274955611796556903477566640125657355047610497108886687098766827241512920885565178694,1075147476746760331226419561650607056755715979001267084225329955512601183303658845556127005307622150751052,27830402749898970172988337097757059779853376496482797356914617944630117204,5797046794722835521595827869687791481951270004755187769169229426213744,312791155447520761389541058835461528407117665813670416457946606004448068716423553948582938750312326006414642736382852,4660951425692861404569151953660437683961110116462295087838189476144243458910627951711270468019883841299792820,5198742751882744576767244049330390646361736141205029045195,312791155429172772461620486742574961289167847204703130589509666656030329693436154631304814499247194780004157160014815,38633489352895443393730684457851609580214232818157811919254913454313348805628461010755799855727110110334326785011,3186931233408430646018917490362365136391265894674528420643857047915146617476137978,1390302523057493086630131467520160175325504119368797299009554960312468862748060175996464766676996373678714191060206363380274094955445238817211388,529519777010979793744450220816887411709185813195806719441238182181032361955316185209740856504450606077421638086116351]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 30014809107868840572346203650461695694709450609856245409258116414893622770092856394998200001291502932832271509118725505563290909971252379345868863046257335486646140654481310276301375190668413966890579369280392966483499464203782510408709642463523814448166367008480983660143875852905907365874892891965302087433643946451572458841064723520746041977796629259604549883052256574150661165636317000153120336400392070857928152167268199536136654786648943689404211831957499328146003569443322222537805567384460082964326319296092150917901522092455382638262614772131848964506180721192735596125348465965535145484216440437098250304585180413548493677079269400724145418266285197338955342319165497604065701370390218882728217519818803166934191638281212814570530205539245356425848821236827681968225126998456039050073353633960697379346081215856079531843390836448167906485402519103783715605591337605910541573604965076793082247346631601339638206064473257754902991347656568825838992880064299492200088137303409639297155054975660745886449140852249624153804365326787169254390926173713424139059167634202210661476796523336387827208937661232887761872281837182334529594808900473100383810406562921719531732995859577897229734989171642270295924969447040998344872594585539855331919823421237531079277623734046097036210421472024183188401542362388898098281903868718992872386458377391735778483856698877648210789495012705930924894152172875935607850454409183336530541713984656951710076502860003143844720274934294989997731149750535303885012063051121132264183419302278509070642921157709206653465932186227190320553247393614477412888065507623860584967399589677533309224321184784304074230316965582209214929669879520319037848773174992730393748893312643486114910956584224792596824601338503118356367091808836015761474068886374809639689479502487145186739506554852299972022871518795376039735815167913538982669981035555641077117884971178249336717227108178606000508588331607758485823413119621709177218872097471685849206646680496162132263466610729267911185484946403051962519847785999605980389819457205078905847471947575025327808434357235401594793981600772923517565012824182773817848587140674350549683091902421680698420167231189616954424498185592728666906708444289201777365512456194599540577018893515874274134946433313625335320658834345204689088020483963267122170389380496213564456244035865962859328283293106200830720046785072167130043103448173613469133671525576032167189078846513098227229551199419216771697636155057174395111766759659874461098052839749482791943261118951453024984917640796553870953901048631470305200595785066066074430779453877504695600564424724249050359883218268812166762840479561183193425799765230727397883146600439194493961272617708888505790379927831214287022670483309703041070527031116041245787731306290099155952579815540088375220)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [44495451639493189530542889577530861084288891316635673925815804197800950049751108544611540968618764905018986447930,575683852328206625487368494390616951426674029596027203234230474486099291927938893499220372709204172063812,754338366459584160902660193446397482608184773153965136,2085296741483579435197518769544099879047785119497240959359058288838502204778295800078510133602408372998288568687853288280282470925409,38182514079275920626279385149384626397731063780100691450347939482051074546632548869054393978836692601811834619003,131243521708234492729697040113096655556029072700317421555108626960563821159174299156066906207380685958,69453588510943374105828284526771949411136806697752836279421316671047482203125589396957112446205674636,216635810912318461124881435210248975117105694228773888120185165746118493760418414772145736690056355325881118940732207542994846883,167497332061711025497335213353482372390,131243521708234492729697036493820803887671017514527680486046230975771788742059424447642244737346422102,8807608129509460633406829049012123901165958110790298283186111819921603190828516575554194523895882189998507436,72151925796942049122553237873767633141168948157199827026013786205388479631453115670365247190357261060476518909397,8807603649746569937200531443580999985887699196830157659545319119199789291744279808423426445105047914999301596,6975304865469790491053910613409164431039152729435666964269537323220165087026798015565912198260288202798428960128989313821991691847323896447699736640856733009380,851489105174293638735101441504909290048423081047075055672227332079061004619597664156441193151690170833404649369421273073342587807115083604076326652332852735]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2540403828369798115200648445669868455418786111523026521100400954363837600344183031182105701019234332137163318152734699185141017407180489499715757110046902291551242888412396693218721258984576974171902862528597185649783926104939656334482453450548324415788179078827860165744806079243684341041769261227635165404582454830750466462727258503154583176132285602975581115680546544639756582039607798535162790430255903083959393363019759916320931748087312817655062027221000567818988322989549879839940301716002412816939455865503414480020430599571037848930708905628166042420397819813033431623683696944528321596145375453892230799589856454803006486605403013455717725112593238138777116552527178250159049088480257144624016462552450432099813779918634694979344671419350819578897879908099471432471935464322873319496268013649932915729887102434341746979456999421642595026819987634222450198829984884453250450494558574394335003588276583072211110027552372365486219790377136773549292171645782719326770976977644893934241330309103653633902750674087108245753072347778004353453346717787620394408933550386659512910985227639634490917655194476524151303768459077593012189709749503993967705844134808368787677708696334471909152745104944821150210176997880628963509430215568647212119966913483288362788794672433063724354198108691487364224776291904232508110709967275090413639955003588187747062124846272913673648479962160081902485432645648535924847510191585789727813264629028732651632660956357230456068809513089685213841573137125366283200558235699509484846346012399338089402942682673093354910667604225020426926780264706939816691644203041789938028554103477174071580611269250616764500346703945124271223546474115882057299115139457348729862826483237888126946408571526271613423047156683182218514814962490292935936547500097538910843694182074885036043405665518515356790692158028859198363093210372422775526644156727282702345648315714139417877979448629857500555326462492883287878615415559134763407360450397016368861749990983692758146147620173985425159252493974420175505629040003179159013268241245629625333686596696171905615152282704279791808089551903091813542884062371522617485989148500286128302008991883182267879376903432885052210235186015327817107571523876249839640488123427469108547782559026639603769968408975411182173801317177819512495568266540487164303079376249817863982558785035502221967780289566605417185587347199474912156840007966671370609998960362953136277913300196735055385974816450392712141069142456185893746021775625990683276696367578572414506873045210279584005845350118294205512900422113715144151282711683876290125760946498860272198139290337177750839495449861400414937202209693415175525559286278282464981856567823714087179062989701939993154247580405315063102575618803399860481093892797907014879961034329088329869)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [312791155520912717101790824704216758845572161026410422910871895594581737975770815730067952332205883393729020152628891,1034939117892732830432478852968990048932087516471472229003245992994237069420159581436743108332,568963797081648126146775835690871887787107401146052128375628150620971229099952630102213891828374388721414,69453588535388801925472237205441478826077365150313818911828997853217043230257745334449338370589050743,3179286331607538891971055372153,4660951427333366295539454502395712262498105529958386842916969127100619715063848125105725108940947794539169661,187011507859534868733507297531304947379652676327568959784026036695209997145483804099594172,186372110410447074127677178508430219666716748036779765843699177702562006681538,116927892587787329545843521772612853030165166901195,2858093355611920899866050217273974586778703485674932865734984717158354,1408686131118251480377197452567783373777817081870473726478498935978675729232125446730616510676694659109307324153556690693319561431039]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1053309689915243381941321673211078962811794372671083982688526725283500146206556186678714712829205901011849511381718967141042756865556208259508329972581107646668059615308114012027760027049721337690254917690224418912866664818592615697280089846143816830160858613879668334361034679927637842256917611799146073173593730734139956558736142536027320514891727499721025498771675496979991683465761026141723817111099079613592733036817455526277466658895846624177454516271781480568330515782704459069687058921832343634332917473826188420178216285615725544575326275620603293247813475618851870637536803940417807865154802406128943367372745362853564635592866352372414962577436163931767264006657350733523392808492657237168514033423430749315432860449872585714244514014491451767401382229584736936654342251009465408064286632543085066056537270825978950948628167373858433654798619306374396607395907521221778150683865568255700595887873215401810611644560329665432898693516555252896205669915921929627882100776959393805978849311577650408935346851405773468232560178920072590861732195081961101698506776875556161190573965451681017715633046373940253469915167171914098545423912346445380810570944537396514110163411059412255405390515836377286440767322565594530402553444047715011849431966523541054490503586819187327627109590415996309974339340055543212777843177205448412945504438498451149975821963377300927197079213078613639729820881790069840130089283770884693060828990038275523137356010227568121112717626545483480948355021643427360734200029448764219324478369070563706017349436367623669650260890525932665807598235333702252870533931459876168371943092278708575481625335768725427915174414413860469754814263453250067998102265591749499564107079494043992745573566066788531559913871925762367271182349076594402404648073270323122385210454206560323120738167444864129949963812893540675114604668342607297156007809720615697600129036335889716823978672624775047367198445741189774874912778328672132808945333454354403252609466483426048855555465566218582536368764720482324701840153238368099800712425038567511077279457310180771384257392233124100233119024754461761406167026501825006909200577970466410312578600425297676694795738118435941015155493443509135836775331439860875035849504103787137725324145274795197471693236073751569170790705436331210876083462905328525247377448811573257869686269393449295287071397582072566951133972604918697325055329523510257548861538644272808746901058572100036951515811783194704781167118085042886874678478733038510735651200350773846646338276534677182683875612336626870256808902345775218160707177097336617257079018861445017255185500053769544825646075899016493406014432536127875708246131946370551725092628551448047304977516957130592685949201452110558334712566235940251882105077899020312197755570253)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1959754944575300412129122550392911954802633074578973736298470372766902274609540049277421930638,90622290368998873660742459086724252203183377959116,17201523623840541539299230637115727,568963797081648126644463478148851721291371761819568235455321792846619887053592413577938909952217656183179,146525977127231042538583808618966706179886974880150,312791155300694288254089305882771050394274690861649962732760792030884936403471542338997454483934958422207596604180919,8478221256761328360042997705742368020761397074162936075239669443916597839438897485542522448103883,38182514079275921060233243704085826818593470553150103952414012896909827035816065031975350131293624337749598390737,1034939117892732830432478852968988843654931678543104482110793643210988932542888560416715295186,16815676627818772847297947292145712084952402424,7428515618782812542272496503928791212527128236109501306869988140419656304507991502163327371103967869426184824837087427934565943568800735628773820944482698381823]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 820487583573490587034488730061729355731114941205747690348857821594820001204341922641694874151169075219529187094010612172337157992178857370620670120093917780611127531932338011041158580127106121288057174200881954463727349141610197790996675286056543840016039857436454152056799186501472323632083919902494001969270846097168966257426270117157637185438405239834097737725612390026476199973530576392028415392080241818426103217802250613192565984783031231889440265678387107472738931603751594095964531045306283989013708590855121828758072603512374165567340439356198719612549968310254426905603901839725290043543832283431515727622423927829408677012068404646053942764438559829998779867709099656881587360683981891756456830100908946288681782185685122148750069688849442658289586819255392073072595609245778052395830058150803352451601825289083496013750447983308694418375854253004828164380189801464126943253580371864737625792943541839166161549749612700192173902011380300055107575284363223549056316216562664931499646517066420100494141366888671339235335653676625995803637294323466102672619218072601730439294176414088671934617257425225638191918074803041294032011834086549987030529091818418092773823642279610697403572459292725663005592096183850023935159502881808016572264449748273141347671218953635030947063250861124827957274458390821220558645201766442617922537784740137331469158547894105283929606236218921760111378009209920561354635626526518220814652174999145938568393281033682046704801250430904431685586546469018244394810585866315253133548634890346613736994761163400913745038787310270753592501069931861481376914494635238245813551678271937346604496974390330049504043201459386393566362717195437570552412635107251704585474774409532970254264472939247746129592133639302669844114463302210121409584216202377270106630101350496069929017862356337168886926854825406218478382573489339097787958351126107830200623861838256669449611793655676165181862815748825677242203370536885388831511745778177752357534496375191617684572183523304036675884679371556149912930677287434190325462985863698204868002643304143062545946720001344689923333038954630832603658242932198620668017419370975375074479341918451330590202313059764418255888240669401448361566404086366014455024072525704126609305208063788207085057810047031512181071046084904273529381973029089106967938232151795905385862543868787116535523365498496808527375201344528700306727129853220595680880283566508698640635374920121004733885745318580181380111614676622521251915945886102161475491630969124199137475308725985300194848090156429371857486051707466733328397269712195510674978784893862536183318191714069335664768149358600457814084622293754829727790744019216405364463286646000525779411245015052647274715948568024088690595311621887250949193600067984314124520650007999554294204050554768400784650957241)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [8807603649198956252706227183266857167805777488748124825853450321768857612266226698051387113879113682020059747,4035078225666095365626995060944199257805313585966055106260421305098818949485386870621947812620255355494854553543572474541,164840985609104661655972453867487513264,20717121950138849262476178719638325703518890276818904052754470093500521103512356235974529518380014613781557584043573639784468923294010037,46361402178367953044807148134607092185424440604281851802667979367254285929427866387545080166810035221249022571240790765456139,8478221253777267383975333232166648430448977793064038070451841027134809867823909668327131227212569,33137992820755434420162065882259860364459754148848459852381447637813735210422481183540614438659682363777311032881427651873591,591090220333690328207181360599372777709805287701756486582916683553892979902885537764167827712905905061900328099760958,142241513373874291628964744100691364672,3138925056327962113469850160659351575793254524898924579762,16020937708524718350793095275124609848363938849353438879084922852309858956466453954056945177578431,69453588510943374773776347130233384739637133610190394868592764016564522671928294828980412492902681586,61755020347411385084279736491493695684248014722027737454514505878923402829592360590964953889790166887668904890197690761182251549707097325053690765198259670239792127]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 23717103806326693112080850536427857091660988165629675456112712952886406528190387044116103435031318394468650871303349678376917448908046023640610809878993639509094751274621209323250197150251065970251330078595137651413590989048953418778544465562127106614776094368639287862136274489262606197330641746663403011860654686653404435439651262325000726445686740144109227347155665374664227274397871841403735442621296385009040262490361910545072977894409826880408536266725910747936856214149993392676389582115791934630339804813623355065706383044518167207529645809620007512548173438667027589055104120264030677854148750616323701539987529293901638259198075448448751944309718051716103098222076636746670339290714377275213797393756414765651807869214695992660830724811361744365286014379329599825096215011873070418358215005234957016791185519245451536784195783426641370140955658590924645007856066677705155634797680281054327870152225524523388135104207221380263345900302929107824962016264261450047181958743860859999048825520078066319900379515369670865742546335270750508844835579012787825743587372413548248371255156965416309928113475414675837604422456659160916351798102282991846170786394765831031956845890640220964273988026493241340511395524833038634284060656915004160591355669697052304061897417467419445236157629236531294790755522375132992766758523761180538203018973633939488955761841884076212872011678447166595440523567614869378064836410661429272493603482257581146619295956732219405886930354768703063557854102009133291057197533024815085696577536244920421647693763323883805765310926852422633119608296504123677913049193994955441551305799682771244460560907196946831849446160531217466842066539606214848233585840009686291251847272150489982342900563810078294066704469576573554299287605064957642377878857063304089987160138988627833317765090355094488003027665023418865549794855224963135516907688604379027714384642944466920554667698527743932343638817707235692464918743765620297374935235557836271805738100933361049305959197214357637708749128346057599689084654491163400529213896194459298994318018606681175504253355830769527699673998748758688521230440383691379419334901153488042178482163701086936385825669584484203163476514717627368203459105665612981399055478270974438705599868218688282356667724803910085882606736265120405962788898315226657004952782355388592957835421901819388337226489539616838636249456819556320882176083975932939033418854716682783655211998128514031170639147328347737535773612443404828484763027964025867533425564612891634560256119172402205780872427394144514254236764277598956902234367308686507193477978269885615195193572077188293174551433451557123554889137276485347478396463594003278964926675747935644762510896651696588839077304819021225186581933932652664011282486734528245366203636979918777876475282642256078307545691271533401653541440687265809049)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [126335341539640238089902203731566020953971152165906308851415239649778922429551826222304730]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 475 s30 19456 (Replay.Compact.unpack 475 19456 9848882594820153596253017122971666987236983661096290331460695330334191007688253565883622666597720913643522076550259893148577864153600211084029044423317504970652276349446551868239079433467628153916395441745708460955906434113469672181606535886654852386345082490615303493962790535452514054883403167010877285344447315614632506503293017642767492404261138103625009010380804288402594846387554151507572428410252772564585465281689017971315240434652069729730999337189038941599504400523542334376597489189611182313497528901231165082506639695200245675926603437105983188738920923993029252922284877950877087532644993842285850479991949818260311767427237363220976762207799754119873398583469045107916301181083169864891114002092660350791271657307702007547419659049925439073068916944815028033364359428380523002461254224744126978491571627109513371834887260342111552062122619214178342998369223222017265289046993435958824499093249973857297968149975328249879565988808205835567983397906806215461600910750365815964374727865661526446719638938598631907368631482486448405580431872215047581367878521564625596278856812345332790009182128373572145127273527721457566734341603975425513053935968991079262906082281357925341569979995859387457871352132370121644866144587597091652974041882126007423988078347248197305851940345479411511066131870957419204762736128942221987382970983080783921174967328864703483265484541289203180396964696054962554676270497981864673383405974381958167556261850093773968460254447653285605088373446065308815260513444838480504799877651020504210302902518131136360501846520225749230099933724394591300766694568587931635181641393369782889673175152123452204502050105440622188362990773155470314838857857426745441081548704337473529871356838678668033618272909850243573258935373207651321656454767383444719635923912659570056478204388840894817750145757685869292526519918189737794283746918602344696237712378751131563708870254613171441014020350526155830087091539767575390880239235803137184260037488196637009770269419630456112578966543003048382445976292384011342280580954146708743899043670706872111199581887045344157939567160681056199525800648256550433625079718318415694245187647798965427299646269164424351984810799861389127894709082379034778886819959824311092615389852326699648573695616261879535443120677556628156292022667595005222376404840885023039292329275616975674044124515384034336683725350764536400914841886133192161019720748656135416803114992589865097175494569723373857911086422698975759177156846214275647744039502010836286312853151800036020469336558995418688295741850837865996077)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594649848263370840702255018019344821404572013623425123758207401992 := by
  have h := step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))))))) 19930
  rw [show get s31 19930 = 32566525367594649848263370840702255018019344821404572013623425123758207401992 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594649848263370840702255018019344821404572013623425123758207401992)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = false)
    (b100 : f 100 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594649848263370840702255018019344821404572013623425123758207401992 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594649848263370840702255018019344821404572013623425123758207401992 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=99 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=180 ∨ z.val=201 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b49,b56,b61,b63,b65,b76,b77,b84,b86,b90,b100,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b90 : total t p u 90 = false := by
    have eq : total t p u 90 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b100 : total t p u 100 = true := by
    have eq : total t p u 100 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b49 b56 b61 b63 b65 b76 b77 b84 b86 b90 b100 b112 b113 b125 b127
