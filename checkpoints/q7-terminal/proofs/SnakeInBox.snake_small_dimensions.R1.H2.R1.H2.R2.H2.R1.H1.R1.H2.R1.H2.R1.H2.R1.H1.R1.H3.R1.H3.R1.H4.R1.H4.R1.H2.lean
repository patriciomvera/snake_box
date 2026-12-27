import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4276485) (leaf 4309253))) (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (leaf 21441483431939)))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (leaf 4260103))) (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541129293829)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 57729259741193) (leaf 14844279480323)))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 43431850270727))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 25840603750407)) (.fork (leaf 43432789794823) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530540958600925356526526474) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (leaf 4210959)))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4342031) (leaf 79716807745551))) (.fork (.fork (leaf 79716807745545) (leaf 673482905652448230117843501064)) (.fork (leaf 4342033) (.fork (leaf 29139004497941) (leaf 29138736029701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 64327134912533))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 18143619768341)) (.fork (leaf 18143619768329) (leaf 18143619751945))) (.fork (.fork (leaf 48930482233353) (leaf 693292364427837482149534138376)) (.fork (leaf 35737953378329) (leaf 53332286906393))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (leaf 53328528793625))) (.fork (.fork (leaf 53328528793617) (leaf 53328528777241)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56628003266567) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638307647527) (leaf 4260135)) (.fork (leaf 57727649128457) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [24, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4227373) (leaf 747768376060085867642511212558))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (leaf 4210991)))) (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 31339772813363)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 4243765) (leaf 30239992635415)) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4325687) (leaf 4358455))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 31339772715033))) (.fork (.fork (leaf 35737953542185) (leaf 31339638497305)) (.fork (leaf 35737953443865) (leaf 67623924949019)))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823216705591) (leaf 69823216705583)) (.fork (leaf 34638307647519) (leaf 69823216672815))) (.fork (.fork (leaf 69823216607263) (leaf 792339658304644129070137147440)) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (.fork (leaf 4292929) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 46734412128261))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)) (.fork (leaf 51132995575877) (leaf 4342085)))) (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 47834057990151) (leaf 807196751205662006868798095366)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523123271) (leaf 4260167)) (.fork (leaf 4391239) (leaf 57729259987013))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (leaf 4211019))) (.fork (.fork (leaf 51132458688581) (leaf 59928551710789)) (.fork (leaf 42336231399437) (leaf 822053845287203943693542785036)))) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4391245) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 52232104534031)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 69826438225999) (leaf 4211023)) (.fork (leaf 4292943) (leaf 4391247))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 53331750412361) (leaf 53331750412305))) (.fork (.fork (leaf 53331750395977) (leaf 44535388905489)) (.fork (leaf 53331750395921) (leaf 50033618231379)))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (leaf 4325715))) (.fork (.fork (leaf 4391251) (leaf 841863304062557166928214392852)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 4227413)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4325717)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 4211031) (leaf 4276567)))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 53332287348809) (leaf 48934106505241))) (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 48933972287513) (leaf 53332287234073))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 50033349713947) (leaf 67626072694811)) (.fork (leaf 67626072629275) (leaf 53332555817037))) (.fork (.fork (leaf 68725987057755) (leaf 51133398294605)) (.fork (leaf 68725718605901) (leaf 53332555767885)))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725718556749) (leaf 53332690034767))) (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 69825498701903) (.fork (leaf 69825364451407) (leaf 69825364418639)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70925010313249) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4391267))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (leaf 64328209031237))) (.fork (.fork (leaf 61029942616163) (leaf 57731273482311)) (.fork (leaf 57731273482279) (leaf 56631493189671)))) (.fork (.fork (.fork (leaf 886434585716887172541300916262) (leaf 57731273269289)) (.fork (leaf 57731139051561) (leaf 62129453998121))) (.fork (.fork (leaf 891386950410734484999266664520) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 67627146567755) (leaf 59930564993069)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 69826438324303) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 4334095) (leaf 65428794531939)))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 64329148555347)) (.fork (leaf 65428660183123) (leaf 67627683438675))) (.fork (.fork (leaf 68727329415221) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 921101138278652443468940214356) (leaf 4227445)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826975260727) (leaf 69826975162423)) (.fork (leaf 69826975031351) (leaf 4301323))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 137997233119347))) (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023841403) (leaf 70926889607285)) (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 70927023825015) (leaf 70927023825007)))) (.fork (.fork (.fork (leaf 70927023824959) (leaf 70927023792191)) (.fork (leaf 945862961526514563876414799934) (leaf 4235779))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023743073) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 77524764762243)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4538757) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 970605443289509498214958530568) (leaf 4424073))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 114912857825423) (leaf 114909770817679)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114909770817677) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 4456849)))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136283269) (leaf 134704470073493)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 120407060602907)) (.fork (leaf 87421577486363) (leaf 120407194820635))) (.fork (.fork (leaf 120406926319643) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 121506840682651))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4538781)) (.fork (leaf 105014166282395) (leaf 105014032031887))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766)) (.fork (leaf 4538783) (leaf 106113677910161))) (.fork (.fork (leaf 106113677893777) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806583574659)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125905692565637)) (.fork (leaf 100617059360903) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 4407719) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4506027)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 131404458745999)) (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 133602945179827)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (.fork (leaf 4571573) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111))) (.fork (.fork (leaf 136905775063223) (leaf 106115288719541)) (.fork (leaf 136901614297269) (leaf 136902151184567))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 141303955857593)) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905906333)) (.fork (leaf 106115691405487) (leaf 106115691372719))) (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 106115691421857)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 141300197744825)) (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111478853765)) (.fork (leaf 118211393167559) (leaf 113812943986823))) (.fork (.fork (leaf 127008023109831) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495734758279361364040)))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 4424137)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4587977) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 132507191877839) (leaf 4407759)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (leaf 132505178579089))) (.fork (.fork (leaf 132505178546321) (leaf 1148876064014398190837610709072)) (.fork (leaf 4506065) (leaf 120410953392339)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669796396540917596242)) (.fork (leaf 119311441764563) (leaf 4407763))) (.fork (.fork (leaf 121510599237829) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 4440533) (leaf 1163737994057486516208356474966))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 136905775325399) (leaf 4407767)) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 138003407855771)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103053766869) (leaf 139103053717661)) (.fork (leaf 1178586625400023222798062420060) (leaf 4424157))) (.fork (.fork (leaf 4440541) (leaf 1183547452611514839355532492894)) (.fork (leaf 1183547452611514839356069757022) (leaf 4407775)))) (.fork (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4588003) (.fork (leaf 1198399711211152762293703704676) (leaf 4473317)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588005) (leaf 131407277777123)) (.fork (leaf 135805726941411) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404873) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 141303956250857)) (.fork (leaf 138004750229731) (leaf 138004481728683))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 132507192090831)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (leaf 132507192074449)))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 134706483716307) (leaf 138005287166179)))) (.fork (.fork (.fork (leaf 135805995344051) (leaf 139104933028083)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440087)) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 4407799)) (.fork (leaf 136905775554793) (leaf 136905775554745))) (.fork (.fork (leaf 136905775456441) (leaf 136905775325369)) (.fork (leaf 141303956283609) (.fork (leaf 136905641238713) (leaf 136905641107641)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 108, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4588025))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163835)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (.fork (leaf 141303956250817) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (leaf 1368103)))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 137998441078801) (leaf 138000454344751))) (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 1204235) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (.fork (leaf 12885426187) (leaf 548875)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547))) (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (leaf 113259361976336))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 1204259) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (leaf 13825630286))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 11678277678)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 59 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12885426211))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (leaf 14227767331)))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (leaf 16912769148))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 116559910174766) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 109963242962996)))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 105565330604086))) (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 136351656640566) (leaf 138550679928886)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12885450816) (leaf 109964048269376)) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 13422362691)))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 14227767363) (leaf 16643981379))) (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 113263120072776))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 136352864600136) (leaf 138551887888456))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 138552693194836) (leaf 138552827412566)))) (.fork (.fork (.fork (leaf 138555109113976) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2465803))) (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2727947)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2744331) (leaf 2891787)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 4071435) (leaf 4071563)))) (.fork (.fork (.fork (leaf 4169739) (leaf 17516593168)) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 20872036368) (.fork (leaf 22348431376) (leaf 22885302288)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 38 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 61 1 (by decide)),(endpointC h 7 0 1 0 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 26 0 (by decide)),⟨(endpointC h 7 0 37 0 (by decide)),(endpointC h 7 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690608656) (leaf 25569656848)) (.fork (leaf 25703874576) (leaf 30133059600))) (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34159591440) (leaf 2302099)))) (.fork (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2547859) (leaf 2695315))) (.fork (.fork (leaf 2728083) (leaf 2810003)) (.fork (leaf 2891923) (.fork (leaf 3121299) (leaf 3285139)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 42 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (leaf 3842195))) (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 4137107) (leaf 4169875)))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2465827) (leaf 2482211))) (.fork (.fork (leaf 2531363) (leaf 2547747)) (.fork (leaf 2629667) (leaf 2629795))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 26 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695203) (leaf 2727971)) (.fork (leaf 2891811) (leaf 3285027))) (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (leaf 4071459)))) (.fork (.fork (.fork (leaf 4071587) (leaf 18859016238)) (.fork (leaf 19932758062) (leaf 20738064430))) (.fork (.fork (leaf 21543370798) (leaf 22348677166)) (.fork (leaf 26912079918) (.fork (leaf 30133305390) (leaf 31072829486)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354530862) (leaf 34159837230)) (.fork (leaf 19932807220) (leaf 20335460404))) (.fork (.fork (leaf 21543419956) (leaf 23690903604)) (.fork (leaf 26912129076) (leaf 30133354548)))) (.fork (.fork (.fork (leaf 33354580020) (leaf 19932823606)) (.fork (leaf 21543436342) (leaf 22482960438))) (.fork (.fork (leaf 26912145462) (leaf 30133370934)) (.fork (leaf 33354596406) (.fork (leaf 17516986432) (leaf 19932905536)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335558720) (leaf 20872429632)) (.fork (leaf 21543518272) (leaf 22348824640))) (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 23019913280) (leaf 23691001920)))) (.fork (.fork (.fork (leaf 26912227392) (leaf 30133452864)) (.fork (leaf 33354678336) (leaf 33891549248))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2629699) (leaf 2629827)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩,⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695235) (leaf 2728003)) (.fork (leaf 2744387) (leaf 2891843))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 4071491) (leaf 4071619)))) (.fork (.fork (.fork (leaf 4169795) (leaf 17517051976)) (.fork (leaf 18859229256) (leaf 19932971080))) (.fork (.fork (leaf 20335624264) (leaf 20738277448)) (.fork (leaf 20872495176) (leaf 21543583816))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 35 0 1 0 (by decide))⟩,⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩,⟨(endpointC h 35 0 26 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22348890184) (leaf 22483107912)) (.fork (leaf 23691067464) (leaf 26912292936))) (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 32549437512) (leaf 33354743880)))) (.fork (.fork (.fork (leaf 33891614792) (leaf 34160050248)) (.fork (leaf 19933020238) (leaf 20872544334))) (.fork (.fork (leaf 21543632974) (leaf 23691116622)) (.fork (leaf 26912342094) (.fork (leaf 30133567566) (leaf 33354793038)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 38 0 (by decide))⟩,⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 49 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 26912391252) (leaf 30133616724))) (.fork (.fork (leaf 33354842196) (leaf 19933085782)) (.fork (leaf 30133633110) (leaf 33354858582)))) (.fork (.fork (.fork (leaf 34160164950) (leaf 19933364344)) (.fork (leaf 20336017528) (leaf 21543977080))) (.fork (.fork (leaf 23691460728) (leaf 26912686200)) (.fork (leaf 28925952120) (.fork (leaf 30133911672) (leaf 33355137144)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩,⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 22 1 (by decide)),⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34160443512) (leaf 17517478012)) (.fork (leaf 18859655292) (leaf 19933397116))) (.fork (.fork (leaf 20738703484) (leaf 20872921212)) (.fork (leaf 22080880764) (leaf 22483533948)))) (.fork (.fork (.fork (leaf 23020404860) (leaf 24094146684)) (.fork (leaf 26912718972) (leaf 28925984892))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 31476121724) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 1 0 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩,⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 50 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 41 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))))) (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4276485) (leaf 4309253))) (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (leaf 21441483431939)))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (leaf 4260103))) (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541129293829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 57729259741193) (leaf 14844279480323)))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 43431850270727))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 25840603750407)) (.fork (leaf 43432789794823) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530540958600925356526526474) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (leaf 4210959)))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4342031) (leaf 79716807745551))) (.fork (.fork (leaf 79716807745545) (leaf 673482905652448230117843501064)) (.fork (leaf 4342033) (.fork (leaf 29139004497941) (leaf 29138736029701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 64327134912533))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 18143619768341)) (.fork (leaf 18143619768329) (leaf 18143619751945))) (.fork (.fork (leaf 48930482233353) (leaf 693292364427837482149534138376)) (.fork (leaf 35737953378329) (leaf 53332286906393))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (leaf 53328528793625))) (.fork (.fork (leaf 53328528793617) (leaf 53328528777241)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56628003266567) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)))))) (.fork (.fork (.fork (.fork (leaf 34638307647527) (leaf 4260135)) (.fork (leaf 57727649128457) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4227373) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (leaf 4210991)))) (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 31339772813363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 4243765) (leaf 30239992635415)) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4325687) (leaf 4358455))))) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 31339772715033))) (.fork (.fork (leaf 35737953542185) (leaf 31339638497305)) (.fork (leaf 35737953443865) (leaf 67623924949019)))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823216705591) (leaf 69823216705583)) (.fork (leaf 34638307647519) (leaf 69823216672815))) (.fork (.fork (leaf 69823216607263) (leaf 792339658304644129070137147440)) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (.fork (leaf 4292929) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 46734412128261))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)) (.fork (leaf 51132995575877) (leaf 4342085)))) (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 47834057990151) (leaf 807196751205662006868798095366))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523123271) (leaf 4260167)) (.fork (leaf 4391239) (leaf 57729259987013))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923)))))) (.fork (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (leaf 4211019))) (.fork (.fork (leaf 51132458688581) (leaf 59928551710789)) (.fork (leaf 42336231399437) (leaf 822053845287203943693542785036)))) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4391245) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 52232104534031)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 69826438225999) (leaf 4211023)) (.fork (leaf 4292943) (leaf 4391247))))) (.fork (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 53331750412361) (leaf 53331750412305))) (.fork (.fork (leaf 53331750395977) (leaf 44535388905489)) (.fork (leaf 53331750395921) (leaf 50033618231379)))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (leaf 4325715))) (.fork (.fork (leaf 4391251) (leaf 841863304062557166928214392852)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 4227413))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4325717)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 4211031) (leaf 4276567)))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 53332287348809) (leaf 48934106505241))) (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 48933972287513) (leaf 53332287234073))))) (.fork (.fork (.fork (.fork (leaf 50033349713947) (leaf 67626072694811)) (.fork (leaf 67626072629275) (leaf 53332555817037))) (.fork (.fork (leaf 68725987057755) (leaf 51133398294605)) (.fork (leaf 68725718605901) (leaf 53332555767885)))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725718556749) (leaf 53332690034767))) (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 69825498701903) (.fork (leaf 69825364451407) (leaf 69825364418639)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70925010313249) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4391267))))) (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (leaf 64328209031237))) (.fork (.fork (leaf 61029942616163) (leaf 57731273482311)) (.fork (leaf 57731273482279) (leaf 56631493189671)))) (.fork (.fork (.fork (leaf 886434585716887172541300916262) (leaf 57731273269289)) (.fork (leaf 57731139051561) (leaf 62129453998121))) (.fork (.fork (leaf 891386950410734484999266664520) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 67627146567755) (leaf 59930564993069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 69826438324303) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 4334095) (leaf 65428794531939)))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 64329148555347)) (.fork (leaf 65428660183123) (leaf 67627683438675))) (.fork (.fork (leaf 68727329415221) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 921101138278652443468940214356) (leaf 4227445)))))) (.fork (.fork (.fork (.fork (leaf 69826975260727) (leaf 69826975162423)) (.fork (leaf 69826975031351) (leaf 4301323))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 137997233119347))) (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023841403) (leaf 70926889607285)) (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 70927023825015) (leaf 70927023825007)))) (.fork (.fork (.fork (leaf 70927023824959) (leaf 70927023792191)) (.fork (leaf 945862961526514563876414799934) (leaf 4235779))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023743073) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 77524764762243)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4538757) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 970605443289509498214958530568) (leaf 4424073))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 114912857825423) (leaf 114909770817679)))))) (.fork (.fork (.fork (.fork (leaf 114909770817677) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 4456849)))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136283269) (leaf 134704470073493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 120407060602907)) (.fork (leaf 87421577486363) (leaf 120407194820635))) (.fork (.fork (leaf 120406926319643) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 121506840682651))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4538781)) (.fork (leaf 105014166282395) (leaf 105014032031887))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766)) (.fork (leaf 4538783) (leaf 106113677910161))) (.fork (.fork (leaf 106113677893777) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806583574659)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125905692565637)) (.fork (leaf 100617059360903) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 4407719) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4506027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 131404458745999)) (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 133602945179827))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (.fork (leaf 4571573) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111))) (.fork (.fork (leaf 136905775063223) (leaf 106115288719541)) (.fork (leaf 136901614297269) (leaf 136902151184567))))) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 141303955857593)) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905906333)) (.fork (leaf 106115691405487) (leaf 106115691372719))) (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 106115691421857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 141300197744825)) (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271))))) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111478853765)) (.fork (leaf 118211393167559) (leaf 113812943986823))) (.fork (.fork (leaf 127008023109831) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495734758279361364040)))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 4424137)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4587977) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 132507191877839) (leaf 4407759)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (leaf 132505178579089))) (.fork (.fork (leaf 132505178546321) (leaf 1148876064014398190837610709072)) (.fork (leaf 4506065) (leaf 120410953392339)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669796396540917596242)) (.fork (leaf 119311441764563) (leaf 4407763))) (.fork (.fork (leaf 121510599237829) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 4440533) (leaf 1163737994057486516208356474966))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 136905775325399) (leaf 4407767)) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 138003407855771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053766869) (leaf 139103053717661)) (.fork (leaf 1178586625400023222798062420060) (leaf 4424157))) (.fork (.fork (leaf 4440541) (leaf 1183547452611514839355532492894)) (.fork (leaf 1183547452611514839356069757022) (leaf 4407775)))) (.fork (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4588003) (.fork (leaf 1198399711211152762293703704676) (leaf 4473317)))))) (.fork (.fork (.fork (.fork (leaf 4588005) (leaf 131407277777123)) (.fork (leaf 135805726941411) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404873) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 141303956250857)) (.fork (leaf 138004750229731) (leaf 138004481728683))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 132507192090831))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (leaf 132507192074449)))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 134706483716307) (leaf 138005287166179)))) (.fork (.fork (.fork (leaf 135805995344051) (leaf 139104933028083)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440087)) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 4407799)) (.fork (leaf 136905775554793) (leaf 136905775554745))) (.fork (.fork (leaf 136905775456441) (leaf 136905775325369)) (.fork (leaf 141303956283609) (.fork (leaf 136905641238713) (leaf 136905641107641)))))) (.fork (.fork (.fork (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4588025))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163835)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (.fork (leaf 141303956250817) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (leaf 1368103)))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 137998441078801) (leaf 138000454344751))) (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 1204235) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (.fork (leaf 12885426187) (leaf 548875)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547))) (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (leaf 113259361976336))))) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 1204259) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (leaf 13825630286))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 11678277678))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12885426211))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (leaf 14227767331)))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (leaf 16912769148))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 116559910174766) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 109963242962996)))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 105565330604086))) (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 136351656640566) (leaf 138550679928886)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12885450816) (leaf 109964048269376)) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 13422362691)))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 14227767363) (leaf 16643981379))) (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 113263120072776))))) (.fork (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 136352864600136) (leaf 138551887888456))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 138552693194836) (leaf 138552827412566)))) (.fork (.fork (.fork (leaf 138555109113976) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2465803))) (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2727947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2744331) (leaf 2891787)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 4071435) (leaf 4071563)))) (.fork (.fork (.fork (leaf 4169739) (leaf 17516593168)) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 20872036368) (.fork (leaf 22348431376) (leaf 22885302288)))))) (.fork (.fork (.fork (.fork (leaf 23690608656) (leaf 25569656848)) (.fork (leaf 25703874576) (leaf 30133059600))) (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34159591440) (leaf 2302099)))) (.fork (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2547859) (leaf 2695315))) (.fork (.fork (leaf 2728083) (leaf 2810003)) (.fork (leaf 2891923) (.fork (leaf 3121299) (leaf 3285139))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (leaf 3842195))) (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 4137107) (leaf 4169875)))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2465827) (leaf 2482211))) (.fork (.fork (leaf 2531363) (leaf 2547747)) (.fork (leaf 2629667) (leaf 2629795))))) (.fork (.fork (.fork (.fork (leaf 2695203) (leaf 2727971)) (.fork (leaf 2891811) (leaf 3285027))) (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (leaf 4071459)))) (.fork (.fork (.fork (leaf 4071587) (leaf 18859016238)) (.fork (leaf 19932758062) (leaf 20738064430))) (.fork (.fork (leaf 21543370798) (leaf 22348677166)) (.fork (leaf 26912079918) (.fork (leaf 30133305390) (leaf 31072829486))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354530862) (leaf 34159837230)) (.fork (leaf 19932807220) (leaf 20335460404))) (.fork (.fork (leaf 21543419956) (leaf 23690903604)) (.fork (leaf 26912129076) (leaf 30133354548)))) (.fork (.fork (.fork (leaf 33354580020) (leaf 19932823606)) (.fork (leaf 21543436342) (leaf 22482960438))) (.fork (.fork (leaf 26912145462) (leaf 30133370934)) (.fork (leaf 33354596406) (.fork (leaf 17516986432) (leaf 19932905536)))))) (.fork (.fork (.fork (.fork (leaf 20335558720) (leaf 20872429632)) (.fork (leaf 21543518272) (leaf 22348824640))) (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 23019913280) (leaf 23691001920)))) (.fork (.fork (.fork (leaf 26912227392) (leaf 30133452864)) (.fork (leaf 33354678336) (leaf 33891549248))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2629699) (leaf 2629827)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695235) (leaf 2728003)) (.fork (leaf 2744387) (leaf 2891843))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 4071491) (leaf 4071619)))) (.fork (.fork (.fork (leaf 4169795) (leaf 17517051976)) (.fork (leaf 18859229256) (leaf 19932971080))) (.fork (.fork (leaf 20335624264) (leaf 20738277448)) (.fork (leaf 20872495176) (leaf 21543583816))))) (.fork (.fork (.fork (.fork (leaf 22348890184) (leaf 22483107912)) (.fork (leaf 23691067464) (leaf 26912292936))) (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 32549437512) (leaf 33354743880)))) (.fork (.fork (.fork (leaf 33891614792) (leaf 34160050248)) (.fork (leaf 19933020238) (leaf 20872544334))) (.fork (.fork (leaf 21543632974) (leaf 23691116622)) (.fork (leaf 26912342094) (.fork (leaf 30133567566) (leaf 33354793038))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 26912391252) (leaf 30133616724))) (.fork (.fork (leaf 33354842196) (leaf 19933085782)) (.fork (leaf 30133633110) (leaf 33354858582)))) (.fork (.fork (.fork (leaf 34160164950) (leaf 19933364344)) (.fork (leaf 20336017528) (leaf 21543977080))) (.fork (.fork (leaf 23691460728) (leaf 26912686200)) (.fork (leaf 28925952120) (.fork (leaf 30133911672) (leaf 33355137144)))))) (.fork (.fork (.fork (.fork (leaf 34160443512) (leaf 17517478012)) (.fork (leaf 18859655292) (leaf 19933397116))) (.fork (.fork (leaf 20738703484) (leaf 20872921212)) (.fork (leaf 22080880764) (leaf 22483533948)))) (.fork (.fork (.fork (leaf 23020404860) (leaf 24094146684)) (.fork (leaf 26912718972) (leaf 28925984892))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 31476121724) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,2416720113589386319141960028173,26611551472501694385986224773140502,170161711646017024453073155569078505495,43974660955555465882030788471492638,2795589178279578608743152335584827031729545696354209435686,43567507215594198805125342282715176,42512821916204311943080085215842345,1980881787940040924049445228588,17525962981982469060043605337935921,32886730854116157514563312765433374896712696565818,36348583891762914624401709066096701,25151990491887668129870123727786047,329669314529127012267222960764056244288,170160738040838447749610000645591928897,252573765135816229811517976824885186627,40161567950068951842328705229721670,334986226631124635566015799560618381383,2177945403340812686520137377560824216293448,170160738001191720624795248080247590986,43567269502090665129625028923592780,128285836808391481409248368598646034514,1355845137446244631239427649645437260959888,170161387127468201730075197489563570321,745385210328604288218759286164478646520705502933160088,196739373710084838569004015051107209370,334986226631124635566015735788138664093,145237708958,110339657888,337644439194149424428049649083057311907,41216362200273177183272971102195878,24989711405599679413259709092335784,147387617449,42269670743487100654289191162679467,149531234476,146314006701,139865002158,3347527697054309484932488564911,129667797169,146311647410,146312695987,142013272244,3288099320137791868688260272309,3288099321908733349556975440054,3268289863133344097525284802743,37930847710032401535161,291116590919579592779886721049558716602,2341300881777161219535163002824500014649532,30402882629356229726397,20771574467875786934626448950464713,2416750340277336151345822830794,36348613611995264012430942070116572,93546854799277730589743602924929905810685293269317,24015492156778941693797094019338566,1644360053834124851057981014944967000494407,1377623212093517935582562492290988233232716,196739374185455023761037313553412002126,126335341643389047187593023641062075124937609145579869088300664928617785861090309054763343,24016036828635119678110564402598225,291377246233548211247419733,204715715834702797636837746145349112150,2177964678688214697677821434983189379027289,25680515988141875892570,209004190203027195483829063202642501465242642108880671530757198171,220668399459944399538034935507264639327,135595292453435865174436906221228691810,21695965317381913088355,43162096766047774152942870219264356,24989711368122979023220606944547174,220668398816224042328298307708143407463,291381968131423621033005468,168167219684166002712700037682699211170,751328401830199965595201289394025873053751355124289955,69453588567979882419936918115894598625446277281280077806298239708879580491080322529967613113079534058,315254232085284389199242105508326226239804764046607642070490342590093757789435437691211982950075674649548259833516535,2460647057615967241518407468050379704698458566247035054545420193978403895231386111]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 360930077270327861312741527205861671656468134771112715755050979343140534207422509850923662787934790217933364812865904674616973257530514096051012610830563689266113240703936710622975683843483561196168251842630748135923769469771904320189574733824751892076785035197141875484200128843372620731239582140483640212463798246782697892245091236477339689229073307151634153932388855191089378700380733052655094515497163797700076848631918980579312443322095633564678709254124920722673683416427286790543571772457591808736344225169893098226309855316311740318143020955792060628853187401168828924010180640862926215925193009798920587635324454943074875759050915432549769027481330585663456845380043386354854016632075570324473238741338442925331573393672799425315140302978181791580129517808017006349717194519735959282322424782929056517746483271371364716887279441460852523746504542277012201635985827648614402529575232074371200229398043345246044063163884127174288842848304646930965620989190912253790859715841523641306541241569381099217457211931487614947199891883499182714520235693171097261870951655068652648400031724077502528723348032188160253284451487937615934846242757361036583411354141241237893312816551193577008476636510631175955588434224794715841008164377471893801325035968719207258359126818021674334116618518602598871610911370271393638461598027253748365516184412979701930153600690302343265133840147470483002264583329383562836915233340688164134729798707222944773202076130118582888985760485254716735946192641703565374537530754962555803799968489229461624662584080167316202262293272828990851912131767379030491125966682318206331153605885941225940895239808629682381612623415707730647875678061007996797983807897100459614540386336980740622069870132850740349966345641237511525272888202814319050985382845269160280087527337622074331162525596679731064782172271499987376032668014226673684211574471891571892740115403404430438448571401524021789328380034080939194142641449594808003305754002299760749885809065085107186219539774695984946986394198968957818711960625557208978634256486291148284999693365504080974338980349587463475694797268199267917350760272472757794726337860523856610906537259322275731741204778730608418059107212670778330172678964931638864980823403358519164874741105877624084541951060036306527359763557212372639456737232948415814160908998193589681990252972180398421119268573217520867890699795357820751470023170135784245057185719553476839900551251885827584777887736865219351591293265325616438538221695177392972203453414461632714119521775535810302145307146987709218927683412217464189890333281454828735191080455258167962793710557780304188486133375353355227670297640529568389035833022509946578634585845146490898780633880043474330981374213435239387736200840301234376209151685274611437735044141368813720502922745455979726072252495602994037911540624243156614237765511273638529162946462792246001775142948138422021221233128524977428147587750248112397412473689812800533960556758424914199377964862007995038249473615304137064336788207315236016476138778059852221749890382084236368285536195203144082012091887599733644148530406539385326574362597548833262143846)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43242750948432238402841872903017230,61873980822817709363727590869100337615408095113630253840601872,1807715528375983369304425462182405211591443,289792231345834419250932274953537065838,70047594940076596679179888153746883321940749836577573644615695313768557321133316054819235126171129058536955417457,265862476172014914599720371986606068594,297767842154862020708585894520412967798,1408686131862070583762789336512756109505396153912402215666541117700379071641123820857789150599382436458248645223716304869243234653048,2911758290802637286683556647802,4912455596463784758257670165372,233962301564954213651421275946368668542,4437082994599965164110731023231,2562385146628488820036412365563203271057895949130535501254468550252129387048467498153290127121111812244370418025195737985,2341300881777161219535163002771723456516994,41657524977320113908159717963498964063937754141574,122047429718497046194311240301905140033911867413387,3961659608259324773984574608270,42594189297145527381072347183256464,35374632025900666463176820036080530,4912455596463820795857493037971,329669314529129430118844100839923422101,2177964678688214697677821434996383518561174,10220398796649307546945046913489276389635866468181025750044123607432750962841116127095604757980694437238510487,329669314529127012267078770800868201368,44542568424457712653901311507501978,200727545010123037155373195676716569499,206045106198739534249954757431967028125,41945152189828673927506035142103966,27099339509208760423651869536490400,220668399459952862018772237913366631330,1807715528375983369304425462184607456072612,38133366589275718217158620500136870,334986226591504507170974256626002564007,220668399459952862018772224714126824361,24016036850396227171037260188619691,1408687486448392726613724796304182353277658800963697815123740788925005141684691457047800805441154622038863702338537988568447711286188,204715715923870748239973569215937516462,30830530399281991810323858977592241,200727545010068633427437175704557556660,10073614885225942970201954376189942825424886308874255758124917921711987898771453099379123570581646393299014582,233962301564954213651421278145123488696,2674044785497858175912212894649,904031575804392245143645056591249485087655456158094267,233962301564917944991317048545599984573,24502874146735860711267074377716670,1644360053834124834132871930343378427253695,220668398984582678007402633110841856962,26936099741556029352577140663915462,380176407275923842260080016913644009504578146004177865,289791419692923541869961864077247124427,1807715528375983369304425462182401990366157,10000222929514260681842344654504868734575663520745872420922341324510134510525911639137241643215250631600214991,32453915510862602248077773164024785,42350324925871564904188193846432722,42674843479529991630971349867008979,42837340469862738669863241236419544,42999599746691952033254819246707673,42675318935560134062768136188400602,43486615319706200879726026239841243,10238746785577228119037933480651693085162238988094371999034024318147846345849824005560164906405575442730947549,10091962874153863542294840943352359520951258828787602007114818632427083281780160977843683719006527398791451614,10055266896298022398121004355992118821154781080485911167892043456655420659552035274530922088489893648077525983,10128658852009704686492550624641785603260271160139296163851646299515802191586866788389162682189417670047273952,10165354829865545830678323758966618994313016199965988661831447720945992957604282545318282979039179681032147937,44623618776673100561448618115273699,44623698062872319335597100512646116,45434994447018386152554990564086757,138791064550,138791326695,138792375272,138789753833,138790015978,138791982059,138792113132,138792244205,41944676733798531495709248820712430,41944914447302065171209562179834863,139867362288,139863430129,139865789426,139866051571,42269195287456958222492404841288692,42269433000960491897992718200411125,145237447670,145239020535,145238758392,145238889465,145239282682,145239806971,145240069116,9926830973802578393458861838890609261213906149567485766205712235991224834701790071662642383182598349359518717,9926830973802578393470798385855201952470173441092487424962738481649752978491080125279001049515726609630467070,43893452030941640426186517068977151]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3045721391305598457830983978450287606141425568216466661905454225876044454068412602990789566752659765344132111480946716024292602341175423378458203396132846999069844980726038255409506717768262578665176462957918875524172329249162462681338757755640839314370010552006328411189641293652263473876953070318969121462080068674402895991310291397132773061471900938649068063104303084680869593740858572438646464343610930994838056947826740678762123889957162214047070359012213599788430464338975868200230268057847060676496959295706046233522829485088371332287879694145177263701155775010537485896830413544660196998937108484601683957639382318907444424282793255886625205318527156234332602260491881526264710856529223950689877996356958718854383066372436272516183062329305397527690705484537748855401012270179885262123292438206973175737798334168588769183040912453258046695877873174912629476833955532074033716727304731423993916014987475065021887517556458579951242649388024646763809705606635421106974652311974171505567102673357064452691414552798052832207695217066770382078922976527460974967091539204230378677859133020608521631430585669603634359319367077909659388892687524447396402629287184111190750167745816110070572897795556788505785654673000799879504501705926174684580260916977435009667050518398802136427057460046655338900339994739846351129035047116625876820482557395052915436599302521738759081966681481659906123241603011016304216083426060615205035545411711668343821729046574478895099637970897373452073588620481476658573880747689690171945458001074898131798590582637731731264936110314172825046697702268024146138799898257380902122245395871361461736746185749400597381578708186592006410954729931618323694368794409240698685669606064081940380064510790544115062592247056468358115997841177374264956237367758208554647932119920631076230925333475166408714284787750715298606141252611604576375311453390200314627960766122784422693860424401406244295970780520722066394593716005497019204165347514432560792633851450334750371026076200983490414407587067064313208594368863285517066257113746238974858972863592076477385145156115367534317603814556118468686366028295359304122978856578334790182718889444131675923855165019624293737645837473178140335259072020662084131633772482309634133280482872413568988928005265266052886743263830284613721913887475387387602442831645963471691261760562551885818244869889699927368084684494864801503493224498937230654356846802890407256774473600813831159505687914308791749279016055340798742807825201011626106217695213362038903147433173090775145595139912126688474699113875361215790751152551124644317140385595606914081573177004672070964993366928914592864352466799018078177889934908569864147801479441700694252811098470581088398470875402694602164704902051206177814816540887700975328931686249580959019544710078496491062082131184372092453002610244684327776530116482482794431289133785704520555495331225479990561671353000813106965249617761403476015466702726160482909772729263486270603355197666142461427912285823774949647070655836853540534654975158596811923656825006051689660100006024878853403018405191538903990300070788478117615915078188880713495654525986139284558748358844335415428183958117609068045857762130845502245)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [146312958977,140938351620,140939400197,140939858950,140940448775,42593713841115384949275560861864968,142012093450,142013142027,42918232394773811676058716882441228,42918707850803954107855503203832845,143087670286,143085310991,143086883856,143085048849,143084983315,143086752788,143087014933,43242988661935772078342186262139926,144159052823,144159577113,144160363546,147385390107,147386045468,148457952286,148461098015,148459787296,148460049442,10147006840937625258573500644839609607530376388527640754084520764572369430806284613237364164281170415268762659,44867086978116139380684467528078372,149531694118,10220398796649307546956983460453869080892133759706027408801149853091279106630406180711963424313822697509458986,150607008811,150606615596,150605435949,10293790752360989835316593182138943171741356547834410746003726450293132494875947640953845351680218459208258606,41864200768830801872999792976761903,42269848960903835281478738002482224,42594367514562262008261894023058481,42918886068220688735045050043634738,43243404621879115461828206064210995,43567923175537542188611362084787252,95715125482267576583578257244383515701,132933509403897990269499990891456271414,127616597381139409817474135336864093239,167493437809288859307717168816780907576,42188739131948003989034980151104569,41945350216704183943947613135672378,41863963074673623860926996015354939,8762595218031459531729805416698940,8762595218031459531729811590747197,167501388513913947975489988836631712830,45191149885203199064922868645237823,45191407408165212963735842744898625,44217990394058842542234905365320770,44867027501375695995801217406473283,45435014256477161523720047385777220,44542588233916488025066368329192517,162184964378319170115823908562999186502,40242836246231619887554211526120519,26936753373896771997326899487872072,5031294213900534324130001359946,2931508511770125558515583161419,26936753365434291260024493385880652,26936753373896771997313700248065101,4437086614293784211702045217870,3763492480381300689683561190481,4417277155518394959670354580562,2674044787859293618926168249427,2674044787859293621126533813332,4516285765982939033117443494998,4912455596463784758257938601048,3307908780684068547398021354585,3307908780684086572792720856154,2931567749578026538715247285339,2931509719957967308410813944924,3248480404358026903089242707037,3248480404358026903088705836126,3347527697054273456135469601887,5031297842006212819711761978464,4516285765982939033117445461089,4575694797429831507103957062754,3565412400770423373424914338916,3288099321908733349558586053733,3288099321908679299764377228390,3684259481425906158219733636199,4575714142308998702819847902312,4912455596463820795851050587241,4912437462133768681051288769642,4892646137688395506226247963755,4971874301383395579727426819180,3882421773158037992859834127469,4714346501600092891192249685102,4595504256057592763350442841200,4437086614293820249297305212018,4437086614293820249295157204083,3169281252668908119269104424052,3307908780684086572791647114357,3307908780684086572792722691190,2674006099871630507778622297207,4734189810446059357424279032952,3248480404358026903089244673149,3248461060364195340917863093374,3248480403177309174984658392191,3248480404357900795702069695616,41216362206317068411627154429088898,24014927634359034497631122274653315,36348613611995264012428742509991044,220665883688486002845391156710414390405,40242836246231324739633639013782663,3307929330356966659838521578632,220668399459958907385740074008964404361,220665883688486002845391156707193164940,26936278003712760627722096963097741,28559851265248772581947881634043022,4549711394572603867728902718383357571207632016,34888101768912445249870628528559249,354244615838900883189965544579389297812,34238985495089327314007140776121496,36347989618887365047954577283880090,285803330275256584802972368094839116955,1430899996627767868591858276044089805040776347854247068,36347989610424589072672802137445534,82372746414473399485407271166642969500455271821664703807348376931645595093556664748799076226654681939196558546081,36997412993724048735567014506140835,372203474579307724337596985681841820837,297767842154864437379453350276672951463,3114405128403832712753000328021233302698056496500839650472,1341079759840499971006083916684386130050996685400183977,5516526806482755459275999810730,27098388731365660535821866190967979,1937304864022783765156811261900865477808467485381319824556,3961659608259324773984574411949,82523053139770924811922939197872503345881908061717820656825960134048525450501751778232526629445462557444809004206,36348613544293942338457013966607538,110356576607101797108096338201424233487612941472949,84326733843341228730942060296206714182906432259279410317529159600185261981789771062812647460204964921373335065783,285799435537612702230394078295844394168,1408687486448382631080949663856211681356272436374132521190551361430804995620992406230216610678366502902475065353880247131077722870971,904041075565377921909525143115272847847696676619228348,26611383109028836191610010159289538,26286993318060046824709804441834691,204715715834672574343773432228915320004,2918337352985941592883281858904180409832648,204715715923870747649659740058528388297,174443973988401363246565036099699655027577094983116954663274222795,43486476661956663344217073532376268,27098388731365070240011506680108237,353595011675925481313622101479824364756,2931567749430452586125570872534,2373973971095984761285114265297955621311703,36348613616830967308897256181634266,36348613616830967416983647238526172,2853011777545171869053897302618575758234845,329669314608361220295993045049566205151,2931567749430542671314674816225,2931530272730134617810258924772,107672989922924603427946649144337168615704443799778809363174631,337644682622688423272516633379289797864,27098388734991847698855393933858026,3248480404210543035688134415595,36348613611995263976402144514282733,13470597561005256487898437153726482998486308078,334986226591469448026535107444248155375,3308016377443467720003590493424,200727545178486508242608070025156170995,41964343434077515671559410883274785456876090745899158254309677809013167349,40242836246231324307301269463536886,30830520495764334128664042811561212,26937228840794848972137423902774525,334985983202585639082281626363433325822,40242806545342526317200218160272640,40242806545342526317202417183528194,26611393006504373730557868005102851,862311080207371770828475226045567417779263266879826537581291836679,204715715527663444600999124053932512520,11330096293040006539402480719477573655202960649,3248480404358008888690196354315,5476929649892202222477537252620,5358087406120805716087221327117,397739251164516792961963280,52093929536524157818132,138253991962742876746046859520825103638,171958756320711314749344072489046471542043315074541457425514490595975129800083698641680728094318102406780268274987537719741224215,354245183993966258135752028319805183257,196739779833637423912077283177338770714,26449272401930184010181749831210267,289791500574969112473386972039515608348,343615741612568149783125404800753407262,289791500535351403996074101564446774560,26611551483382321910427464744834337,28559851264043978941085557385893156,40242836255903469112283620210808102,269408099157023010857464874322448136472502234062624041,337644682622696886934710375181049500970,362234832558000212017263669949102101804,285803329829580036330057194135986017582,269415772397458143863466829732639541073837354066744624,334986226591504509679803576414528869681,334986226631124635565997741180838483252,36348583901434321181318742463747383,12163081962518817783149456122192284835645991449880456336699,200727545634048443732645679314963469629,353584951521513355536728045205090014528,24941062414879459814599828556414657175374049999992435350150971619992729080455428097634251449978062556109494790568481062122748913926640966,206045106109543777319787973784808133960,24015403000916416018380011912566089,26611551471292030570492455897830731,35374939035030409237454178627523916,24014917728420868575359661779752269,27098557110553816461373319265326415,329668746621658110463587248389175547218,24016086405474498940258565040117076,372203474579310141894088338353777874262,4437078158896686718790319641945,329669314529122173022133540928552867162,24014927634359181999515119844037981,196739779833647096794409754901029819744,40242766921589124199874298682840418,353584951580955029456525739244800513380,24014927625896258540359344638301542,24015095995414188626730668753360231,353584951561122601090581810463697343849,297767842590622959166011719239675057514,40242836246231619959664587495085419,312791155594297952485621241716553521554457288604252287736236239540928984635675336994045582948186609485879596866966893,8550731804208568930565443524647041814031113975081357692294008364789474411143045223847400906479898676938511726,3288119872614595078127415235955,350936555684355638941192705867319154037,40242836260739172552926703639762294,334986226631124637632339366196803278199,27098557110553226165562959485932920,36348613611995264102518327780742521,24014927634359919941346655232824703,354245183993957794326849152608494523777,24502874167286566609022247913330051,24014897915335315691232747059418503,24014917721167018437698118224188808,3049095516376232303599166139747339716334986,36997412994933269685059215350306187,3307908780684068547398826661266,334986226631124637632033121417578681748,30830520495764333570149508827223445,20991079307323585847224664633038377053686650023545058689489924401036851279133389199430615038130451094009448204656742261429654,186104251976621769614739479548425147800,227315350279731086245170045999448266138,359053624936848659371365791,26611551472500956462171267321206176,167502038204720104756529083238304880034,7552976174660364912564403182263224806568370985550567708068,196739779833645886687998519554443842982,2931567749135250637747737105831,206045106109574001498440136028421133736,6154882267792998118155891478051568291361669257871873086890,233962301564954213651421278145392121259,40891804028902583452531050313160110,2177954044864248418350395662832740449392048,36997412994932974555168432090944945,329669314608361220295884897078341965234,22124680549787531966617639276617321827729315251,4912455596463820795849171539381,40242806535669791036232736749163958,36348613544294975410161736666748344,13732644744760477662857886165045544297675492750495447061947,40891873363221060489669272447751613,24015403025095670316473141196264895,24014927624687332720740317417149889,253903156490171148963476126669362632130,904041075565377933208449875214025093337189220350170564,25962445012732919394955619101349319,265862394982954168886372903193915430344,4912451970867007538901256017355,265865153450081387399248813215248291278,4912447133983083493446827644368,22124517209599111930889837118966118070140540373,1484762177746926299468461386948165046254923519136011734,265862475835275876673440246468148991448,26611551471292030678585444024489433,25962742190879372694534449812772318,354244615838900884223001227105633670623,5797046794722860128326353770939874973328542862633225148048680883328480,204720989895025047185262673179035080161,379785911415946030206749468918103997838365454727003184573584481723335044710719347752277082643574918910951576516809399778578372070,351586728002387962581041538487933834728,42269383506330724808859309045880299,59662307793144722549982288506368991346254694603238482397730298,3061384793783854181188225833442253936552406072061381548085116935768318361353024657880080816168212902958029226923350470358095783630335]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 18222049987301124813112045105085827611825348373002509169616845593061111570601246441287360908191682466904256883366632153811038817140315501696007395807301912964136363117260033785244757797657418588468416247803337432368039214946223401562005543041158451355221041102030075838992764451255481099905581081730315854358990841362707898751182263765050919019803087536827773446171794757051941632133450662214941887707611092652250407996817292875121912401415400727738754551926594351012445071526502455372401917314364436384622892743757713814279008938325922879200501665020156463526842243249582116459946852977719478249550131347151319987050319805706409728382061815356115979773217714873226326839758014590998452120471060765537064578090910109326669165060152003044583260666807383760216594837014951008153444012686102032384739990347755456235348460149958905140605783762272877103575055409511404022777930195908427367600594538499558508338912547787243566416170181995962845128514961495615146025314383232017217159737402671698499846070777564280664637639742517922363722948944381709133801609085049243717267577245922979570751040498019356225714949152469110489151575456252657762695923915752888069805265620007388154308795489599979493425839296311165931081575006661467400770110559057305677792358740019663038020044719118206905664470605504097733877997360417369489549550625126615088983211828056361424371699523460207110255637399355658337496210290601119117951900062700842571682238732182821340841096408649317122877386277617978334176068122139711313849298598062546502818103597898326455855690717666126663145211736006757125947703979960882587959692025056883860071917570439635911101976965237181566193743718499247845517126347836334919787583903363908886953183552314980386070440299837121524358948105652355495215903208897446909397362329261266747392073722174886353686443551088634463643750465856187329719578263455808001686957265137319250733122157092432018167588472698607474131805509930473568295190205129683635668985938078733099943035007712617495180606680992046486991111851256884837481774046417388557283194626238328474683365207858162035974074423804135079628113281845917549779181888077171896090623656968994926109161288461256428756617758509079807634839097135786806803307685149654734440882795413461642124717164200222821769242933459411699307529731166163990668729932190234823330097672804866819170062168418084372853870735868083372322928184075409938551012524180699418619150939855527678339185371569895814237286539573126494308889651012786063338305244504038987105568889601236234413627001616250867162913488529306487760137756338974209339520612240164181721705487806449193159989597450209288750223450691615831494077187032487309801420495181540418519392951986656453014074500982001467208866323352899330656429498581794830030822439680961121858600433573715938609617138197391676489099416924725227087415526241448429175989142733971816071359775887122636500703126498952740515071484632977309137971463110778747465729785444479967477546345854245393044261700280144584697811671656553753647280448857939187755714424797587074239947171439603129419142980640676784428414639846175734654730420107630698019298304825787236680478785792618325246134009590312992737959678155109297209863868565423032919447344380315727036043883100055983833536601758686977398220693144031657349141667571335267710532068803216426357155606744848323720214683342440208319404817614149592559998963510592460314971476123832585201388951642832453078531687011220365599977473800767311280949655052337408881882108015269233337981654758804867383177873654965138591871090196291040868378887387661402182483430743832248368613939754857107185140204990752185655236242049088371357524490927207256012649843318913006303767843995781949514904217213783652655653897364478743160177549843134488467622650843166499231870896577813496914257284367868178122024229881299746229041577260001376668174086632658193770068312724149791492135489342562081449853865213894511431368427632592300415127944432226033700204403024252130240931003700522969431507190594110181062653088708876635410911410160962833771967693629094564202591877586703160589183728575559070157730877461229202615677470840445885032430013884133900651585112118546017242292575873694856959631669155601079689262988269330298)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [45615444409196696627545049352484500536961902152777126046716862558569371870617030223042399930569697298614076821760396981540373,42269383506330724898931301593290272,5397724465529006885500142130731,36997581374121425610610668426499671,26936109651121710621469832621758049,186104251986504738041974677508349728354,265859879686846611030567468710196942446,665273642082166178447245039319244706593112688069385224648757934827331193883269307310754665076535832188853,367552069099320913967103495404497475511,27422946905149826026989546490664888,21905774902143333542426947486848953,21905774902143333542429148926023610,21905774882800077508576728058009531,21905457970150020451226353882208188,26936753379942138965160792841164734,26936753379942138965160789619939263,44867007691916920606535989697025986,24016086405474351366305971874011075,2931508511770089520916028692420,4912451969686361943163406817221,4437082994599965161911707768774,5199430377267353556949168986055,5239044458524485725745940961224,5110298694438806177156432041929,5437327665273008792122359420874,5546266388730122256313482352587,5516497788721093635854842369996,5149915193842761513585971795917,5120204632899912386988392814542,5516529224629542598112285497295,5159816296010221388152397010896,5318272621038750063339484911569,40891843652658051298917663467378643,3248480405686318590380841637844,2931508511032147689380639905749,197398795817199366765743537970797975510,11683341414609014684498372260435927,20445896999212123640973902074779608,16226640818596233474598515771611097,15577564092362419610404890259658714,20445897059669336607606599421466587,19797969284462789320779285712345052,5568291553857018631292120282285705631953357196384257789714350299045397202103336971848158098226897892081291822442033027037,163706025371154781616953599482190788302644208736222,110356576607101797108096330946540970069349691234271,110356576607101798487359603907814437536325272082400,181245383025747839290583665398798318501103398197217,46359112196562811490300699940374731557333576854994377986099751823693670491617549990319990394416786372496265208384868768126946,1484751216127785373919611343037419485392744503099004899,1676260544721728074391595157167801099542558120644515812,41964343434077515671559410883274785456875522759202093493273469692433209319,48552154674371923908584,43829788191502278694889,27422946905149825990960749471700970,26773830569670458164952863059580907,8762595218031459423623622881810412,8762981469831269181649889574098925,105262583033126436868710354741890553928132723007791325388052462,1604372926958157698836743419768482128931013011853154287,707647313808942886758588106803519180170626963419207819733783549936,186104251976636276724034412144899626994,26611363294734209913816903898601461,135576197110,11419359170177820790388746603412444163606321145,206045106198705684326987515821158078458,388070205934956382462777341,26611551472500956498200064340236286,43242770778445114142980012639426559]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1290443053112376453262137017011096488356946423693692768431222928614009677732793891689640331169177483321792246996732428264438848323122276292652285029636028940347469569442335304485567290293125636321345263191285519561706681801279250782953334531495277403764064121870798227600210584214394558568712379969633543706002776603500630152470617087236576581957509098898912679854046254236286598023785068453777412334731222999103567727740265970024015181679236327353988166306153684559676838463766033147046503050354656173714685389918576585573258500500022970700101105207371461029883765325527809511614354646566277737003738000764323066061153360951298168739709570382245578187631284344831440127438826542610021826853814230516910759836665572771084904243113273222642985570039577583543248006764807291932625222089953197672120468032995301057903821124939994698416744549719656442588501055903336765755257515273046292379545516098226223535991169161196399952444898817932961512119480422519071470723874813629892153957626108000769021646324057909512037464269698769974661335042796993569077659639323854658755010173346058908969265039218812861141918610848583843122598749621810317150585148573131011875521218583600996073300227983035532720357618503308253392465884361795345431445601662915089854354082020732849903156921771183285164206170214457262241668405664658334141015084946786254460390212050328079033852812805511320144301724926622333143522965778457442229868418827908986629011921142346830293260743315880376840106457635835358414080170004145595390388814096217524533928960791720629031322792879318873351981923759131021502720338038513444168923431945507010979777209580952883837598548893672438931148408541302115270441245459961714616611517204235967214330357464724958527672172170680515552282838628383095031539585839556345825686328252673001746741872013679308530986376262111026790359794569950054897773895499006887435729289157493604058998500492485281311174831021560018061143541307165659752645687829139790321798294011731842157783110420365559193999228298415871130655902901614490105652729942172604506103810134588895142993159260213325405223786844904064780775739667554357019535913350191340672107515648098327019541899325408724028082099053547267330069378666080659739019016371381665608064834651993711182967826145444940177316210995553489764348275595259011416757003345697776593022343251017212410436577829586280927657917458455697977643142135932646199142503448210756779396270309910942057807876344883948403635933938782204343161170670360719764714677220042739074277815490660147952391600017603855741195430269586879799867254678717252639726408227264372634906242499592179300739431207568635367957167965065001052357992101807195441604993599679320271354824659554166255009230323545603561422575966831368661528312840075245441965600238238788668274870301610246639042205108786837772242629822733718587319791402584959039211388188318873256395803060297262856623417497949489474119430975017201852651466132467175590960758724688120772803320267698170903207375437063463124069331072972964295469287266393553616707549665049636276425949597501470189592560738902505722507347907290363618306053978417523066548)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [94768502785,40242806545342526425350395924060162,2177945404801116451703865372547618703939587,4714346501600092891179362195460,4595504256057592754539315238917,26936753379942138965162995085645830,38182514110632074278029936731884877194663262611490974250353083560014180088298671962982279051052499504150507264007,2177945402042579981707936028535229224818697,373697585963565363525213394185255823197946277524022625597652384029478829186305398228430555316620825859299060455648391939762526218,4437010450491282843585693620235,24015403004543193477223899436587022,26611551483382469574447648922146833,41216362206317806281390102811154450,40891873363220765341770689896257556,40242766921588977184368063338158102,1922051727291380289608230757603231918037031,26611551472500808888218682208196649,2562387610757255290364625138866522982661960787635313908933754829874631650237635883815806398478782190208123682376797755434,40080557174451183692190109838809134,160190878688585628133219332493178083380,20445897042735962354718315838478389,16227710442316818661999646230485047,81210161378830057606573048541094674789279586725236271018010722076967466047377488307838854047524296760,44715231907040337172537,1350361405726516244266996613598391375763520,25151990502771689855203334876338247,11330145295695090796410666288185233365271648328,42269215117471162128203851665414217,227315350279694818322863526147483539531,666178349771904796256770325375232790627870203159525674703857425874450358989963989949586113056716004673662329274079308,289791500822561956476607513468725762125,232140616978426982589831248,3179183572912907672899575453781,26043871829302538359198280382486615,47371563053654512605272,14986318988001377439837329400976686774574032521859721796633301204935048219023686111374221114447968,348268039251119611297962568813996480609,4446984094996231338632289556581,3248457433439234608620227500137,40891873363216485354799449295820906,34888131550802225155689387042216043,1377628530141741922458847816483072544348268,5659071313056983824499597160690274848307321393431930906503025347741719498896658033820824561442452784861453784727358117997,4549891071638355204385110300131858758770989166,12848960464113831284714535611809212740503681601742701697135,13462141313365143617471599815054015888952075427289453172848,2060145019929749903983484868721,14604483842678171126063670352779380,40242806535669791162333527121762421,204715715834671364975213941032007899254,220665883629064880959728941110247463032,1676260544721728074391595157166590254937294052482652281,980554908393378670689491458172,21294430418506025786934206514259845263562551551954648928950397,3258340395667877285907342203011,1023782637246374174374468139226923248000974142375565446,341258444614200913996833975057638725687079334980982919,4446975634582358083198315796617,8032388858218151860399957738625163,1257866775377427699580484556942,227315350190570389196951915093632981136,36541956938209240966662420811506031286971317459090,26936278010966315509361283783071891,27098339224645602340967028900698261,904041075565377933207963028057686032226135089380333718,189999762744103641826122243552342881194195961354392,186104251986525289929022521747618109593,27098388731364037204317985048860826,24015393153007870083274670648596636,334986226591504507170974276417211865245,26611551471291883068604057329113246,4912451969686253803995791792289,3307908780684068553995091122340,5122598870948824552263256196400397639399438817967044063767555192723623,204715715527662235232439632857025091752,3248459852176353591022632310954,25962445012733952412619347715987629,278644593320595867425281739901218278747926050733860478624069801983688388483247,24015403004543045903271312713062576,27423036036831769076487460338374835,380176407275727795746611374063621244163412610817038516,356243407552692432836389369606797596854,25513157709174282682218376104739414928141933905928956340705466,36348613544294680118145767288314043,3763492480381030438511077398718,233962301564951795799818077683256170688,20991059121180580413738290098760555608159584359685236502137999339927236293956795147667672740900345701547722961618373384968385,107673039001695123204156973416685024460807114910776816868726978,28502225811452361162832354720013255841776448673990,1017796326450663813898155357799849828476367701811501260,26936753373896624423361110571653326,27098388734991847698855394204129487,27098557082746899278730761104464080,26936109630568790988305223232166097,4912455596463658589289255049428,20445897010097916848299105818155225,1484751216127785373920747068845963134423286490103027932,13070103765463135331502226614322835946057890073998031689950,27098388734991847698855394204227807,2700641055006645235189246708636377554589927,26611551472500956498200073198606569,24015403000916268444427422236154090,1677031144685535290778904084764570642159852,10544766659305177203909880124860000036937766334167423391981,6154882267792998118155891478051568291361669257871873087727,6128922672559739287582875002060237473620269091998390622126147222687769791531968757721265748585924743798036901,7552976174660364961565064018878363545294314455725190158768,568964071289049055106095243173098003003337260778688636221825662724816752411692328462380705074676397873647,568964071289049055106095361744197382015121374515377285118243304473281050027629904866946729177721149168115,38483182629838483495600679229299937645577686154485637445848438323229307621256621141253197549558153839536976796159]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 21655890756298708563039108852734775614971539241677440633317372523100568070918132804522852327642800893757872925243895185341153620738113769641728765373396132880527249118899329253407586633366886266787748518447948646297041820281239583469539395305901988577785160542682637823171280606370162099391098633752587090790738092486228308720380263444402378734788246690874905121142076668788101106241576220049572167072228119302605122101058006715228049926993318528546936997050357583770849394916827468483905944575830770854613648867731015440171536501787511552151885622166138842681870581284239674559387692482909545085267102009692461916637957947684854289009304736389718556542122177366774601571904957741993844757115823074838052777912090900594885441144985290059204851857452370407082286455388394182595935107444729506481319281462236575085979459575592937907017937833742750398648009695515495015634333840141922286341956703110004131942686124342119012618229088146292124904383851045379082902840369868858425243311436693840616272114633258657714259515340269933276969881499894509041579677528293862322660229573858538979003294157304184178104067132584055651866041227089854742398188472680895680345554099555662157740531525400391382721527146101901613144728412271095261149684343613871972576551693419931197693049228977343294806523770168518679002326734713544537040804890468700723544172850104467110943223310269340020003822423040169796175748239158943131825567089023682914719502291711225732189680935794220453690636606817146190542448759620251988695255073337219043333039434200542536859133740176830669199141453188127964906033862311622351692123779999942552644820851305342992130944386880739181818383803291707580292960288966973653981646239098051515803745940456262270441019042796114564087500158911149542887083232453185758443069999261723278629679447420154052995018934569568159836074133791698333195486781720898629895987006033055978665375701303449674592147371749613691525971024471308167333059881434423883392373036048160077583611218047466814971434576095114984474277616776577313572521990810141131681310838231536042659992429323504153494198541106070381387348744436616707532252302938128073455627761392195666603216490526036533002904413392667673683730563293168950730234586400658416282574908791966304882294757086411901530953276894010949676335891441556977294122670475488801176860163929826000797530309641196755306858392324700906200339769258860682045547213633819794884872008483588478744652135645325771510889039515599222682896764772129121994692525839876052488656189173940189875623863076283708234631207217092800213021938647455499729053193237084340827415420453459526134504196450661287786606241173263675970404634206339509981764601484632451316885931314906175955452374523260960353339949115389324327301767207739729484340204373427339035997952018933425053372699848892373394525300986352457944746726035616559466851244217805441260949876161501749405929957694430935319119188749428293948569020238497141410498776428361125229630128283642499236737578239974479618256233597928753033548442709469224005570602005251918381849369440823722146524683975679464220139454136937815603101586596796454591375004820545592025130145705684636268954567303977881076358304450675037284440727576780587817743897420101109509933195978119941475156503179432953325876494334597195295342569791174248733349247832210898058692748005834)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [26611521761939866039092088924281479,482195534931138992587765887612332214764106456075089174083833642998268342409909,329669314529122172874451501947819563702,8478225339785949216873871598072199145385144338822190507337428635901236365959775696497111296219832,206045106109543777319896053578794769081,354245508532341465924518042068999903930,36348613544294680118145767019420347,265861258920425936322660413900134554300,379798223583364748586904948342630586712472297800622358727542277614527333539656797168803303860005370209611413544937934141928872638,46359112196562811490300701854853245047372613253958794234719059203996691567290667700547057780428387852046907012953172070210239,2967429077461865220762482914508515754777281,233962301564954213651421278145123621572,3268310416200443119517873314579,81210161378830057606573048541094674789279586725233276765594598194264400631391634590140822594210863896,81210161378830057606573048541094674789279586725233276765594598190276716644036886971429401413369830202,26611551483380846044780974320130961,81210161378830057606573048541094674789279586725233276765594598188944892460198950135542483543562230735,197410560565628334866672785679809551316,81210161378830057606573048541094674789279586725233276765594598188947164129698312671798811197068909531,12358933099671671142337433285972583403704229270482453699560,5003646035773606323530519834091489752548446871083868548796976752566085100400929926757982272964458298651745077203359079423]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1447440509529701536869597247909571699099678170296120417732428040368197293715244198170852119950008912395522262914796504195436540822286125933783393154930393652783935089822284272472453305755988203749718349061073826303175309983133796103437779904773448158629461601674256725911775225777041445970261983483447577877816246726670513827009434026625496481214593594422987860397191984522926164944040044078248254764780714192631221462315565348580586976219962023607680813434374957419317420172863490209204223460911336642532729609712118193872270707077575388838596962719226103583007760485713875536089938710001530358567548148517872776382511523639399830891360345145159866927792653576805341866090405959976164339795421518290032109148105909660869069507343145554152372944185557817281434688966908071430795310501631552541331016204287394945981800428336791480140066027703545628553935065358153487107727980235321534331364974009901838641372947696925069031431907856358131799765726728647813351377062425964410296877965861875771611369352203927716430749892185451241361798822358904535946088605207526990583647926921324598867684224928102019711406736867480242904152942291032006960334945940486538914141631594221859591918681396192957578989622033704629660394317635343497530536235718374488574064747504711886346033773217657779435996417666781852703457265946444172174424868068112106707331573665360949065545151128312425190267376564832417387479533765008730019870577810081864216218335789745522048428923455706748994806243862352168865349502698419396509122407670787127746257753827683880307903781720857276982331206270731626920076694895796605856028008431761907411874935627396291456342785903492444174146177159034118254517086286407880449856349535991540773473544928679096815888685175013365467273029358000635483123624118363716017331035239560886911098172644124831386823152460923401461203463186748874741682693024325703608454637823508784504300080552410232114210519466240898986628725069837279928987491356333131075283307126945223033274725281039202298346438038519447250258071619990595591133895329444481651414900050720855448557364249125227440014102813780251054686472148853826280893507257640669986558921149820098880831030964003248962559989946153714749063088252889048248992183508867500996357571671934029404025998196811842566774718575883699861210388547979205812285681212657714646977614913893804889117651468933984092443442070682241246258880543299742853921061404862343945211280437968375681611423854254726116910800838686757851309495369558104225498468909159815983470646237521639812133130646163755035753673818214262069311634998046168562166798574841250640243356408020972381603228749088937726773474149055146952088100535059796372423486053534041237115943102098956933712239799341896887902003846285386517184929108896104084615773619943649223056079443557638210597385356291062266098594322189851658874968455596803288724734127663490300269074)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [200727545178449031542200016520740281456,43242859934308968200162970861476978,40242766921589124326005875112582260,2744207168399913752238682650976444156222581,1377628530141712181674316755132976568474742,70273907754914997984710537405506567962513739570770208835881869044917701051380608691721288162409028729,24989711405599531839307121832533115,3111206186319429879453691649406229826760841827609399278245545643471257481719293683199619037461173175513714957059668631497750570179711,186104252075636417623895104729473358976,3248480405686282557185776163969,4660951429520617016234467905614038197569526730659038280936396744222264497385553295827290250140035399247043714,568963797548903444364559070509526147164248868488652133903368743191192402486967978586200396638834821012611,4660951429520617016234467905614038197569526730658033895559006787598330597925859718998902433959293421940219012,568963797548903444364559070509526147164248868488529528266480276139369907764405230199430735932263516707973,3046560694211244281532255746369225512481093173782755188576896117557922788853391648107262470672441378264679123633404222598,3046560694211244281532255746369225512481093173782755188576896117557922788853659306056952301591367927106521556338593602695,568963797548903444364559070509526147164248868488529528266481078977090078454594611646497782369414260300936,568963797548903444364559070509526147164248868488652133903368743185753202015063267636410126295060355062921,568963797548903444364559070509526147164248868488529528266480276139369907764405230199430735932265932627082,69453588567981377485908089661807391011260848204181168689376067283416489821311454872481054198119636107,568963797548903444364559070509526147164248868488529528266480276106701470987431281531075727817601502518412,4660951429520617016234467905614038197569526730658033895559012999024923413761714302789684720745274751617965197,568963797548903444364559070509526147164248868488529528266480186909165194735693537844245197027462155967630,568963797548903444364559070509526147164248868488529528266480276139368578211811656208766649308510412709007,568963797548903444364559070509526147164248868488529528266480320713636385919432387058554832917630386543760,568963797548903444364559070509526147164248868488529528266480276112145988858166296946489721536509525466257,568963797548903444364559070509526147164248868488652133903368743185749214168777012306028882636740409531538,69453588567981377485908089661807391011260848204181168689376067282087261825526538999577247140523646099,19536009023158488156129296051825780808345035125266912075140051796884869553284070737156742661789459167877223505455699815509470848877698196,568963797548903444364559070509526147164248868488529528266480320708191868048677564602512273114324246043797,45397291991282169245664115941065930016057091560702848264230714934655210353896550647984796489801798024351419833494,568963797548903444364559070509526147164248868488652133903368743191194396653509920179379328259178035780759,3046560694211244281532255746369225512481093173782755188567022085828618159720477807080299777523056991928315155446541425816,568963797548903444364559070509526147164248868488652133903368743283754523688293545113862013235409599962265,4660951429520617016234467905614038197569526730658837413680864370437821752124010650501974974765812550142631066,568963797548903444364559070509526147164248868488652133903368743174860178427306981475200895198923826764956,568963797548903444364559070509526147164248868488652133903368743283755852916289330029734917042469880306845,1916619174420104952083103929555010114067614,26936109651122743585088175274859679,40242806545342526425341584798555296,679751948998392187650485346576270644753233382290409965279363771975383618291540263230019221397255026478309289165429923,27436929818985626900963741063152436441335177484680076798032798697618087063243150582776758265148362375353894368442398036565160,1030865047275789561032106886012286645150482572982728177553678920281382755284792565711870467273,69453588567981377486056334295624169736538284734064578616290076693769894729687743032018302169272917194,334986226631124633057204518359857372371,568963797548903444364559070509526147164248868488652133903368743283754523769423183528468694931198605106388,186104251956814728986173395150039129304,4660951429520617016234467905614038197569526730659038379022104978790520326315032944009710320464960101325839577,8478221260740521350192304423493134912422260895017511366636568671775541411714363836662714523032839,233962301564954217783582022648610594056,194748527886597060954438363504550474099199276326166,74556796699004270321168920005789634067345088303873668662070313004634669784971366601561462642882374103973310340375,568963797548927890291341055514109048205890141750019157999588888527173721256168575229577454092417419549976,225985959668106341627312955155345448218,3046560694211244308410014540268624505806247285215100861522574037907152430814846535905492916803909611089866231562253737243,28502225811452361162832354720013255848373518441756,575683852328296263029077738898548800677762006205693135364426658816491904933514076634439449112372972723485,11683430591026969020501050007919903,1034939616673089504012923779061547747239397501932121349025090406900347801198926196304517373216,206045106109543777319896060175864536514,69453588567981377485908089661807566257497006455254464135946504861614234675967478845603315698578333129,289791906470760074139114065559625014731,882097312294146004222906860391125078882490612810286208560245710284,69453588567981377485982212882513389305983051801972347990761211036602494096889855009944698736957562340,4660955911744632061679268842867074204302723072722358279031507165513327759708576640526217122434575909450259964,6972925683207821958152668193931540473081897250698265200994951800048598814701257468265682422446611690317520383]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 72065040249832233408380477796631507581246269337546101028786513938480188699570884529720016416992596171287260063130896783417540256509538259016311997399787745248732048570577932186344894381801003622599409518576697946841829262219927632749429375793476050552062376655310425036227416749682775144529948088229222715334090214536115981595334125360185744879511583956761411059323083983154040555288218336391378546776667424678219267950394567902945106966763748473835617721981969025848227366683184569480811451007145051381596553152919900111864300252353336784411081919872026618039833128583204046641489206961773692847865121358842448789932800361693648371998949381218895787758105160805136893361472770897273693432690211831028424253063022442514250429230239708635310392715458513762262514109217890136088354726427237688428910966825795829900058784944039482700859844649139173286729304197501762750265937842690215387492022579765186330278118290009438925694053120471598679608210326588471419565380575071775904138041709348412215345359522764315926430839035380946858308822281643766184204696420246927584493016297709646817167522784694699886262227634957719663834135941240666503505047311665013617304439225819691518649775301326019895152738695500572738397497962444304568331098278462216398284096105602250649175932243832183978180278976070680516808097854809628271372142947755456362861472008115106363244748422741026109944028978107057404102755706722245968042576938836855367827273313084928513817419190352354368438951514703187799551983798670989932039711137604166823367819680960697215070513960412370950706335094528505168767931585991652321467509168724748132486034003895627368813015628278973061191316160253309672675503979559645758602056702240395763585885709244977656398399170852712912068911448559575853556019593530076313577165042748021271360764059143261555222828804302450114835778286723667023883999992406704303693941434825433769898601337541598564898597169903932374997474385403038734340781044335100073900076713955029139645931056560168850637991708251672318893162207254508616956481573084378586472899734142735897641136714536597531701635122146266575504980901401890421098576740566540533597077610614301855543121692268770825950134034016487758204393990363777303751134943247642231359202790977449022279923699794787081658176734782559115261878228917122393993013108029692872717581244586523650260490138693138870541855734457671994984847203866347091306013080875810739182093597717026426662661256013875358116039726029286353618717248984889183964756922974246984180712568689846153883724716815320894435353631983054485547889643706874852501958555624486318210336794726370959800586062737270898935317264393618895415814560506339131394343355468884994873575214122467469543744878946786733724024583562943224159501020722909938293075949454597749986399389986228406106546896696478337951860436293023961855642168021583445815467864505449209725229939653746748106485034140427998290700332992179938470299520712777591855939652933190757718392092122648876352542268599527101330099086347331246936782635174757092135104379523371135033434337)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8478221260739914243885264851294868927917115045807429704095032329549479020395756807888073912327769,980516218044207988565208047194,40242836246231619959596417774165595,625545030881890912175553662758258033403033032172034445676252222207505936242598773946894143515965042242108369437564508,8238815992433885760925234632005094005737664452121775842331311147591202983315818924039476517479785087459499619,2444758685671766994305384023985610399948396,568963797548903444364559070509526147164248868488652133903368743191192402486918453730778789723099772329582,568963797815975165607594656394118214486080890347869893889703813937528925157155889672583335432507879431791,1595389806252153703421801825166832420255186735115378296,4660951429520617016234467905614038197569526730659038280936396744222302609010648411217383355055225425239318141,20027925820055621196173047659278652366838144647,60127351070439651250986955153118726840687958012127916760434828768766585792859074259100979088306012979882144931466,1034939118742665312974275494542830679677382207740164758800663126165707888231903907212899229323,5159836853800137316764074811020,5278669425574825219746456313485,492563259969041623048085136615841369234438762201619127619346042982346066737829538132758988464815520124138713440689806,492563259969041623048085136615841369234438762201646094148031422906964902372793287992834645540181523230939270445375119,492563259969041623048085006244046124871806230854881764022940464976209470587528310835320312314333449854024790204063376,492563259969041623048085132554202618988860561532057731052874176756318873011458655657493771812732815993443278158667409,492563259969041623048085189594691279717739651720566658760372124295378033095443612199707069638494649201071692212969106,60127351070439651250986954655917003580207129275209770560398223271833255476417587149082492123513914150887855595155,3307908781126934531351048035988,36348613544294680100126970463428246,168167545183314474859102527391757246103,28559851264043978941092154455793304,40891843652655542505694842486267545,45191714445102168068593947825807002,45191318283739038639238790670098075,5659071313056983831223206355997825973942464311967459063730948324789648281587223547850973959480081419732119149575271456412,610791223395184869629294092684673850144950568302341948070303001209029374954050563308313004283985807196892922546069149,371894615992583530460480437789212098691539694065277732979372813211501240155641256468104760112086790967649843816799904,4460688102808745235149596245723932246663077537,2562385146628488820036412365571356885761668012656889221452391292321646364685038396073967486453601815097959841000484609698,2967430407258006159068145383198879702982307,3479275611749555806009808925782865945187950244,41657524977319447509379147341180510025884494831269,204621648525601571581005268208812286973050129784486,2384766726459776386246251959451389258831181045564808602922368058066814395849308865935921707995013931967828492560316769419759473237673,3349234597044143908809050422748100151530173032797860937259863122267832893462298655123451222827216167474634380920966192810,10128658852556851197155546042819700840111104605260412492316019517904278664707364162832612477350919250454355630,28559851264043978941089954895535791,22124517204281469781004442167215627727972867760,566288350998260233578997824551878238838449,21294430418506025786934206514259845258726553107556761010806450,34014232583082358616608751840467900200392389016911309017167114818950373043,360820050377088544350607714874948485082043269896525920002357904070599267688351867308733774924427893214268785943362465266850176692,107677893947568586117052800674760805224943636349761905347370677,41216391921714895419078755432701622,492563259969041623048085136615841369234438762201619125973841485661140024582860355575408483482079654490558850092080824,298447060042296469921267352252467257017,1921986594145951935965295767297415696195262,1922051727291469430962465861900058052632353,4639083176026268435962964526531163690268466988,37104328633499331160053688054446530723819469253926199270375478332544446319236139896500063590326802110956177788219728737705943,552897581957270670709019309355426800770624122279788612670769011805354798322707269242386736818590883435633034123124715,8238815992433885773150433761504626958972247341783484714616931639809885517287887518890216454333836369407877109,81849756760440198737547447739416320406693246771190,938648041418927901776101332574752921367214438221102074487543783828718309948021862684330240181686821969045615879831101510983970870049809902755387437584850943]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4769606858369859093089964215646621448784553145262222075550704634855758788379049887455000383691380188967053668800935210053131658476929463335633099380185315637617911684910323201329303870819197306915344359907214169246256691692464241712640320393778599991470848286992256975722724801439982267341176284087294647168392349277043177087410606662374613411879466486114327899681423380768809148982030989411583204197543520592143801586713977362437770261320816174658491489067138752144594675095958492211891725299307631718248527499494349400130440493137447414207854036527989495648069095929939034386187757227108460823347013813315314358969363710636805694659094204642464429073889210774175569581899793073839183204875861588367360260719971933766128275335254381930783595559272730217810101795675292563620652893115280878103574613839136559465602481240462642613645473773616471181608370024088896015342704132019901668847046955762747147168520539283120040036366169246807065700058047509659610181744308388305826302961785559124682120306641128393555914381972039412672616276875097168889735219965175642679139208471372955337843844254418842306577522434693105887988092956478352286740054084756915852280414114413659715462451644785325874465795946214195072619124352237140690655571490497355041924485200776408530498546609129358739818365883794035964317424522036311583846877608448336689774949643441751372003977852043201113102796779521105616490151711197154658649393342802819781130667229099237300002611171366214580738498330162515064224237650196251059320160221566509312960234524136878554776609975913054280400087356199997587003141943948521045834842012587442559106748476363485413446909132128739702144507301470477632417061637427334495057310625020360822857671363821636008480845912604614356959477631953323257889804378424582939377742643156827258778805158738508172658151373407490308578346044210410267218085167570375997650560162570736022255795506072057773871467490485661132428396329995174614714065273751189079731662344589937204623770894036153838264471872628927349316758276274783762528386459142606294161355019051694152769864527224465955855318755740710156500100871247690243228326524046345479502548708399811080752217461754063018645265701326764107711633503057228833162603360716609689762176655524576096634617500079126040226653006806733293631203290867123246064892198878760885604304468576732925451252996360887175662364083141395090548377448566094386582144072917875507869402850909788925639860332783322045884275019285320405561712106353046315125592998665708095736373601998666036497662050079608593643836174133018840169410238856701859842671439954169399052331428575885096072112440005088092905299470207894919407606033624992422319527770423361634025349321360839522626847969052144435255459630095856478670646357063860459560547561412843611469819274785418511418213956446492138655533686011488951732560902587112879346031756253510996139158079274099357699989707250894143809099236562419701390678058950765489762281755440196270275337538662087096029515467253122107254507838849981738234024732989814565711888481303105906946474776)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [552897581957270669341887355662085573730162818043270413962321298908815086117150903595858422388910179605169748301685110,552897581957270669341887355662085573730162818043337820411810947437898373036379107928560003325877565734861228319285750,36429713539848189993225188093338105,267094210861477425427076760654217435522874318255764635550472779635648369496382608844628479]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4979543534793228950851171932045276055777990434869101452392179106375521445037483795247113053204021275115591351949635037476420318188967038482182469322522676267898271828042601747505413912759300100849288449465644986555623638268382494876229753132952563138972144038413796398102135874285691261092993956606145294310237838454367226336720634687623746265501617308981268320911079735806708122573730326022388830409788748457589582386943144557223088726838415753227105368274018078467317937970334348392127356181308705988098994267055458682282957943328077099460692528151863351778583157742128704293354541452231347952711537016256018369500579267044672441034955239772174614573602323527074005637212688776784728620943633734471523975893149729230693066779788368930864926436770220763037814331077820903137769243043243319837002709352427569469923679161726462898241824602981723714716962032575389327841535329181837517679395384857173924963816507018609540612662523202433932816037219043163897335733169430805850214726294228456493965314263564246677112185717393291947151476098332023885478760098943515131729031765231221760558998619060917054797259110606302822987046002617809105152532675693666678719771038553028247410541738617970222001278793019835335863616481272668729233968144097004202751352192336612439554167054500290120165203391775102734744754446966935825064349664726243446605636836292729072584206967118634879552914532459047873898844314151150256418529913130020500946626011565725853407557008090154863224693208633159395573555678977392314429527108356226778521057664494829984868102683379430622419418858073183133287895755727918350038973723732551405332621781684470334731198749198115148852800029187600621508157166376941653899876339261681175798935347296899740173922483912187810391409416690814716626939066012223156976840968252046824403252171057976199763890378087192764121643890548127383912732712324785561429170368224805072697453013441794886082836225352686257219675876503863165442387610730291637521637477250793814522057263526038975900636798068295610327598916645773593231326608101477362484626088879559568485552605655403926106599353680941048411526992739927606245818602119398072539026096976286697435411635446279321868253617484950765620227140938524511377668179888879023405625711965126481733686813866897278498517764169818411852096892797678486159490143100708536493408869084267800724070348457651881746904157991713816697455694081369402807806539670733056975978850598447538551935832437666969661726415235639668558998612520434049278591449188979522075618692597421562455532768667731007058015603353536217912117928007918051579698670870282118808379914774249472649355427623408042091910475187709990502694192173519519847328620046614234018157430210460698214827684914031119096898971516960725)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20991059121181031443955073126313659053696251586809293641806146740308920923292661162250039228039680409123056365146902431376186,318191525731938025064874554331383033210213090755157473061865765047237539541066193631688699799067748211679830494354166791712908095,186104252075632792027172003345042940738,4660951429520617016234467905614038197569526730659038280936396744980533396925024909758667346020860409900278607,568963797815975165607594656423066236795409939203762640141875790900846421323566030682447731434486161843024,117296256449423823698061612371582273366576485770074,47375869029324551103323,70273907754918977420541716171930456419800903148000134011051750962848479508983362390731159444043965276,379773847114242551728543363033426269869699147385304163203698360636493997748117382485877806318502109163131638553117356585037964125,26936278010966315509361283783238494,5890277889970089760275406579432366389145139003258216824437625443663905828869045126212424397841541508349666146,388071239078751689385288550,5890273409660052545260952618206268790112743141052634455286394619866358806100054638637078511668031748527203176,1034939118742665312974275494542830679677382207740164758800663126165707888231903907212899230576,26936109651120529921753928060543858,8386827364322297236475642996546955248066702032110683792243,38483182627596004222757494514170454568473373200265285753907843241343607515604592838139545623181538914971861230452,38483182627596004222757494514291901024249663056540342054770617493773149983840117035676816177466194387389154173813,38483182627596004222757494514291901017012326020143780557256475397113168380161425962202177999931726458558374585206,568964344695389652982585849031378952691535968952281961168482049670402449938700956296318849470750804517751,38483182627598191940741679266975777817326939819128438850744188596556896226628618443327900246540935067504778257272,38483182627596004222757494513866890321981969468224598505337546744102423619165640234955654358303705601087656534905,38182514110632894597074259930039185768834191790272889245839999499606680438752639705088246878359420787597384983418,38483182632078228237778483441071762912903631943971572667733816624101487574671790399742188782172922381327549965179,38483182632078228237778483441071807377065899073390615318992059960258103230345902005718779933885181419969331700604,38483182627598191940741679266975762996844143139821957410404755804885065288174252996536020102528444429686005670781,38182550829014213366999732864019587672725662965751300446334354327896535265413630210882497646442898674013316424574,568963797815958862357076315836406382750167366267713561778095759372413340857798568017035382584884024419199,568964344695389652982585849030474326994369436175535312848101675390298778183500639389760587095688983192448,4660951429520617016244416070392464554160889744152966922643146138336671584223742046093062209392795550612562817,38483182627596004222757494514170387869514549356050637772872796059243917413767481581038855538474055324104791270274,74556796699004270321144473087275194405631115066518702099580141087714557173599710017794391783508682621049492317060,14318456040668753723378502089925511790408246151,679722789401933321092136957481394060329396923019088267319344322002206202207523001511857481317609644504786831600100233,9119669524692351973297590304853247773304013158906609393704006372711417859213301486968214272734263342746674117,612010661857523690416159619289151526715972959772577181254649763779613100323036369432857506664754899743961960811701238,2328149768609712938694330747546394906697462840642184745373567958983235784742555825016146015522014718788370605025298860258867199135222249364136100549179770875926009487878231257251947519]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 137968605962383241748838826849079585052779225678792437983446924374968581946848724465547881760759043343323785941488387622666572834081526006614022899252784446524592277482190045143173120991759633114942316363418381242614303434111423880413134710102702902664921443934570742165368185522180051375350198682142097250945589236468492773349914344823414724102660445350897598648269853697419146765716942079891649727315982502544252491441952148106954764892139366442731433175314171303432771072321461849792392144632039034948838918496062087072682229102725699183465742182512063552175311223524828416739768667485064220863227372194139213034772521277701899838170960160171918360528362970022919378023178040368276519804744874828732785270365722664739039070709899649802776547091004335796267059857658757879711767151937178280617872195687676555589187635702478108435496617547954544841461625482904628703539548796406376990426596418454453166732595664562192511231131343779604730051687505594676237574360908201863390761118397088080250950767865205094835467998438047082583379485550021752444592539781054939821394316201291421157282404878357446043768555220193625948135578549652050900740311318700991389730136288714292498226167807439508744240738739188348260276430279959045249104505953793727580420017901208331581908635673378399080106154111437490107374467741990471803412950681436625098770944440351584144279422314462535617154233693282432312737009933643671120702302043161117642402750046168641131875094652834724883395679591067625470758633283804816403702352379871537257111650149911794287027475690322697654492538136605508875367869249505740004099224216197692940987506752059456215856773865887175866252654561827754505173602579729476863265548578340326669009828463645522853705620086544266211766419085622237875261476050216283745471610111904420175891561369789089266237649814450458953273249174198267140452934306707528557705366953713658009750067918948497062799470313882204253104658797017646970476507068826066422298285848070914742373253337756636764634260790956255729937652573256794423008673376109772624964397639682863221195940563222596376698047735550124094053731570289421043459764629891091826731434856486684025901427816708998855967289800688055774746826767489556911032334386201783602361685601787439625161660629795349072223370455426436866991897085373112143282005039578602221655282732533396400688871069798428689606728762867801292762560245732127876746329487540490015626274983187709090121701909797360519185316549899731761630160081345475236470160655120910241116217594998284026522733488282962724379520917390354685367399147518885481180496002862011218056767225934322105653532124202947571830824348662576633632857919219749538474626193989346940897532016787469843389961980673286436417160738556772271685654513903943842632345412988184524937341847801281755949600621789298424154746930891912650762355845515252989839930067261690736071526595753291409557713012159194312361960548760434724742897995633)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [186104251956814728986173456724032464023,9101171472046152681887956701204631575579475329357904858145813664603470355084835266824426315304849492957832344,1677031139574338358888814361102244433765529,233962301555048275485264795305352406175,43567457720965612307584063237170338,6154882267793087304795819855267403973942297362077329826984,2562385146628598930376450988341396180068188605816068852067311133710096892853849679133129502971837350504567103506090140988,80118145535010519686782196585583478716036852635091265463462668633905605340091297597627006151892693770944546710845,568963797815975166603091069125020293808243081951481863056706570396604612355233433946024511729331117073726,568963797682467827718632438300084284067730245672556655368838352070836280106469739286094247709248015410495,6154882267793087304795819855227783848056067120134684419394,568963797548903444367473503687100000832809902012974068253369363290477944338622849563110930614132525868356,568963797548903444365773453496285194720721312643817109953581670934437500481871320649868118478972099077445,8478221260739914243926879621107930395367016182089205435271009463596160340227672987678957897884998,568963797815975165607716095470862361095883787442781363265803366237264625153836050506053428597312412820807,8478221261735410656623405923937764341454255515081753969086145624096625842051900193723431925163336,9321347339181299708061551873923422065904703495527541263212211060501370078438436516509960884187341880079525194,77713237930250114461423368454471197600004153705009148929087989861299097281066591481627220883814198798338733745483,79516918633820418380442489552805408437028677902570738589791189327435833812354610766207341714573701162267259807052,1408686131779367974343352916382396973934070739870158257490181807667054569593370288891876961117884801700486840471504906441067845494093,9853439018090896117324451125288275023809207442335424237104948133836279798757878190761414212509019227272881486,9706655106667531540581358587988941459598227283028654245185742448115516734688215163044933025109971183333385551,9633263150955849252209812319339274677492737203375269249226139605255135202653383649186692431410447161363637584,9486479239532484675466719782039941113281757044068499257306933919534372138583720621470211244011399117424141649,9559871195244166963838266050689607895387247123721884253266536762394753670618552135328451837710923139393889618,6154882267793087304795155646937515471274164674785339581779,38182514110632894596992761082790200914489562977555550789232674977045788553946921281338642220217473003967039513940,74556796699004270321144473087275186994937403878282194991037100531688454564320691416798293258223306114609195361621,38483182627596004222757494514291789842130659231127527886307486607926744990430040696344175878195037581239910507863,1191613656427159821394045201352074163351726665377037727749538335993860837770071290535349335942542695441752,38182514110632894596992761082790200914489562977555550789232674977045788553946921281338642220217473003967039513945,8478221260739914243897931598798601346511123435837033458307691967429750199217808591676979615475034,625545331550389954319838836947805818157909286080243006663374001273616041130512747129103999993563638815217197267395931,38182514128554680323515753916722154717952599798300462003177027544430810510844816962651176785276960181977482372444,24941062413524790759597899390216480156187476521718037521315529581252607975904893729978703019815295141693939848925930678938058683473569117,2562385146628543877435922012489460333703155711279879186080330751914605119921835676810753748578099219389523283797440832862,2562385146628543877435922012489460333703155711279879186080328742776156185983994767971318582397741888995778571812535903583,79967838809712994360197269827388961146284808951961137009303260869162768930306071563588493958811221752606298842464,6154882267793087304795819774098145433449385424345679275361,9761699073451293256860018289476191546177344842768693065724218048461784227530586822719561960421740353358505314,74556796699002082770026141295843383046972683663859362173157942573902888781438387294093319352553304591774993458531,568963797548903444364559070509526147164248868488529528266480722165166901964624347075005419995630164616548,69453588567981377485908089661807391011261250012299909884159677008610233037600535525968335799484261733,751328401830172733035015162147659629454961782871532902,568963797548903444365773446085591483532484805535274069397555568325158481880875222124582741972531802121575,9101171472046419716934094388933787555644764529221527362897895558039501082517646779060347930050029080704820584,8478221260740399933386540315426202446053084425085846216209127913055463173438755155144889197503849,312791155594304672538564698790217325891498499912135070419487291112273025454662390253172350500902631992499423554938220,2562385146628543877435922012489460333703155711279879186080328742776132239279354885247712511309806713763105629466278339949,171958756320715009588879959050761494967879692999156557615306854201551630934172768935503234054988856300551202591730997163645314414,1708136490334742668509892145867429044534927082188812375802792560799698093756343657262806345994409058140947234377227399054395313333615,9835091029162975545231564558125858328282834922422078061683820891322089524352176084297743902074936116725785968,2562385146628543877435922012489460333703155711280210510359708249390768945839580603488060678701232446246895521180476876145,6154882267792775039915867796069952531330505689553906705778,69453588567981377485908089661807391011260848204166202180966885034579898302913886035173442845562479987,50420795537759875074659357412547922708125118362645978904012149,44045416305796941449048793319695859988901165158206516666192485524554296207442887539155029739096940675221085463407107428689270,6154882267793087304795155160139873102579863474266578691447,751328401830210852635315983070525516879432240286934392,751328401830210852635965059795550404924011236624180601,620619780107341602273718397342121511455413572586752941784821881399719195551111526875468289693304370617335711623390586,312791155594304672538564698790217325891498499912094627204660972628113613170691513013520182279917847317776072811062651,625545331550389954319838836947805818165324502919917075834366277555773969104522544506480997676621715503598946670978428,38182514128554680323515753917086382891403104191064231909640684591638498747138760949585106835194757557692131288445,91052789640353611266249290468622284180361231863689265298324870287728632454818042940686545923237586302,20991059121181031443955073126313659053696251586804770292221773357166393175351818245864642695011237783365395643789508287243647,3061200655156321280780366949498526476827462270553290267048538696427970285605767887319440481397472630932564257087455666295564742534528,573444107586085859280191280155294230883045121693071103911111628522906130140849305227745344704391587931523,40242836246231324289216501672093064,91714892801539410722084470584203415048087308248530,573444107586085859280191280154390488852055438844827423883542176338437676290575737758505526951653438236118,6154882267793087304795819774098112792452255829357962175959,568963797815958862357076315828263867876896528748349776580586421326594781940405839302018239279053519562200,6154882267793087304795819855287211014570863446475715880411,44706472274587941911929087383794390096876232010997980980786440027217889147109531808747747489448251026578138563659501024683485,6154882267792775039912544726040870115762015929960560338399,42593822826992114746585663704049122,82973973315665688609879999692552963640733208444025930564085475243446129666469120462665050319671437275969209083363,4660951429520617016251875311698939870484760074928070328179897542034749925098106430284729655934182264609547749,38182514110632894597135364046196670942021320828010798677755353893380229078155350156317354120077720856420566541798,4660951429520617016251875493920487534892347994722054107656539548236818973153411972570549052244083834999645671,4660951429520617016251875493920487534892347994722054107656539548236818973153411972570549052244083833389032936,291097155236843445775563926600040602188689333467010994812043149230900882377609606087468557998602857622569135543106364408804255209,38182514110632894597188342896107154242910839748575411018456742306510951728479557028741452433203690988842334135786,4660951429520617016251378109975679389656023156781870291574400608704433483610996411797764863835353270320211435,74556796699004270321124101234509852910805803708017434390079038949781388094102985668518299915690783301616904807916,312791155594304672539732890037761764712542091818069181034590351627305457209636531457412699441689659962631552829072877,94535326036262944451086402540604910361842913371018557485039251670189219397351079906645637067848691430444287929282700773225777212598691931636,2991152096371856379651057460727,70273907754914997984710549165640631127439837277195379528331386505295155254267334676270807801791620603,4660951431708335000429169968489196459220167715332453027602117027730879795698609659609634514018629533254657535]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4625769298568993371491002334659271642049413224022899586066934349473590246110704550126833688133156735338110230808636844804273643434990150371467110175584661010470047222955888096722520904569286795079267875736000352508794109255767713415519276640962487545464730006638873533307772491466804003060261494780057651047420507775188891740171204083397963920640019898347669069316662978778592490625216307164391509817386238946731328077829229075018364857351511860778791230894325030017285510133995367891484375885421144120088816890608150544577261656248924876244530974770392545035922999689612389704535969513720303168289621726987914249805803967267430281804191394568581129411200232049592636385936188755044422747016444895856120219804455608492880011954491662008617792294507271531213354973266607650547554903404737414505811007680765725048717278040808773545304168542722437703870318165416774383034912956213536353976369160922746217395485583359482356020523768465218495241086901768127808769891931876833160726525490462614754625233026243477134665669009913165128958706960617466555317080665919961721307217931047011942383755542366543891329161828263850526890863078753616222301732379866017285591877349768430294314156174847833439104300270003088266931843490867878126673489885602628981217337130397116601797483408360494595438929728260079330465809079866278080476551672232679464898289039785993491211773925875011161847134552682957963455295286451599600115256387520761043304202834966433895390936881594642487114441862292545522918202333666455931284074445097457767886872226727401986266843079733470382328781592127205788250705115974675981337283943133555200968782826908423049213237250838271815518946031059544969756365639195346550524940534915409582785477700377895602770218597726077907745437548079583860036159542233003350867298010149666077073632478716886895215060565008104946650606286835049247881426165733550974100391886378868687808868669767196980068106935549162946074298242417313221258063225903485867838038767348656450688540427629827426433057632538838456524205577075898314572349871541763805405927000231734189767491237766349544155643014823613824305286436686724768293582046836795152499251423620190736674290156474450384453578067696525842989425466371996530257688446799297455907952609061138233500481589320860740814600205954308619920474884920747253060296431058445063127289795819527880508639067317797717839803854573398901444432547686767631075613298122212918180838902600705057448213565294020048093320147184933918335431983960505817889378153191258280789878255046772310320461828930888915552077848463484252909131541212873247998921394771591804315265366525239151388713735963573837020686861024675877704147169143199399783186288188423827808935602425118815140973371454401401432814359534197471991249888681341378156578836575681564877628613450511855588815299387050391663116613481033353830623815258855514170905902686748282847085636421067324772988701306339118375743590519221758128231982893194551307987256696529875496842624204185848379429511746267098659911542351119773470917814502208598174303174575008167753566593251315319425755434997644394618892468458495114111811727843443755700653682179374398303270008872277804008764031475079629268552316301928906818620973358310991888189154042244947370692630525382829736294531581482268856550545586136924819360)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8478221260739914243915119487044765469269309750930008153505774375415154987383142715446989926016549,204451227295567979760125862496310848702423984370715283495501275095322652584245764256663415333362863436530233954133440679894951468,6154882267792775039915867796069952532511205401062300788389,4697654129345215359223326967076634502213215238171934816767871681351008161841304734839199577147055019944683175,4660951429520617016234467905614038197569526730658837413680864371196090651663482264433352070646637561064302296,232139436981257224588142298,4660951431708335000429168450712428164468636930938861409834051185540162606085235091222219225428463062911919836,788460423154342001093640224476264316355239015929744633424554799166330896385522295535123199338415594251998,15577653234929713199536579652265698,573444107586085864751232799885778800367280932997194676570235774693758236292148757321278108967791323358947,4697654129345215404044088389609939079508913401212289473800279885250514349619434272037827472980187545180677860,4697654129345215404044088693174200044923800106423965990469903212422892447320120660999597283011502418526578405,4697654129345482414642313098722285563712073883413079285645361255412513695943416297474679176887497857091872486,4660951431708335037097310605103837830254333655781406267711936143544713612083593722049974123227626378855818983,4697654129345215404044088693174200046801075112750999340652156806962243370386822301429942426015709007399986920,4660951431708335045249930601865138426343928655110812914148570654746578040623916724826027052692067425118693097,4660951431708335000429170029138313792136875471728414346794349462944800864855239206638910964685592571160930026,573444107586085860275020107930397360981371097922244433840111658254610824821390844533264204271653251819243,2562385146628709016069452782949949506627033356325630099429444091433728135747890914451530432496555998296930054380938438380,4660951431708335037097310605155725351213510170345262661780722585187554772275721752811012695974252567863600877,4697654129345215404044088389609932749006308241809885597444290817169904546983849510249826708147768701304809198,4660951431708335020801022794472397923737045736489015304855931370011271082560987486632253497208405563451483887,568963797815958862357076375106574563994652201787863907143043352191110198539060638514311309050356456072944,4660951429520783902469231362668449959016831313656197425697973584445488200256864781658347827206882729249580785,4660951431708335045247941308919470331421471327962686338068404316226491733236172249801638156276394927566464754,568963797548923816219388645950594498705452338165359155061149916160382765727548402592696563870768709084915,4660951431708335020801022794479808617448233972996123847896487396113880361579588482730778782584912003748439796,4697654129345215395891468392893086362423898823335552645937214683927263729099123640148608207052034027915683574,4660951429520617016234467905614038197569526730658033895562007615389132695953421488605740402339662606056400632,4697654129345215404044088389609925509791929434113954874098967585547875152211701564761323671996970295116277497,568963797815958862357076367703119846127147271108292039499791770896910186979994338507447490393446579021570,1088960072584519207802452800224665694021380,8478221260739914243903360567931602039047168090920408015381170933519109514273031258350836957423366,312791155741119943670998372163173835592183376074113098491190207463742248482742330134214465199785098657973546455770985,69453588567981377486108194675603589305211534221375292463870001099553848432377577976582361971117107060,38182514128554680323515757397316861511188223136591910405273765701225227331152595159410628074727393086846655375222,20991059131033637434112734790037530374044926899542763208732056078416834419373919074084383303099836515201033349809828345784314,52380593884679410916666955373869737294919329274163253500492915175027889953979932050519812987246250147606931348532543718204590691669194541289944712849407]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 145557455336810959955113883870738284414102267814897779325748188951359993347304439777011748106026996260635276711008541860470633596514366992971353443700611584654478256120818150393648697835821925924308118612400824737069129325385241989651200912122461551337276927649915505816581415851655952282168200518055557741981297291573795024820611377780899503916461268632829834277405968410320097954178201899603495185436035947993703755323020047637846495062909122482380043716325952442426157690405175041946428635419167320821681190685066509813146616636356024267109928184906226657109534662285119876229110787413616751906910755511399477944645525535048178608544136138555764030743893303605030333650076419791873631452566382269670035404694203383526034109021356482286820655403173574587502791996261194277940378498674364791969230526695319595575576229082195701135353355726804410557532881579917409859769534882097706779984918230206315397402608553830860400694348221160339824681463777209288417995777068973433987551382260449028352804422591337224737381077460604105264024743968204065618411306486147199569165619887130610366587711536239406962165692684103551669889250590809496545065594739240283286355567300651570523893093408028699311161848561298238006996276165412038365420866020200735631563749564800798813501445515622993289676062937542328510244571298571730543328072630399315601036917624257612148224607110635280008275536464112889205585300464949378340199641212003258038667835859859348563630239877664270118201895376589497096095900771738047163368421799821468370813599613682708789102878040280033110435710511218920735329351256670397131085904006070828181564626451885236948807027684892425711142912271132070097059428849589303810847086833318056887273957026391724601837981001845380101118722575562037499569476634826614610652145775986471015494673413814780629547225040752133430237241460042361011741382062134365500685009962841635169412800900701940032275051797113209344242861932118290395277253456426882996473454972324636438684981487058207950291942097429912359867935113728273101367860075672713461723026815290452800221453229042743539752234782546895299414793195052183297866199917859626581815197278019587565639113987488113194590134937678772882654730854775525430629089622421280529920499084616897846642020879326100874884436211706810031932194968231218392542258882615906054715911479157269978082590112057983676902369368180513572565033621397741847879635115285566896916573350473423900676891184243529477958365665001743804953456407434060622703667816190637691538068390534428698838882811080897627891314297834071194207971443704649955251176832061147852081699949443147338677046812644204464751092653070873171570080083266915654521301434529734672633481939182675754477348196111263068674931046481205345076520913299432750093059518113980527177773604754057716589192730302840297416632410995344909221894374509854439331429203786614254843273114966834440179305064938124050522047929014581948060466372650382067446630109026023020046)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4502724140571202201544401531322414626011786537791607594485907835857102,8925191253242001990347982154868946,751328401830210852635315983070526697579143748681017638,4660951431708335020801022794220415338097883591247648729755010595491244865338201721869379119137394082013358425,2562385147831254558394294698035151733947508398828387857396502986708259059189941874445035282991088883566376745048840710562,1034939118742665312974275494542828068304968598547074231221777412959160910681211285885683870126,69453588567981377486174890919004283456813378478348010711584021474310680686379727194802460385278536111,17363644250171410975505425225263537,4660951431708335037097310604911141699261752776624021978032586306573101823030866829549859617437824098347624882,568963797548903444365773497960447461850140355295075353289738286590111612087847911801580377517613880814003,379282492154407495312782782252420742293825180399838265141146665465029542302782996271191237269995418221434945205807541,408842113896990223243292287933117694278585575292707633942854385042460070002722003799249337616026012826173336065255864,5318293178828810115930768189882,312791155594304672538564698790217325891498499912162030366154711546123096584208768598238986764814933350112198981167547,94535326036262944450632426162283497572238317042427035681088835654542124596042726271192479289510770736940494778215001290764336771252692822464,1042709773810478980847289183305985428541495022893881518032521530526777313881246890472452117595208955844905445758421994785746952081145058797136324,568904646974555926521875833862793062737810569289715537763219081365179291868862323775282419792795651687216009359501766,4697654129345482414642313098722257519983935251790316739570922869453772995741825477441710203860894390568462793,4660951431708335037097310605155696402970102313738372389656919912650966375641593476015863349567874427099654604,568963797815958862357076167590867056796824915617784983863550513859015090988601913836548604407902407600589,4697654129345215395891468392655942352426737522725498537684295537077038132026384376761660037725944218409609679,4660951429520617016244415584665937853205983779956322648347297037304486212416672730382768048984563227855792592,4660951431434928659831291474357820150889887038071748408948554254979830299578194089256983792892400828336417279]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2508195028669691795569721421318657633944249296694991115022482832717036372551670793265837453782027812581516552683487083900020477458087129796405001468349776518626014706085392061028189072982620451257006240858601266271352623646983342292052402723889506483992482126424339334012619419553594970612244081686419439083596421477924582708479929337509853572305056432151334878043528157284551873913425875581193312658967756800956628706049403066481355056070685589711952568457110040215756183103773713312277494017122634912130996047639278398262556703749449432262376789503743013454379801742977802228787124274526965454819232646587478705286962619750149244435718484933216311677496866020327194486743395734866375094147050043075488206814087558954782752781425067612224147456846798259620391902484164952621597782084933041425836173636447032031450664633426172592015870380399954255102086653835517261675528626110282853265009305420867734539918559223471565037085877047531015120062212037492128086976394401113533581520383873257213552172827787715868282363729570244791085080594476652228629547560558727491827085957951202857209955562032063915022739824696551739025666403373601805273696410071115279811992650418539235137932904689291688760878630424881194906159206039588601764562232158574397010030114405177731478853369225266476955777676195422723620910490088897665615551172833543901187973489172817176845711767188909686629093854814383486692164195610895932584877365674074556201208768088405560309418042011203383553439152211068394930556468203278557666589531498439747634682209401693151570153687969130433060771431406803718791413181180024361703585517387032999346753173700165330510413881534748833898678505692460288471644468156336446894645052785527041407689018511918288603591027994797092290670163263391224974817790015706057563851183168930566855163170557956847578752149434295181010425548773804840541316252717717839726192737336140669919339692772410679681435325816548027658903089261230550080765265712247723597254502149208662849842359085575490208981057851742057117658231042374649900066715919110148449791578477260046792285351752806677153270683466297962470960103816192665453980697947604361211711886972453548272333348568388969464283816165571948672186756952881768072791156199688847479238387672660525245364191279712204363051441065608396024025019043991846525899530971543173526964991645780251328260674270436369946826880694287354343748156404669851378687874503156321737322765426507523005897749124809793361559613159390022164675908465395222482030148007759811994293308763709945248959981359273389018520012222652464548967252778440121185930433543930186559994824137065037423987462671375756639745489236661482042381729908709604827070750283756273513456532856282618784120477453544241613039141504295764723839818911421727876231338899228375162452190378571903483206195892740184380177069520947241840804989356011193787727390596780580822024445385305859751360085361866575517024034133468868974808906646690333856122766064870885927493644954719439106827584447107130590580)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [126335341643391761837680114079935066931758862127328397365939556275887238145174630102576083]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 468 s13 10752 (Replay.Compact.unpack 468 10752 7666802309346756464650051827889507500624398966962768957892725547404521871258167989149259945950953150470960074372419417821035385870535908423801225959369538100013241796722908770074973797447629502807034222790330898507285300907279906939638749960907913862406014091507635807746696436758144286452347713688276530640885216338857902162483678430260028782945359448989978188047293802001718073707074593234828602004311292102148032924454684322308923660187613020796370536832896165159668252874480695170126142135283078712641860038794272731654343375531325313216491400467001167880837024216623454029941343232732065824863407577097695001704819588873548412874170749685934039267269125206629075073977479023449732612002657847057467959115770547967009757890038411708437253948822354170375138203099286592992329483839643882417084812169593834982036781308153322154330445461878361687707860477172520922096109467021100626074980503925600804559499417915009398531740867187736942348430702238991288777708672785937472268884700041597318886339311219895414185693622720937836622837859654806066488891748278310611542647525038678548527556355977939739875959019214744663425671836173214568974418692687730292054649339051112697705471582039468607699575949497880147171414151812174675237066383691601631925300168879999749864699658036111333561861676588175356492399372033874115994239443388993339319536280495583387628694376022180942958596963354331994369852066595939818188198150728258299880326291909956538626516768380423275353596844661419839608076798426997464868596127129608010702133946491817094800958317671604450734580204379938063663293569068252192958408992575434222843653702410754979825748446603650007402537654996880838637230502106729299609933372495039902225330870413733578140518056066882298910264370671348753110010879325325076490419899762469998734249676365634224087911939551839419497996996848128314610541942635622682845365066752184286255809579555590747113262702692105493023117486021938018097800284034541421605757939250066539662130820669665309487950344991085327530612918160827619519857088731343290384858753053371333667027814186925321330882179800779303464154354457951335191721915558815439608209107100390763441806581010807781741728633526099666327808501492989737632830061734622373474122483253138387641199876094227130488857734123663560252102718662516756212275793004330412007175997830398453731314502109742771414528236032525712004205344047519213651854764713277745561461161755834796548254327289537606042456086730832601625263839814485252196780690374743080036286190795837502135370765400878008604860225683561781010043226034044143865836823391336579333300639673760901038969962924099838342653032694149064500)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32570059034764256735894276253370889638538997869626030542122709182738608685064 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 11219
  rw [show get s14 11219 = 32570059034764256735894276253370889638538997869626030542122709182738608685064 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32570059034764256735894276253370889638538997869626030542122709182738608685064)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b16 : f 16 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32570059034764256735894276253370889638538997869626030542122709182738608685064 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32570059034764256735894276253370889638538997869626030542122709182738608685064 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=33 ∨ z.val=41 ∨ z.val=45 ∨ z.val=77 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b16,b20,b22,b38,b48,b49,b60,b61,b63,b65,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have b16 : total t p u 16 = true := by
    have eq : total t p u 16 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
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
  exact block27 (total t p u) result b1 b9 b12 b13 b16 b20 b22 b38 b48 b49 b60 b61 b63 b65 b76 b77 b86 b112 b113 b120 b125 b127
