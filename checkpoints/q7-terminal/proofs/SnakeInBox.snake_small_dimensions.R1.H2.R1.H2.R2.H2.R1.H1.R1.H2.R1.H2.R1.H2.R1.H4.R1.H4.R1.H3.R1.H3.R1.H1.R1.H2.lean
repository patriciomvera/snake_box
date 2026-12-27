import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4342021) (leaf 8246941245443))) (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 648721082183211673325238550535) (leaf 4210951)))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 22541666164743) (leaf 13745036271621))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 22541666230281) (.fork (leaf 653673446877058986332691415044) (leaf 18143619719177)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4260111) (leaf 79715733970953))) (.fork (.fork (leaf 79717881487369) (leaf 79720028971017)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 4342037)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 84114854322197) (.fork (leaf 84114317418505) (leaf 85214231765019)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85216110813211) (leaf 85218258296859)) (.fork (leaf 85216110829595) (leaf 85218258542619))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 703197093815532109814848192524) (leaf 4325661))) (.fork (.fork (leaf 18144022454287) (leaf 18144022437905)) (.fork (leaf 53328528793617) (.fork (leaf 18143888220177) (leaf 53328528777233)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 713101823203226734181090525200) (leaf 713101823203226734181224742928)) (.fork (leaf 713101823203226734181224775704) (leaf 4227361))) (.fork (.fork (leaf 4260129) (leaf 4325665)) (.fork (leaf 4342049) (leaf 54428308889603)))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 30239724216359)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 30239724199943))) (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 57727112241161) (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872))))) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 58827831877675) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (leaf 4243755)))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4358443) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (.fork (leaf 95115071037477) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4227373)))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4358445) (leaf 25841409253391))) (.fork (.fork (leaf 61026049810471) (leaf 96214716899343)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 26941189365777)))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 4227381)))) (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577832769376733023948816406)) (.fork (leaf 4210999) (.fork (leaf 4325687) (leaf 31339772813353)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 31339772715033) (leaf 35737953542185))) (.fork (.fork (leaf 31339638497305) (leaf 34638576050203)) (.fork (leaf 32439015923739) (leaf 67623924949019)))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 33539064504365)) (.fork (leaf 68723570860077) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 34638576148527)) (.fork (leaf 34638307647519) (.fork (leaf 4399639) (leaf 54430456635395)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868))) (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4342085) (leaf 4391237)))) (.fork (.fork (.fork (leaf 47834057990151) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4391243) (leaf 822053845287203943693542785036)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 61028197556295) (leaf 61029271330891))) (.fork (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 62129856716879) (leaf 4211023)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 53331750412365)) (.fork (leaf 62127843434573) (leaf 44535523155985))) (.fork (.fork (leaf 62127843434513) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (leaf 4211031) (leaf 48934106603545)) (.fork (leaf 51133398212635) (leaf 67626206978075))) (.fork (.fork (leaf 52232909840411) (leaf 67626072629275)) (.fork (leaf 68725718605901) (.fork (leaf 53332555767885) (leaf 68725987057741)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718491165)) (.fork (leaf 4366867) (leaf 124801751228515))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4276579)))) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 55531981545509)) (.fork (leaf 61029942616163) (.fork (leaf 57731273482279) (leaf 62129454243881)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 891386950410702958152473182248)) (.fork (leaf 891386950410734484999266664520) (leaf 4260201))) (.fork (.fork (leaf 4276585) (leaf 4358505)) (.fork (leaf 4391273) (leaf 61030076801099)))) (.fork (.fork (.fork (leaf 61030076801067) (leaf 67627146567755)) (.fork (leaf 58830516477995) (leaf 62129722712109))) (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792233005) (leaf 62129856929871)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 62129856700463))) (.fork (.fork (leaf 61029808201775) (leaf 906244044492244896076461097006)) (.fork (leaf 70927023743087) (leaf 4358511)))) (.fork (.fork (.fork (leaf 70926084202601) (leaf 70926084153425)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 67627952005219) (leaf 65428660183091))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727329415221) (leaf 68727329300533)))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 65428660084791)) (.fork (leaf 926053502972490749277473914966) (leaf 4325751))) (.fork (.fork (leaf 4301323) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 70927023841403)) (.fork (leaf 70926889607261) (leaf 70926889558109)))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4235779))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 950815326183454877938036244544) (.fork (leaf 4292993) (leaf 4325761)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 46] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358529) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 108311090339971))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4538757) (leaf 78624276406403)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 84122371432583)))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 128106594902153) (.fork (leaf 85221748859011) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985452865374135659451705769998) (leaf 4407695)) (.fork (leaf 4456847) (leaf 79724190736401))) (.fork (.fork (leaf 114908697059345) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)) (.fork (leaf 119311441272983) (leaf 4407703))) (.fork (.fork (leaf 4456855) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1010224360840251973481320841352) (leaf 4473241))) (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410)))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4571547) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 124805644050563)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 96218610196615) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734))))) (.fork (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 4407719)) (.fork (leaf 4456871) (leaf 4473255))) (.fork (.fork (leaf 4506023) (leaf 128104447402121)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 105015105872015) (leaf 131404458745999)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (leaf 4506031))) (.fork (.fork (leaf 4555183) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 106115288703145)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280857) (leaf 106115288604825))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (.fork (leaf 138001528610971) (leaf 106115557187757))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 106115691405487))) (.fork (.fork (leaf 140200686117051) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 141304358510783)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 125908377215173)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860)) (.fork (leaf 119311307448517) (leaf 4473285))) (.fork (.fork (leaf 4587973) (leaf 113812943986823)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))) (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4506055) (leaf 4587975))) (.fork (.fork (leaf 110514274869385) (leaf 128107132035209)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))) (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 1134023806189555049689116655690) (leaf 4506059))) (.fork (.fork (leaf 122609439662223) (leaf 131406606491791)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230868558)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 123709085573321))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 134705007206485) (.fork (leaf 134704470204565) (leaf 123709890961621)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641107669) (leaf 135804653068487)) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (.fork (leaf 135804116066455) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 123709622509769)))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 136904298930377)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 141303956119769))) (.fork (.fork (leaf 122610379350171) (leaf 138003542139035)) (.fork (leaf 138003407790235) (leaf 123709890978005)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (leaf 4440541))) (.fork (.fork (leaf 4522461) (leaf 4587997)) (.fork (leaf 140202833862875) (.fork (leaf 140202833862871) (leaf 140202833862863)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612367)) (.fork (leaf 140202699514015) (leaf 141304358772959))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008828317795)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 128108474425541) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 132506789404873)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 141303956250857)) (.fork (leaf 138004481728715) (leaf 132507057873069))) (.fork (.fork (leaf 132507057823917) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 140203773255855) (leaf 141304358904047))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 136905641320661)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268)))) (.fork (.fork (.fork (leaf 4588021) (leaf 140204444672243)) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (.fork (leaf 141304358969591) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025))))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791547)) (.fork (leaf 140204578660475) (leaf 140204578398331))) (.fork (.fork (leaf 4465183) (leaf 141304358756543)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 111, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 140204310388959)) (.fork (leaf 140204310388927) (leaf 140204310257855))) (.fork (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (leaf 4432411)))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358969537) (leaf 141304358904033))) (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141303956250849) (leaf 141303956250817)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (.fork (leaf 1712209) (leaf 1794139)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 84122370514961) (.fork (leaf 96216998600721) (leaf 99515533533201))))) (.fork (.fork (.fork (leaf 137998441078801) (leaf 98416558759961)) (.fork (leaf 99516070404121) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11678081070) (leaf 12214951990)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 24 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 19 0 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 9866182672) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 109960827043856))) (.fork (.fork (leaf 113259361976336) (leaf 131951059927056)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12080799796)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 8 1 19 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 13422977096)) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12215148598) (leaf 1335363))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 16107044899)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107462768) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (leaf 116559507521576)))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 13087653934))) (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 131953073193006) (leaf 100067638165556)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 19 0 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 131953475846196) (leaf 13087719478))) (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 131953610063926)))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 131954818023496)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 131955220676686)) (.fork (leaf 131955623329876) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2465803)))) (.fork (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2727947) (leaf 3022859))) (.fork (.fork (leaf 3022987) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3481739) (leaf 3530891)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3940491) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 19932512272) (leaf 20737818640)))) (.fork (.fork (.fork (leaf 24764350480) (leaf 27448705040)) (.fork (leaf 28522446864) (leaf 30133059600))) (.fork (.fork (leaf 32280543248) (leaf 33891155984)) (.fork (leaf 2236563) (.fork (leaf 2433171) (leaf 2465939)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531475) (leaf 2547859)) (.fork (leaf 2744467) (leaf 3022995))) (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3350675) (leaf 3481747)))) (.fork (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3678355) (leaf 3743891))) (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 4137107) (.fork (leaf 2236451) (leaf 2236579)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 26 0 (by decide))⟩,⟨(endpointC h 8 1 38 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 8 1 59 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2465827) (leaf 2482211))) (.fork (.fork (leaf 2531363) (leaf 2727971)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3285027))))) (.fork (.fork (.fork (leaf 3285155) (leaf 3481763)) (.fork (leaf 3530915) (leaf 3580067))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3940387) (.fork (leaf 3940515) (leaf 4071459)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 47 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 18322096168) (leaf 19932708904))) (.fork (.fork (leaf 20335362088) (leaf 22348628008)) (.fork (leaf 22482845736) (leaf 24764547112)))) (.fork (.fork (.fork (leaf 25569853480) (leaf 26912030760)) (.fork (leaf 28925296680) (leaf 30133256232))) (.fork (.fork (leaf 30670127144) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 18322145326)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 22 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩,⟨(endpointC h 19 0 38 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩,⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩,⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 20201193518)) (.fork (leaf 20738064430) (leaf 20872282158))) (.fork (.fork (leaf 22348677166) (leaf 24764596270)) (.fork (leaf 26912079918) (leaf 27448950830)))) (.fork (.fork (.fork (leaf 28522692654) (leaf 30133305390)) (.fork (leaf 30670176302) (leaf 32280789038))) (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 20335460404)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 21 0 (by decide))⟩,⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764645428) (leaf 28522741812)) (.fork (leaf 30133354548) (leaf 32280838196))) (.fork (.fork (leaf 33354580020) (leaf 33891450932)) (.fork (leaf 18322210870) (leaf 19932823606)))) (.fork (.fork (.fork (leaf 20201259062) (leaf 20335476790)) (.fork (leaf 20738129974) (leaf 22348742710))) (.fork (.fork (leaf 22482960438) (leaf 24764661814)) (.fork (leaf 25569968182) (.fork (leaf 26912145462) (leaf 27449016374)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 21 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩,⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 38 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 61 0 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522758198) (leaf 28925411382)) (.fork (leaf 30133370934) (leaf 30670241846))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (.fork (leaf 2236483) (leaf 2236611))))) (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (leaf 2531395))) (.fork (.fork (leaf 2728003) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3285059) (leaf 3285187)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 59 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 1 55 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3678275) (leaf 3678403))) (.fork (.fork (leaf 3743939) (leaf 3940419)) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 17517051976) (leaf 18322358344))) (.fork (.fork (leaf 19932971080) (leaf 20201406536)) (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 22348890184)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 35 0 1 0 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 21 0 (by decide))⟩,⟨(endpointC h 35 0 22 0 (by decide)),⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764809288) (leaf 26912292936)) (.fork (leaf 27449163848) (leaf 28522905672))) (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 30133518408) (leaf 31073042504)))) (.fork (.fork (.fork (leaf 32281002056) (leaf 32549437512)) (.fork (leaf 33354743880) (leaf 33891614792))) (.fork (.fork (leaf 34294267976) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20201455694) (leaf 20738326606)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩,⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 49 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 62 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 21 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22348939342) (leaf 24764858446)) (.fork (leaf 26912342094) (leaf 27449213006))) (.fork (.fork (leaf 28522954830) (leaf 29328261198)) (.fork (leaf 30133567566) (leaf 30670438478)))) (.fork (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 33891663950) (leaf 18322456660))) (.fork (.fork (leaf 19933069396) (leaf 24764907604)) (.fork (leaf 28925657172) (.fork (leaf 30133616724) (leaf 32281100372)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 22 1 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933085782) (leaf 30133633110)) (.fork (leaf 18322686064) (leaf 19933298800))) (.fork (.fork (leaf 20201734256) (leaf 20335951984)) (.fork (leaf 20738605168) (.fork (leaf 22349217904) (leaf 25570443376))))) (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 28523233392) (leaf 29328539760))) (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 32281329776) (.fork (leaf 33355071600) (leaf 33891942512)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 21 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩,⟨(endpointC h 55 0 47 1 (by decide)),⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4342021) (leaf 8246941245443))) (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 648721082183211673325238550535) (leaf 4210951)))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 22541666164743) (leaf 13745036271621))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 22541666230281) (.fork (leaf 653673446877058986332691415044) (leaf 18143619719177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646)))))) (.fork (.fork (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4260111) (leaf 79715733970953))) (.fork (.fork (leaf 79717881487369) (leaf 79720028971017)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 4342037)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 84114854322197) (.fork (leaf 84114317418505) (leaf 85214231765019)))))) (.fork (.fork (.fork (.fork (leaf 85216110813211) (leaf 85218258296859)) (.fork (leaf 85216110829595) (leaf 85218258542619))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 703197093815532109814848192524) (leaf 4325661))) (.fork (.fork (leaf 18144022454287) (leaf 18144022437905)) (.fork (leaf 53328528793617) (.fork (leaf 18143888220177) (leaf 53328528777233))))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203226734181090525200) (leaf 713101823203226734181224742928)) (.fork (leaf 713101823203226734181224775704) (leaf 4227361))) (.fork (.fork (leaf 4260129) (leaf 4325665)) (.fork (leaf 4342049) (leaf 54428308889603)))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 30239724199943))) (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 57727112241161) (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872))))) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 58827831877675) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (leaf 4243755)))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4358443) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))))) (.fork (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (.fork (leaf 95115071037477) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4227373)))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4358445) (leaf 25841409253391))) (.fork (.fork (leaf 61026049810471) (leaf 96214716899343)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 26941189365777)))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 4227381)))) (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577832769376733023948816406)) (.fork (leaf 4210999) (.fork (leaf 4325687) (leaf 31339772813353)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 31339772715033) (leaf 35737953542185))) (.fork (.fork (leaf 31339638497305) (leaf 34638576050203)) (.fork (leaf 32439015923739) (leaf 67623924949019)))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 33539064504365)) (.fork (leaf 68723570860077) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 34638576148527)) (.fork (leaf 34638307647519) (.fork (leaf 4399639) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868))) (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4342085) (leaf 4391237)))) (.fork (.fork (.fork (leaf 47834057990151) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4391243) (leaf 822053845287203943693542785036))))))) (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 61028197556295) (leaf 61029271330891))) (.fork (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 62129856716879) (leaf 4211023)))))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 53331750412365)) (.fork (leaf 62127843434573) (leaf 44535523155985))) (.fork (.fork (leaf 62127843434513) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (leaf 4211031) (leaf 48934106603545)) (.fork (leaf 51133398212635) (leaf 67626206978075))) (.fork (.fork (leaf 52232909840411) (leaf 67626072629275)) (.fork (leaf 68725718605901) (.fork (leaf 53332555767885) (leaf 68725987057741)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718491165)) (.fork (leaf 4366867) (leaf 124801751228515))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4276579)))) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 55531981545509)) (.fork (leaf 61029942616163) (.fork (leaf 57731273482279) (leaf 62129454243881)))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 891386950410702958152473182248)) (.fork (leaf 891386950410734484999266664520) (leaf 4260201))) (.fork (.fork (leaf 4276585) (leaf 4358505)) (.fork (leaf 4391273) (leaf 61030076801099)))) (.fork (.fork (.fork (leaf 61030076801067) (leaf 67627146567755)) (.fork (leaf 58830516477995) (leaf 62129722712109))) (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792233005) (leaf 62129856929871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 62129856700463))) (.fork (.fork (leaf 61029808201775) (leaf 906244044492244896076461097006)) (.fork (leaf 70927023743087) (leaf 4358511)))) (.fork (.fork (.fork (leaf 70926084202601) (leaf 70926084153425)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 67627952005219) (leaf 65428660183091))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727329415221) (leaf 68727329300533)))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 65428660084791)) (.fork (leaf 926053502972490749277473914966) (leaf 4325751))) (.fork (.fork (leaf 4301323) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 70927023841403)) (.fork (leaf 70926889607261) (leaf 70926889558109)))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4235779))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 950815326183454877938036244544) (.fork (leaf 4292993) (leaf 4325761)))))) (.fork (.fork (.fork (.fork (leaf 4358529) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 108311090339971))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4538757) (leaf 78624276406403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 84122371432583)))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 128106594902153) (.fork (leaf 85221748859011) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 985452865374135659451705769998) (leaf 4407695)) (.fork (leaf 4456847) (leaf 79724190736401))) (.fork (.fork (leaf 114908697059345) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)) (.fork (leaf 119311441272983) (leaf 4407703))) (.fork (.fork (leaf 4456855) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1010224360840251973481320841352) (leaf 4473241))) (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410)))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4571547) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 96218610196615) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734))))) (.fork (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 4407719)) (.fork (leaf 4456871) (leaf 4473255))) (.fork (.fork (leaf 4506023) (leaf 128104447402121)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))))) (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 105015105872015) (leaf 131404458745999)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (leaf 4506031))) (.fork (.fork (leaf 4555183) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280857) (leaf 106115288604825))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (.fork (leaf 138001528610971) (leaf 106115557187757))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 106115691405487))) (.fork (.fork (leaf 140200686117051) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 141304358510783))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860)) (.fork (leaf 119311307448517) (leaf 4473285))) (.fork (.fork (leaf 4587973) (leaf 113812943986823)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))) (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4506055) (leaf 4587975))) (.fork (.fork (leaf 110514274869385) (leaf 128107132035209)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))) (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 1134023806189555049689116655690) (leaf 4506059))) (.fork (.fork (leaf 122609439662223) (leaf 131406606491791)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230868558)))))) (.fork (.fork (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 123709085573321))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 134705007206485) (.fork (leaf 134704470204565) (leaf 123709890961621)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641107669) (leaf 135804653068487)) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (.fork (leaf 135804116066455) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 123709622509769)))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 141303956119769))) (.fork (.fork (leaf 122610379350171) (leaf 138003542139035)) (.fork (leaf 138003407790235) (leaf 123709890978005)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (leaf 4440541))) (.fork (.fork (leaf 4522461) (leaf 4587997)) (.fork (leaf 140202833862875) (.fork (leaf 140202833862871) (leaf 140202833862863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612367)) (.fork (leaf 140202699514015) (leaf 141304358772959))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008828317795)))))) (.fork (.fork (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 128108474425541) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 132506789404873))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 141303956250857)) (.fork (leaf 138004481728715) (leaf 132507057873069))) (.fork (.fork (leaf 132507057823917) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 140203773255855) (leaf 141304358904047))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 136905641320661)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268)))) (.fork (.fork (.fork (leaf 4588021) (leaf 140204444672243)) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (.fork (leaf 141304358969591) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025))))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791547)) (.fork (leaf 140204578660475) (leaf 140204578398331))) (.fork (.fork (leaf 4465183) (leaf 141304358756543)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 140204310388959)) (.fork (leaf 140204310388927) (leaf 140204310257855))) (.fork (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (leaf 4432411)))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358969537) (leaf 141304358904033))) (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141303956250849) (leaf 141303956250817)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (.fork (leaf 1712209) (leaf 1794139)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 84122370514961) (.fork (leaf 96216998600721) (leaf 99515533533201))))) (.fork (.fork (.fork (leaf 137998441078801) (leaf 98416558759961)) (.fork (leaf 99516070404121) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11678081070) (leaf 12214951990)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 9866182672) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 109960827043856))) (.fork (.fork (leaf 113259361976336) (leaf 131951059927056)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 13422977096)) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12215148598) (leaf 1335363))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 16107044899))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107462768) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (leaf 116559507521576)))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 13087653934))) (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 131953073193006) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 131953475846196) (leaf 13087719478))) (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 131953610063926)))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 131954818023496)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 131955220676686)) (.fork (leaf 131955623329876) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2465803)))) (.fork (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2727947) (leaf 3022859))) (.fork (.fork (leaf 3022987) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3481739) (leaf 3530891)))))) (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3940491) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 19932512272) (leaf 20737818640)))) (.fork (.fork (.fork (leaf 24764350480) (leaf 27448705040)) (.fork (leaf 28522446864) (leaf 30133059600))) (.fork (.fork (leaf 32280543248) (leaf 33891155984)) (.fork (leaf 2236563) (.fork (leaf 2433171) (leaf 2465939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2531475) (leaf 2547859)) (.fork (leaf 2744467) (leaf 3022995))) (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3350675) (leaf 3481747)))) (.fork (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3678355) (leaf 3743891))) (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 4137107) (.fork (leaf 2236451) (leaf 2236579)))))) (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2465827) (leaf 2482211))) (.fork (.fork (leaf 2531363) (leaf 2727971)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3285027))))) (.fork (.fork (.fork (leaf 3285155) (leaf 3481763)) (.fork (leaf 3530915) (leaf 3580067))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3940387) (.fork (leaf 3940515) (leaf 4071459))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 18322096168) (leaf 19932708904))) (.fork (.fork (leaf 20335362088) (leaf 22348628008)) (.fork (leaf 22482845736) (leaf 24764547112)))) (.fork (.fork (.fork (leaf 25569853480) (leaf 26912030760)) (.fork (leaf 28925296680) (leaf 30133256232))) (.fork (.fork (leaf 30670127144) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 18322145326)))))) (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 20201193518)) (.fork (leaf 20738064430) (leaf 20872282158))) (.fork (.fork (leaf 22348677166) (leaf 24764596270)) (.fork (leaf 26912079918) (leaf 27448950830)))) (.fork (.fork (.fork (leaf 28522692654) (leaf 30133305390)) (.fork (leaf 30670176302) (leaf 32280789038))) (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 20335460404))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764645428) (leaf 28522741812)) (.fork (leaf 30133354548) (leaf 32280838196))) (.fork (.fork (leaf 33354580020) (leaf 33891450932)) (.fork (leaf 18322210870) (leaf 19932823606)))) (.fork (.fork (.fork (leaf 20201259062) (leaf 20335476790)) (.fork (leaf 20738129974) (leaf 22348742710))) (.fork (.fork (leaf 22482960438) (leaf 24764661814)) (.fork (leaf 25569968182) (.fork (leaf 26912145462) (leaf 27449016374)))))) (.fork (.fork (.fork (.fork (leaf 28522758198) (leaf 28925411382)) (.fork (leaf 30133370934) (leaf 30670241846))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (.fork (leaf 2236483) (leaf 2236611))))) (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (leaf 2531395))) (.fork (.fork (leaf 2728003) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3285059) (leaf 3285187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3678275) (leaf 3678403))) (.fork (.fork (leaf 3743939) (leaf 3940419)) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 17517051976) (leaf 18322358344))) (.fork (.fork (leaf 19932971080) (leaf 20201406536)) (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 22348890184)))))) (.fork (.fork (.fork (.fork (leaf 24764809288) (leaf 26912292936)) (.fork (leaf 27449163848) (leaf 28522905672))) (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 30133518408) (leaf 31073042504)))) (.fork (.fork (.fork (leaf 32281002056) (leaf 32549437512)) (.fork (leaf 33354743880) (leaf 33891614792))) (.fork (.fork (leaf 34294267976) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20201455694) (leaf 20738326606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22348939342) (leaf 24764858446)) (.fork (leaf 26912342094) (leaf 27449213006))) (.fork (.fork (leaf 28522954830) (leaf 29328261198)) (.fork (leaf 30133567566) (leaf 30670438478)))) (.fork (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 33891663950) (leaf 18322456660))) (.fork (.fork (leaf 19933069396) (leaf 24764907604)) (.fork (leaf 28925657172) (.fork (leaf 30133616724) (leaf 32281100372)))))) (.fork (.fork (.fork (.fork (leaf 19933085782) (leaf 30133633110)) (.fork (leaf 18322686064) (leaf 19933298800))) (.fork (.fork (leaf 20201734256) (leaf 20335951984)) (.fork (leaf 20738605168) (.fork (leaf 22349217904) (leaf 25570443376))))) (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 28523233392) (leaf 29328539760))) (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 32281329776) (.fork (leaf 33355071600) (leaf 33891942512))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348547,29856974738307892275596510602104837,43974660955555465882030788471492633,204715715923834479875035254791665913888,2795589178279578608743152335584827031729545696354209435717,42512821916204311943080085215842374,38944762048520955777485351886524489,180786690887057399296261342489443831883,32886730854116157514563312765433374896712696565839,29856974738307891843248747082846291,2177945403340812686520137377560824216293469,22068687851214777970012097658523747,334986226591506927531424742891830644836,204715716399240931661029344854877540496,43567269502090665129625028923592850,196739373710084838569004015051107209398,4753999269073820604872522731703,281811994949073091083036218040371122360,139864740026,271180767299596173712047713839458554043,145237708988,281815159004971260743622292214492958913,3644650234838908665822849798338,24989711405599679413259709092335812,147387617477,129130860743,29856974738307892383682901658996936,2951377208353343733151826251977,149531234506,139865002188,133428187342,146311647439,3644632100508856551023087980752,16227651028448488187694398508830930,285804709508823820836869160389517447379,2341300877964058310528334680027441021751508,159516447083345077272912675471578501333,3288099320137791868688260272342,3288099321908733349556975440087,3268289863133344097525284802776,2206991148294064896001969964121238533673771585601999573209,3624840776063483376198047174877,24016036828635119678110564402598111,26936109646286007343011323707789556,43162096766047774152942870219264245,24990355211791360284353322327609592,34887626399937359663897861271523585,220668398865760987745790957904384790807,43242750948432238402841872903016818,29858083935000943687662457752916433,271180037251692689122488069898568995282,4199373111202938668743448072659,34401432955729768821830085427597781,201928716485417698649632792513689878757838117872820216382139260427163608411766574570738134,203918009431056845218308241400415153138228406808887663311898356325085865317190543762428375,191982251757221965806255548084081955563869366163329100891033041671118700107102567693455832,265862476172014914599720371986606068185,329669314529127012267078777397937967578,38944762048520955705410162441327068,138792767965,1644360053834124907879560590187592115753438,265862475835286759219624245176182510048,571203542558140744121213591782702084704148543957391897553324843132599836481324029543607603734259690803682,4912455596463784758257670164964,38944752137747086612768778280243686,148459852263,36348465030176330186136438178845161,297767761025218769955777781656116531692,69726994941170834587238851902350395996474563047643478724124301521952701029808919542384283412279497198,38944752137747086360565000124240367,180786691213871151963536491380830638576,40891863459700451058728490971697650,289791500822561956476607493682885169651,36348603640774365979220955191316981,244597423605431251003163465779297948151,4536095224758220198756466627064,42594189297145527381072347183256058,4912455596463820795857493037563,38944762012252738377101318684676604,1644360048722908113336188652890461175058941,329669314529129430118844100839923421695]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 876042827656110190387081766586028337322997474832823234353505715719561651272225608066484239584781574312649578399118966416621493041477426735177046666261622755232059171679933985097182659306631307585232632608139260631462787665482399813373062400176870662469211581303270848365929053578851171253296678501561628143029872548255495260761810195317546865726232090194197460329724067200909798574329574232775875450439478468291612771763731103377713902276561388258378898418189846278112152208366750308345257569224212330718177801580079985299274853552272309838257818570776460373215491382527810997397121579029630942998509349624992488801633105313570099888126895180229710648112859159546307159794485704784862776951033300418518962441362362354740030326549243928460343182049224068582394061369951048299565484923164467641957328249442335545148761399052638833862744980469225783595487251446573577441516962078275631329273320589214292272178271921564755439745562227533117359304787751556073953377520032531926981217852019199772050377250171660159519090511267887608673201356681875606762900466040605927012195138176012902523653227945838502418054173554968562740361266418671248154560805670490814589396747410916447004887122535794187768033671267108576781722720182174151734427932833393230320435167799581061532533815978916989254473580268949286509456717634979338151430155821825002687466124631051808300425960698582184326414274833200611177591739360121772713324144959350669375576884989698980047535244339320185013523414800004135709452566958706819042616534053692104170035511157855729785473488206912877977753035782877229237419170739697542169532994726543671158415514147091155950474601042419428601287129176980753609320216669718870548645509027141596818321611681536884950833291220856553158900920856535046786092374772372103694625578698901923197075983788671362973205805803169373692153495566266778258920535486978964591915442246055528638209668728213675337808183439718213661778258718179413813667498431782910051829236943785225321723719362816025438932630224305709442302052653828835946718844193864811721019799238877173032806326948594475109590197369762938524386426583587277996569625198614877359905761917851994088438183876273806434570921176387650345551449295419981412989782876255563455375931738073378951005955157350539369259113126182065563517256971409284815659092971395014011058621554356135682781568083168245592236804869552222912020820319843516111052153166733552141985731465969389337743824792410189387847414473167168012089729608569808286642540356249345704651720101454258111498060664044899877577728575141727622846464384742244200384429791583370636714801808517566373520185689198117682262333852702961863422545633160903078982724209888390608966180576947511074755462260175716921441624858655658761573241771087918857618130732865135944552061877723039021621035283750487584880177959266378797407869766113540278976988831754154132396845946384383744363511815212398133435895093043431560701764963445355010809512615475695469847505746085418828611671625756336586384283757673265918645550331416581806376286508942164459475371129351103233361538014348461324012231002794291086802853582109344672707648826445202505166808089931901211611286706844440203847622480627211860932693748641799342042)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [29856974723800339286011030179058176,277024525183295481614825912517188319221047367949675560573352381719848974096245774909608449,41945152189828673927506035142103564,2733473160643470340087429075471,191421813670335937805101588467052712465,30830530399281991810323858977591830,30830976061325863755319075577106969,4912454387537965143628763894300,273045939292017188477582854532013752500243718743296778833828669904703698120145507905344031,24502874109260193320881697697501730,1644360053834124834132871930343378427253288,200734117808355358642840545602935657005,26936099741556029352577140663915057,265862475865002157194043504385235358259,271056646346378041909284844900235966551789987166529605166360993205662397413882549459391034,4199373112531194322840518398525,42837340469862738669863241236419140,5268800961895575607762986799687,5189572799381311270169442849352,43486615319706200879726026239840843,272548616055607401835750991644676429072091355618921648318682385136341875904920149585990224,274537909001246548404372520637263712432493180222111039188444241043914513892970283088122449,45434994447018386152554990564086355,138791064148,138791326293,138792374870,138791195223,138791981657,138792112730,41944676733798531495709248820712027,5120248157181329974775091892829,139867361886,139865526880,139865789025,42269195287456958222492404841288290,42269433000960491897992718200410723,5159862238438462143571863868004,145238495845,145237447270,145240330855,145236660840,145236922985,145238757994,269067353400738895340339796546839185779440069536917997094304958089558422144045240901079659,269067353400738895340663315907648683191388162563340214296599137298089759425832415957258860,146312958574,271056646346378041908961325539426469139841894140107387964066813997131060132095374403211887,140938351218,140940448371,42593713841115384949275560861864564,142011306613,142012093046,42918232394773811676058716882440823,5239090400952726481165407818360,143085048441,143085179515,143085572732,143086752381,143087014526,43242988661935772078342186262139519,144158790272,144159576705,147384930946,147384472195,147385389700,147384996485,147386045062,147385913991,148459721352,148458672777,148457951882,148461097611,148458738316,148459786893,148458934926,275035232237656335046204383524601035860645543346486169703590525812276336108195641407476367,149531955856,149531693713,149534315154,150607008404,150605697685,150605435542,150606221975,279013818128934628183447441509775602581449192552864951443114237627421612084295908411740824,279013818128934628183770960870585099993397285579287168645408416835952949366083083467920025,42269848960903835281478738002481818,42594367514562262008261894023058075,43243404621879115461828206064210588,132933509403897990269499990891456271005,41945350216704183943947613135671966,42837994143311386508185462827782815,41863963074673623860926996015354528,43162037289307330768059620097659553,42513000181990477314493308056507042,8762595218031459531729805416698531,8762595218031459531729811590746788,42269611266746657269405941041074853,115651598228505712549790953035593552550,132931562292566370073920231939003257511,120968510211652629891471774231115993768,136919246339342239578329906315002253993,44217594224227918884573400583508650,162184964378319170115823908562999186092,34401264526974030852492955592594093,40242836246231619887554211526120110,24649501524098840167191502992393784028056410873146999070085358938862745167451974439599,26936753373896771997326899487871664,2931508511770125558515583161009,37159692081219339868212979138925234,32291636424574613711617968346075827,4437086614293784211702045217461,4437010451524426632295009489590,4437086614293820249297304687287,3763492480381300689683561190072,3644650234838872628229737812665,4753961791930654664802058638011,4753999269073784576075503768252,4912455596463784758257938600637,3941811461496542637806823084734,3941850147122770305940413682367,3307908780684068547398021354176,3704068939906147500674024936129,4952064842608042356492755145410,2931567749578026538715247284931,2931509719957967308410813944516,5051104882929962842485103203013,3565412399737351657696087249606,4575714142308998702820923478727,3565412400770423373424914338505,3288099321908733349558586053322,3288099321908679299764377227979,4753999269073820613670763238093,4575714142308998702819847901902,4575714142308980677426222142159,4753999269073820613668615754448,4199315081582879438439014732497,4199373111202938668743985861330,4912455596463820795851050586835,4912437462133768681051288769236,4714380351523042100809141457622,4437086614293820240499064181463,4437086614293820249297305211608,4437086614293820249295157203673,3803107770711898492090389107418,3307908780684086572791647113948,2931567749578026538715785073374,2931567748397308810611199840992,4496476307207549781085215986401,4476666848432160529054062220002,34400878289681773813847194585010916,24014927634359034497631122274652901,3644649025913053013600563106534,26936159182022499016046890506031847,34401432955729768767786889899152104,4753998063689829875798022034153,36348603640773775629365205426770666,4437085405367964597072870511339,40242836246231324739633639013782252,24015492193046716318264766279848685,38944613459447729001544553591247598,26936278003712760627722096963097327,40242836263157024156124960578114288,244597423605431251003163463579737821937,69726994941170833858738017317260174795695083303868885324510992408563637383183730229360184293174219506,354244615838900883189965544579389297396,202426039721827485291518575295165193205978945330073402957282785185875049544365768579650293,265862394982955378107340423002442961654,285803330275256584802972368094839116535,2204199759058853030628836622400622844830264853612795338877469715026054447573479083281671951100,9927211731502707832411225465246933883144318908496858329987651036987735742510751398820660318507392603568640768,272548616055607401835750991645680765355744285217167059207964559379573349034952422608769794,354247131342993247830427383323773178628,2814898823222011153470953464510555282019079,372203474579307724337596985681841820425,3479275619725248328983523385117586881175982859,1341079759840499971006083916684386130050996685400183565,2874788520043643710325391624171279861748494,329669314667782341296265610299314705167,2236792334680204808009131753415172895407067395093003706051623175403534459875852023630939984656,38944762048520955687397962955100945,69726994941173321750026259184493002192908848546241592246786267043190019688640864002372613551729054484,2285681198112232474079574449936997971272302636540986176066890546188039611070172104579341521686,2880193821469335973430541766318724724396823,10986125390056506204159271931894597135610530415740040254234,175397146440018657051985400766827420561547909272351,3644650234838800511252675728162,26773880095735248403402004212552483,334986226591506927531586890074628559652,8511596062154764362635198489253854365986294638891085259471776027058136448038569325769906023994151,8511596062154946487839321412292185982100504024640776844669333152331189838838624681063274977334056,69726994941172326982040303875554022645469044556403173510226289550422992274061291725701198610049700650,38944762048524497642419495325668140,334986226650931676194563843172215821102,41378651200962698327502338215842609,2232718262727535835839024451992078557707034569793636790114194651484625415154570380987583599410,334986226650931676194744017943636218676,3211666673355196804509224523548354820213674806,2285681198112232474078801440848081736518877274107722073055981736064226596753770973355945923384,297767761025218769217853953518480036665,297767842768958861700448934284258972475,3288206923538307164594506208060,228286848015136390683921971559609374303150758197957701466481091192850680670804679163548477,22068687921332918247471179847045950,348927703855761219698350316338267919168,26286993318060046824709804441834305,204715715834672574343773432228915319618,571203542558071476939085641021255355138889544874356966343114933946434271308098328441433909290583285207875,24015403003335005581424214561461061,38944752137747086612753374111109958,8141586134879372922817173994998779313848241154857617167179,5796875657426907450951078237463331395958005075094115221797456727774030,204715715923870747649659740058528387919,36997412994932088985341109347816274,60668581112232381681842144953609831217031139583101666813416276,3288099320875715681430851162965,43486476661956663344217073532375894,24989711445502495691966087917867863,34238985495089327422093531833013080,34401264526974473646414915732411225,24014927625896553688260121381278557,751327671079381300143742187551609514912241527158018910,29856974723799896564089489206973280,34401264547527393225536329593557857,4753999269073712500858944394085,24014927634359181999515117696553831,36348613619248819020208301852234600,36348613619248819020188510105637737,269408099156990343750078204944663368059641247310123885,904041075565377917918433631717740013201130757940319086,40891873363221060705815666282468208,2931567749430452586125570872178,334986226650931676047007904981048890228,36348603708474949747400941826478968,29856826164950110498593756398719865,29856826164950110480508988338770811,16414992826172372786782687032019830715854656383,676059216453746964515465647179674915443253224544037228798831428977093516824766331199409042083303811640894260570919810,18323802805700237787216235078160095555835175990524168605655522406588085208221226138171531844817795,45191318289781158529746954191278981,2901980534962489597410538748409165874566022,297767842154857183824535649307485180807,29856974723799896564157659196330889,329669314608361220295993045049566204811,2931567749430542671314674815886,2931567750906282192812317610897,36348613611995263976402144514282387,22068687851214777970012093631697812,40242836263157024156074383580238741,3049094187148236516265884678856758157972374,30830520495764334128664042811560855,571203542558071476939449891438547679339686943981886370151434214065507202460071055270556275215676982334362,36348613544293647046401456796636061,22150193853620193253043289729536929,273045939292017188477582854532013752521196537189909619511238035413257745265911320538420131,446096283949101959950209958,271182714529760371142984030935738749864,353583896776798888393265819896591225770,1030085803425866628615685378989,11683460271360928952060639893885872,273045939292017188477582854532013752500243718743296783486451223223169251425464370872095666,4679299420635721539081508247830974005494560097119109953054410958298643543355226304304865425110170589174600627,2814898825899734948486219871193763530478516,34888101785837554388561591849423797,289791500574969112473386972039515607990,289791500574969112473386983034631885751,36348603640774365979214358124204984,180786690877151461277913056608269046716,252563623901301425182015823323668026301,269408099157023010857464874322448136472502234062623679,362234832558000212017263669949102101441,36348613544294975266037752501408706,36347989618887069809970807240135620,121319087369427989526499044688662689905019254313926,4437085413632196007489959269319,10073995642926072409154318367026417150345910807213613979435377045612185407494239744981847410576655455545103307,279013818128934628183541802970824947665076005437132101570097432496792677579231781008610253,36348583901434321181318742463747023,7405832655303098032862185503273322958962461807224272720848,10073995642926072409154318002598143208953192333643901417052238154538329258937035833556225638391973521632170962,200727545634048443732645679314963469268,329669314529129430118718000059215418325,36348613544293647100473241506714582,993845963730354090201080174089524756296421469681980375,334986226591506925170187458264700818392,571203542558140742131799221925285022153431428527476284226745467599706658900781616718960450002493487092698,24015403000916416018380011912565723,34401264547528721391100839246730205,22068687852419423748623281525494751,34401432955731096933360196986868704,24014917728420868575359661779751905,271180037132850442251912447342781666274,36348613544293647100473243922863076,281815159054502161532197105640876184549,163707095801495743951940147488657200625717836420072,24016086405474498940258565040116714,30830530399283615249872344632398827,329669314529122173022133540928552866796,24014927634359181999515119844037614,265862475865004573717246933364547752943,22124778551110341348603389448624623423514383346,5268828777225788737570952188915,24014917718748576448615305640973300,3644650234838872628229469377526,29856974723800044570455812294874103,196739779833647096794409754901029819385,40242766921589124199874298682840059,24014927625896258540359344638301181,200728924847881181770702995869718221822,334986226591506929302294203553929761791]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2992391231082454536314023896350236492147852371670049889352420310307643098002034220859398241062126337454000062034739494136748795132523942735483294298865627023568015943067795303249394106951674414188007860437266729177806055086480394383193874577313795350499627183902114655314913334355116717230039846757181150821093760317964054921503324022109324967754863498034801486448800335625913989169676669836317645286257173166836511553399670514373932524016875582759416202882689674484287102403882484122645681602202604890321806618371176606076080420293534477083088788938966066974317530298035962357878095332114573251102976026465383697241470127345487437996782670488853915665711037327094528686626573756056893409506972782744013555291806556804214161831089676000494053404940913656341384838859280728557344007853895832481068382260580852080716174769449170172192588255329924060464533430907140355192795236362445771315403510909228749671895038003408324509022110295583012137458430751801594016703402807243447358556512180181712680875008319092085178724332040362646870422601754912663471334731409400785717695782657300015921691734741691922246479781216198499789028757968131303743969943441543170386383933667755407114091169858897071121563533927046779851422302226532695440403286136352165772930355140866960045264964431544215016062079722726809134055943170818289298871657928755520385607105856659675154321527094846999241477754552334055497659844412261985107528103071634106188373404848006444155719236615645623550540054006228435704442981718896229110386897163780327008640132705632831179720988910365951148974807682583160174260490100668081275614647938761614731092430717367103425066758648220348445004477263996351147444295998732008213006895159302098422283864523787752514769337406476024731586566061936754502980317019389568787818611823538372835342114874220170305805622808481823476357758648466658924883424219201022107804289721332185395197210319688659647450632557114140956706294056556497052243409277793871419189563493252618913616245311738234485387886493244745707862584639734105897356194236898250538771376541266035458169657106414919600612714028083241810989647953778748103000396240494816051698378480442239606152577081731937746877249018892500589495458675265231164258998232905223053730845078629100796560142592929756927199435747379720794671148844695334282943305595566094920627209008530202838831232765239091082316380911897537946043986661061078999854575606258204525265824151912187558194231912360505087532082386808032090420682895044866827009854551850381251069674102069849786465961785115282009668103055965535576203529760061671836574328132822269807590853898796009665689707949923568652316153326514856914609989484078633759936320106170473189536464981825555416468565623747872849308025255355012588240649431048479841809126835967227515893612233540050038267301104526764421490019508281930414836101295839057105339569577254312622499933258126900515019836085397193156222877517863596935644882069677601758268926497317543666891274096492308090671955864578367498737015316368853740583588078068020940325313303476472237371295526978969697699072944305390634541606871353910896483118625849910962810446833887790381422752427035121737069153374725004867873312288454915738852953296841848502480135669539880164837469680830102710801566472892905404686978552086759651868632693996171177898870202363840122219140416118704496277896518550064818555238758207436871876320764444141043592570721341694758045537117375117787732142736589689808167220970246676182194249171129978833887462562758410839311118091996067952538927080138084929091848136586433997594990118959085205189137742569519240007254074894201502394258529804377518149450330743927614820219672646832040984102670763355405831462271240707167078690900340868487465861541205332787402370250595658077571763774421001121169480254645635742971384882116300494854900067164122365531570773345514177460825592555342947001371545760049928292727466941987974977975868937160715454536035729294701326339621852382515871069833688336812731665746137828788425774287993086550112795450628418551651110713833380936817179485424379614674213776299896368749512582930354109114021939648137288370385910279404185473102898331130214021809281094306585456789881321010276483205368151086216893684333644330169829642522895863212305583358655551798612782828920654527670231393567209710700772428793234604704522)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [237238666270512550242718852026252149424958968912309960380409442776927551617030279923143681,7780118508980880667385316567027091975077138868950796507749281981663745809250660605626981094445337436373816328,24989711416483701102559725712348170,24014897915335315691232747059418135,24014917721167018437698118224188440,279013818128934628183447441509775602602402010999477792120523603135975659230061721044816922,348267877318712142683245419468543038497,29856826167367962137818616701555746,351586159847331051444157930458828608548,30830520495764333570149508827223080,69726994941173321810749511497476600530738192945336314623181907596892937075503103640004876926316876843,206045106079863439670147300489048036396,3742631031423607114297753504319320064724342079964188807372995533690675805755446321,389921837987753614840101820254853125216700547799327632882611789443668265833532,162184233775764140360870569237741704256,24014917728420573355390289171452995,196739779833645886687998519554443842630,2931567749135250637747737105479,36348613544294680064089377620137033,34887626399937359663776897543935050,1677031147119988948711017239522478387401803,204715715834672573900997489475398571084,40891804028902583452531050313159762,22068687851210498055109441380160595,38944762012252443247195133672199259,329669314608361220295884897078341964892,285803330275256584802972368088396665949,4912455596463820795849171539040,334986226591506927531406708697816896609,2700778631646068291820592621434194481288290,36348613544294975410161736666748006,8511596062154642805021730629548361181115122473616807290589720752998490891501920194013694371730535,40891873363221060489669272447751276,24014927624687332720740317417149550,8511596062154642805026253868610428264554800383428416553177941787337453434281602545728636851754096,38944692687610242995666169492968562,334985658654310538347041256861419181171,38944762048520955543267370710373492,40242836246231324739686415571915894,2896650335486922270927977336381814061732983,271180767418438420582623331999615292538,3050580465614582504431130121340,329669233478722800228498581110063010942,334986226591506928859320080425771865216,40242826342710420034693485685019778,1595459957349382108992000183049648198050710214917854339,4753998062509238274873430643844,265862394982954168886372903193915430021,4912447133983083493446827644039,38944752137747086360564989118157962,55661182876506036890938361972925225726295194144375898094568521934838699149,265862475835275876673440246468148991119,354244615838900884223001227105633670288,4753998060147964961446329062546,38944752108732128964152934479205523,38944752137747086234360845190075541,34401264547527393171484336630305947,829430722490882611887124342746459633731324248616651903312349500572,4753999269073820598275452966046,334986226591506929155026502343768937631,204715716399240931513455381269547979939,42269383506330724808859309045879972,45191268741955851274316674620724389,297766625527204496884775658365538571431,297767274722806825130981431736206660776,2814891514334511264904423498508034680886441,200727545010051708318298544116743771325,33573948000515376960747770253845819772049073358776388501327245989250583376505611916482,3049095516132774056459739129932759820211396,26936109651121710621469832621757645,271182714648602611815201425556213863630,303084186587093367470663023254363706576,135574623441,22068687892318255800852101250421972,359054658098656165780100312,271177440578339363776039418811367199991,54455112777958980424952,1426203646406363384273394832634,203386325559850936588295129537867519228,36835133924361464179372770690438397,3288105366537777359709937374464,3644650234838854561045811729672,4437086614293658086721343984906,24016086405474351366305971874010379,2931508511770089520916028691724,3644632100508784434046025897229,108525105623260828820473394025433130790347591488783,29856974723800044120025480812860688,32453915507237153225034192329905425,5199430377267353556949168985362,5229169955971864506967905408275,5397655544949697129464526443796,5120204632899912386988392813845,5159816296010221388152397010198,4753998063689829893392087127320,40891863459698680045194426265113881,5051103673118555368540612793628,34401264547528721337057643718284573,22150193853620045643061903034160414,36348613544294975211994556972963103,2931508511032147689380639905056,4912447133983047440458673820962,16226640818596233474598515771610403,19797969284462789320779285712344356,19983776342956023431629691417319675457627919654,8511596062154946502688752341857055931952558281229793947777174225934164012941225562043764228658471,265862475855098635551324661907005347112,22124778550444591377269651226605995131755992362,275037782020221968062445733919504955581610225118196913904273248060052264309962970471241003,69726994941170834587335191825994589763145378904038863543876246834168359615879310792029826650132092204,19983776343622017019636671540078572498660529453,2285681198112232488556235875198689975713071662427375697205570022270363924522005945730085590318,163706025371154781616953599482190788302644208735535,1211817838318201639698635921050651108782265491558954094244960060229538732155622407144595583884473648190768,1341079759528382104999911124495223493215132172071474481,1229689590450555685912310716448420509444106903965052788610470588584461140308076630876762818960457173734707,110356576607101796620902541725073395621210079106356,32886730854124797821054468377034102546341315056949,32887310717063413337113088666322112093838343509303,153389468671470865839441561794675123081231843107262455909792466697408320291378199173635609389164926264,7405832655301804404521746210157450099587636540951109178684,5796875657426907450951078237463331395957985266844560836098429167080765,384494083804754418179621930332570879536078516375650191281017301328622316328254,43829788191502278694207,26773830569670458164952863059580226,8762595218031459423623622881809731,8762981469831269181649889574098244,42512980422099431470921939364713797,43162017529416284924488251405866310,41945072953197184699051416328705351,42269591506855611425834572349281608,42918628614172464879400884390434121,126832664939087098280119871775472461379028447797254373395293889065177187022540304123598155,36348603713315375554471914755855692,8511596062154764362630675250191787282546739313756237661702132198243831664682037115449291214067021,993845969037969559076463646693601009167681156938831182,10073995642926072409154318367041266581164899442743910211614420158446250162913973866525842793884955374783993167,110355506171332270396682402819027104447519955096912,1238660052619079359910904412988283658802253320089001955464717007351623360463289075736068482532644341847377,10073617124970952150470670236390133956562172058163017922418378496081251243003003800126384169698601951676503378,2253088622490880696699058463039350622654281230054738331240904635465957540459874498449000273235,42269383506331905562609613042521428,2221506863867554576318773573476815794345301,43242939167307185580800907216590167,108524213413721982187621044777635611778373124199775,38944762041267400859782169448191328,44542469367490657957002076502627681,135573312866,26773880087272767395863820668867939,36348603708474949585266953704740196,36348465030176330114072247071151464,271180036964461581656322210144965105002,180786690887057399443330880924664698219,81344894316,2703710616775713404783830340974,303081509150559687244013751998179710319,9927175895586832987540374737295593004607804095996629936263634848401554854203451731483904574394112492782228850,37159692092101738279995128829875571,4714380351523042100796253967732,36672854840491326939714692990801269,1039013191181134903409665952593124276790442701035654705243058907928141452394358815279065503094,36673023200336669751432079271695735,40242766921589124758391021220959608,2177945402042579981707936028535229224818042,329669314667792014030970073047151056251,303082807343622610384487175481714808188,34401264526974473574346326309705086,1481004571746467187767210688394810408146303,36997254528934768401858196700042624,3288119873500074831258585699714,103855923787076273897337322015237026522040111770410638260639107,26936278024267008336379222115620228,36997412991305459100454209546622342,36348603640773775629360803890107783,24015403004543193477223899436586377,36348603698803543262541502466758026,329669233399483760924227053562556224908,37484250253795169709407440153449870,2204199759058853030628615766517525546789060955114495966684638317196352587737050160810849375633,1287202231928277182200142455520274339261030427176408468,4437085405367838472092169278870,38944752108731538506212998047077783,13069936163378012610050340541493081863370829399430420075928,1595404420867097256681728889255074673556724579534214556,271180036964486970131641859677476361629,334986226650931673685770582966497187230,9171381261204932511828412091348095080017296630266249024928,334986145461866095072833575474259826082,334986226591489999765774803113902609827,38944752137747086342447234636354980,334986145461851585159093107324897465766,33103358707245695955364507380618663,319035490404373224449834328975607698856,12177148849113675749581782675576498405100328363,38944762012251852897356972601284012,32845135913176134685098425106341229962822061187157488482539170096570103370965478446514,120541451701,19472896056278242406129368826418616,40288013329350044784057,140321106430764054521464563864473331331981589222843,13069553010992042246355860416995210182237063697913593566655,2941563158437869562961677030850,334986226591490001536878426763342648773,1959755441898714706611653384914208216207452495360430753866515246546499168986028336925273134540,18824324472458768444223765541557713,1256566527356689336439121618483987507795605617208894789947057013655324140750754542077072515306996956042709,44715231907040337171926,170161873746807304459255694329128424919,273045939292017188477677215993063097583870531627563928960811864774074763615081380502214105,17201286002218911280770969779344858,20690524044321821152675001957357019,25802961178857866803056515517897639860807525521343735238464995928538423367798130906589,1829385139413307590756215786576957389088284662947129148188618757565400365690395273751889876449,2816220124412745512151947262732216411193960153689643224414294969454170114875299299,163707095725272496357966734084392388259893162186213,196742457884339277362333386737383151079,4697656369090224592450004797395228135248817131951105726275739968637478361288735295675904292678867353282713065,1829385139413307597090472860856008013900158518165810833825802257787818765801174787729535702506,7486550686134151485373664630695326684910383061512899614639129741517560408636014670167707770375859927272658415,17201266187924727652883608269264370,8511596062154946510101258727705813512734233165112670309369184718737709788767513396209676818224629,2297891166231496493352251135478,45600675622578395649530,281815159173344405156019659441247262203,42269215117471162128203851665413628,303081509101040876746742897576557942269,147926982216577348595972996139383259525186241291724057145935738660986282984789145961578513809284699647]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 100496051492367200616807334425693680268778885545569364094338342315988628285410962296586388482865037589217871563903806338571676970560571056771945245733743161861819268343126733024346136731342343897262923520480363630825245720697171001259127015316879582520096400835507544916016520456090920722455498797161786404522568971132567781081375654558741219894749500440007572902021723316468791811897087207663735105379058931436725043088954237849492989141815741324893554986858142784790090346756365775136035450681106283076229805305736402244423646504862015493534842581640128885991634857528653464426650872213521212058554479421797998749480687092167322871403944362925319782056769825229443838472590750814985153774456424122244612713503682240357223509726396778910405274853927236385871199068049745290715617563550403728885268228678851742153746402592257862866376706506562975891469911728279981232836393291629903408227339343245644780964588472303630763333429341127804772786158387182152111887157695520825838188352459384283783211846103943707467969786440364279293350112484789661918402033350594096463107172209690452330509432201994096287254546426667557122062215123866594113326798016489428986271481298808032972152738186806845934146002347896012960235985156619855807542620956140395250700685184809589648504858319387762022254227867766149122471331251489558967113212530954205322231330578963451941957933164117536194827987669504074197795525708090770105507801893315317651763550327783649885319744386742161048220164887541014404732795226237566929905662608470915872764104836875644804625298673875383784308881114105762341457635350889036766108473343967912848242546006731871886386482798927685476954699798958109002583176908869873127811043936462744258664984729339188868543017202118560010398491174419654432384593782692007621871037899681293857112463550685722827238962314542104463430596329640144185107975031148584626492141256619062524579775487019307071523388516582240097427372232387951407970111313858265796538188530855171945002112899086289761118749046961330501825112055108346219508030772245820993419057952564081266388046742883063334110481540798724169976244946990309073452731025605414345953937465739429625175863876159442948312671751287997002264882064537146070750950682989296262835472219453522805821739179712456041313683575203283142745959469529508136414020058153172100053022708771535148397191466858503686517595579163699853762090504331727603526895521241055596288487087267120880216892852514103376789392929459745820036769799380834858475045048273218545903422897559823648198465297292849053143762419484251156528295758537694162288860022882228498237120305088411087482022804286023113322285195904606856221631904943936491658335987822599307587038131234370128620887526870348285245032864474782047036158866404244207312224628199416097756358302192907244297230174058628760631051417554095475009159749124011441093244569035597459309880564648057538688252267227596042646337446364170704130736258226825466457763881995991296750275268493192981987206201969103463656706296617258409688103920071879477546979674857861022811400227755019708717768342449756318413014895164069339675957549550938714845859877605368674222952030110862879056805773118762728776493904056723120725187741313392574131896716163300596441897464807668765929292948411199553519131871485259780077591623462021530293195943838758449534905196692505054277870110577956353665731050206302853167062895823983075931118634549996528870846759752578457380425194678501065920759214854668162186806923794199657746190085741488311025118454426276560859722510024017217343384302141518018944781516977831590180717105854307122914474367213300828679836118062430269604777621983815771930669673792487883555385785950613026983566007819790770791870236164058753570904813583028899373383688584136453959361483502161397619432580518445057436668664174550205599724146322239514567567745040676059008193007613796544687205410426020626601249341714897535359696556929155381408783731554857793812477255746917292006200228076697809463173622722653935435885205228079549780)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36348603679460730148707435671459328,36348544258338844324355649970378241,271180037251692689122488069902327092738,201928716485417698649754122148929161093276119164324687846461110760949942788295949754471939,1341088528805853139772584984166979449330350821752608262,289791500822561956476607513468725761543,350923493178663382704348382329758357001,20690524044321821152705788283393549,2941594590952405942802891413008,191421813670335937805569976023244346898,370207522650437814187655836135850776083,285800165773683075890510620397005116953,904041075565377921905630841241999991822377204750489115,34015796365306567963350483925726583999764839347392801381504131124391155235,18418567331989838239479334831396390,36348603640773332763359257603642919,42593733671128260689424696788293161,204715715834702797636819731746838976042,298441542800985743238490800279943419436,40972993098107530441926926997952046,36348613544294532688310568200705583,1644360053834154582172728832856516018509363,406205100536751204821541490021699862258566638500457797038415598330106028136003,36348613619248819002176310619412037,38944752108731390950274806880147014,330042799611146500409759303,180786690877116401986188172019386979913,63734730825571374427220514313614430063346042255430021090182000312907773441317714848129563175517022582312197854795,25111423198109535113332885581654124277511383157483258131879506,3268295909090913988742438032979,2416733410593332912086616512086,446118420186129790085994071,36348465030176330060011455866771032,1486468365370321746775119793369729260951129,36997581370494353021875997641021018,13247584645229734153762334567582472138498610780,36348613544294975482219330707953245,16714508171728172569941815892153950,40891804018024022179603245971543647,8511596062154764362641531421273727838668624156947709255304445797851577536514465630496198472668768,1229689590450555685912675159571792721151216003973847350792474496505365117246109600493918311942310325556833,223313615651038524262219882536914415808452034401227425291552653392935774756599677882635874,169496772654139063991693975364025587299,1229689590450555685912432311117166176458145871242078995528257144443758638296592610732501985387737670653540,18724300374935408427666206273764053110501933973054499012425838219736167796383549488129504920999525,7780118508980880667385316688673630149851616743428244704125374450284506408770835680647193553967954813133428328,435153122846080253677434236273871839221884134666867938048279994332084310546027,4415972265571236923769334239126186433024464493,150108592584296348377982459852396690189052190056062284165686082488856413333800271723585242010194712174,13144250228509732085025277803941118475626628276869793125999,666208714904648344712395915678614268384847722020508520690848897678053323171644491623785979428849433326315699801855600,204715715834671364975213941032007898737,350926333013140101358080030046031255154,298432375498538237910987583213830313589,38944762048520955651366955906537079,573444380992459056695557226244533579996996994045240404957480987044172440998466522236086927454219705685625,2308629782568724568009540208730217660192378,122767958524508699323326182013426423122137572169897128710363949908732000843808072683291327297406539387,20690355645787014686121191260034685,194748884720298308927348689736665649560902680286846,26936109643867417779956117622101632,36429743257668148644911480451044995,36835133924361464179372775253841540,11182446442734372146473777401552246012957926108352424973957,8032388858218151860399957738624648,36541956938209240966662420811063165305217582470794,121319088017330268441941222807873188454673724577419,1069699889406013868998261839502,1677031144117637729024191920768487007295119,180781498580257865092398186884493481616,343615579006593158382684746884321711761,1486409877147907927196495103754901710280339,2482854357028740152466532808236059095996052,36348613544294532526174381055448727,36429733317878731373643538887612057,169494825681491787930001050630033708699,11182308758318382635477956211603936689588514925269689833117,3054544020875793925599562166233984188978847,26936278010966315509361283783071392,281815159173355287554431527364121237153,22392612131991309025996220290668194,32291636445128713828308099138688675,66263839466624786077348,8511596062154642805021730629669694105153881527971456960484848895812819395603183005593257823868582,297767761579826788920968268414984951463,372204042496676520563914927684375877288,24015393153007870083274670648596138,26309973458911816350915357375796114938979361593004,285804709479109633116561196507926566573,169496124003323447108306287448609429167,3288099321908715335158465959601,334986226650931676194563805780498978482,36429733326342539663833956932294325,107065778460608850265677198616495065101089477778196250826479287,6147526108626500119588033140496078706374490572538022899691370819622585,1229729234503449724346897249582188620950048874071938486971866144376995363219159022504547622737629797684926,121319087369427323371008308165183199401885728609987,8511596062155189336300283208396335868563917091984476497757433612969869726096420223792707033011908,36348613611995264138558119378982599,2177945404801116462586411520497713007826634,2341268976410901087159471533793017685513931,150108592584296348317274056970232107458218139877601918039152567632787279495576115195569181780864308940,30830530399282434243902862874023630,4753999269073784576075235333839,2613538739339776390724860315835911124064204,1039013191181097849941109957472593041519347246597070727168056884793310605844630778368395155405,106868932620058592285278143606612802948402671092047824969373646,676059213352927876170373325525652284132788211773581938243564411363942646508180254099846675922199413865905076590516179,22068687851214777970012095779477461,272548616055607401835818414549814277063846993383001413780218776031170755053810235410388950,571203542558071476938660674784054444030097668105360101691212275182939885663459965224275098132526361122775,40891873363221060489675868712212441,334986226650931677818183599426451019738,36348613544294975211974764958095324,26936753373896624423361110571653086,40242766921589124632175881371555807,3308016377443467717804030367712,334986226650931673685770576361911228385,3320379804352449236725863482509539437177266873431034553630075318131730292236621797,61329823220810969635721829642886124428092281776385865524594344622581117781770669594196915428371220682516894324710,38944762048520955651369154930251751,53011559360856856585287904925659868458708321626127177141537484621258037229,29856826164950110480574959842727918,329669314667782341148691644515498760175,175401428183101427229613827673078337083423846733811,1119553376611930238258924976790311678721527968246208500,24015016766041863045010915011598325,297767842768886324823052407042049742838,11770990589345520778158051133832090484099959744360519997431,36348613611995264102502930590767096,112498021908509621475820009055347863115289884623480265897678843,289791906777793382988576456890967005180,29856945013238510975154495763683325,206045106079863439670147307086117804030,29856826167367962137818615896119295]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9317296842842480776871404247277097313060103589165998557563681169759501938459471687762687692205650316823467391816753681982013556002884760507883947315272454648524525078326451245272757957239733996394976104247613144756194936126401393241707025871583178319668173560110738616941320401512906010996476379529031506378811730344870277882970798936750527232042321087294672439665974126391472151055012789823707292856414578695364580806763142556373120538344987833158287557754695101999220980103378413416582184640013299616076196323761645194519012677151504106095470793065984416682510107202546610010076793078776224905469792933829744819455883925963587619087591228479545409324465274355664924106217941100612907166159216929855536181572727799862927762977043404249024023958921759984455655919792933692041031252491591961519917353751170966005047052502300054252640379977381396589688209075330500649115778701649032863893364142863922362230643896518627237673173214309556150576629171478422419302978043130358102835230344841539232617757611702894006030656524907854931014792124463321923803449876975147163305205895278152591193264208168003849354813311784677246525297541616973992964605544844590927831364495680979600329536370346293170197858451456350926131894836417628863888422559955111319402286169787357056565636001075397731664326941756981852686908669349564910398496608503891441867279665266195892343957374957756868935551271116784647704559620411182068445887110210271534150016710241712391366160213193624210565751817900566015568987117572892972395169411276636727372347275408496222613024543178817803318267954634010054852818002857595554435996481187030468989471842507929654940183957672210349347616239604255019116103456955362710956905435553155979056038764369533298647435615855074509848956423852988590437165371918439138812128700630557316205815789894946675619319392691738188866351147579204066539766622681129092692727151611758064927855661978593094153487299563973825790037625367935061453515263874054701602314242423491466347125152070326971063608926643301435495054948243407293426578123355512795774300171466375025982587099542830934233859253141438564066721721668521035483698613702324855691695487227354660875158608870660128603942866654055785801964429804089230473024285099813688904611745178971284446903811201527444089668122202147564598497536912671683627729823796273550012355621621740982348702921178724832021133788424901050473112143792193686111382645086228027738664735236504934551186318533389896255936334457788167882725407546644752406667177909489817867419890907607732021835480873197542063433681319739069955870502184102362998869697749496629836333938368138635743356403774530394328719099870221866618572802638671278287429886604783212862559850771047709744321760132708350881586543028670118812336540021866612171331280740956230811251119184950835708676222307963709149870630322802787237509729500370031379549259848899295923852254131540834147565696915605775334795203255087143689595270502005234626692433775357684229474969415090103578011914092987249178718072058846233641893520074373917607211148967533443500889850480042221442076914077996451384863804877036132555273294790409262888127476741387911072348970123377710552560842543114851988946340444573503057785505013396467953243483807523414968755925599497767219603707014953813636499291630542311499052821305202920584164253535220558306560535307166562476590706575451467578966737820477713423082304396762997647726715366689209814372155221038360450835292924568253195443001132816800662527298130435169209766)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [121319354978374359577964099074269142554329829447694,1229744545258523205430792949324010555478672897598955980918242764392310483711658447266659267400837442738191,329669314529122172874451501947819563024,7549614500735505621528542875798604100841877822919458419154095506364434,271180036964486970131713954655714940947,271180767418438420582623332003373389844,285804709479109633116561196501484115989,5716005690453829319751669583890992020991286682318737621145256043419674,334986145461851585454241032296264898587,36348613544294089822331010536085532,33207904660844987029534,26936258217225494326579274665302053,2814902813746090523622507485805807757531178,2249014550538211724528619796911770336440532152472847648597553795189779775993104943661679286320,9913353851761654352623507684466718641314741693560311717062014215021385379817023647823996534233343,131516961423640746595709135162278177589696930603686087690938875263526715367557171668517002434849544450,5449923915134967991215874215115429535720198171139707295176479219589350693741862391960178298686059125701450180,334986226591506927531586852682911717829,82526722840588595656603985602420879439305983476928528383763878870053174161694637551844576812501860590377530137045,249131587116572198574827554780046452050579808793105639798492285794420547826860792094465579263664281269951327356800755265154685439]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 14832767816065314776927365354167110237660536855320296792088145154217727855644609424334049086678807621130586465967206120485802283199544773858054807024082877292981268879236539807894154187052369924951729933820951990658960142012724502934030510449178885753918513701120656297541419508399796605326772572371063667629532252720433588492474982512989152795023798695981381828272630196962976011817238911644429595980521794573425694810409418361184219059515781374984154166111395449117602764925899432768203038988908655585188589001149438463296553971553059801549453698500945370497137964697710446772730235099339006629925447466916884561583737661312709073315373523659895006029037755826836446577113848761869436058861580489523910998111210360790676191530690202381265613542668984981211345393366940768021267306672243624755853295213032517815621149363429205742514389174965319221139098209944716224797848239318980730699151562311405220906994212550386311699354786804832653833697578165554677531567489677063220394692714080429925845120814393844461233712873860632900934968191105795496077662434519655529416741727584456908885161834152140194450652372800238192133630242537579160610980838460291800796099389154540682886653208155964450945875873226442250717938539951623390735599023306259586906635511925824764951755574878326228804493375838739120762992949540540556366233417274453709618709861332973978334131228674191848942113352382628225812720479323570053384810626190868382186021181535251903826354520513377090545592192982655310509947560131803998978269249055782386207116139854748060401366129992479715107522046596644868353627996064293817298843631589320826732519282430447362983288196617346314086287349762807806020466373287516221519949860252678644909312400599005533806089910307154474449976154636503612617248562971508483677398271959052245494846443725776791410116813149655792251233003568989265064435838495609025416432398006222782090238936682586161690034213414559888480991453143354401118900254118242839112827758376682301953194215645841786968386586014631852820289243963792114645478672150705207332994549627512498254503090793596060256311477381643711067926896606055106883092967386953808044412037168283979362994581779319389559956277919090327363426973196166032851782227095785861238153200525205902773848385541537902330592879627651100981015019621810693575612879635437138344138971698064651472201173919811725595452845987631602699503475907156109649177992286105028628730341851077561693868566813556149086234363531873553114317590913852333655742563999452270122383899156834842466694818872060342351333717329223840169053950335098285927570945842272760171115988883531416035287702422276276569465876876428270658069044775913806261565345008897685530907187233873646006528726750266336317190999862861101170873068719763048156013341482809391413200309658307698893917379774466866022734129392952727351461042842)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [10985832063390853475886201423884777994707982682161387346657,81210194753631472456691774951151359109650363953646072489956573132276831663016538493837118319691406326,18032285609954950519360568947582714728438154656486983455955793741511813668563449289723,36997254528934768401858205558512636,3379636413969702633735864148566667293703888649219217739709467451130849507541425151]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5657265751324219976452892656635532444413236481667383525203227174337253615664160795438911944163137787858689237756885073872558324760280594315408097887226683580325134205252738908592089427423172041086056050496824411177852455781346887410534423690357263155321314398629724876276029319498096350946447655512775729637551908479986378613351012124958858076466405383499919730877709658674277770420251644294426171917990089587441663573614160804684813855688419636862078730880374700466151785279684178536133609442261130119239300959998311228155002361355895257462363573857178539778892603298237700779249002948004410685013012182140562064823643310388858527392670977580104825630012177704991958698770436960685048416887747798999605894643309479024765086838553235046616327142977279246001201951961314500019776366429365449320820508009068046249491744978703555945176562135407707016300229676322690112691142427538678949891329758627681773081964904943107494724020787329492443325051744032584360722409835344859432453044690344351164450626869951508855556003416679407252434959728672094549699808199040088303642300328339770710923622348910533340704015849888091988733341309150422344013301580001364324925221274218264707641501569628571231809486394799906554233928533358169143863398238377663998482828575865680099132396120623996844724658531982563346098682477606093200820897722748408457368011963518199656949600282989934897557763065175680496820084002238889727604593673123946597382570145543048620679735199999545740624055733061392448601339855736231934534540560605294685665561445874629312839063460016427194300366127787188848976580871313684730704145753582634495480207461495296206686309587475337694290835695428325147352755358028617018478005092574464400800741244531372522524716797888242938625851083314659979323987473760767894967059561246823549986556737295628210139436073433273846712166266791446556713699967715331562170299358610348667556780201012834592595279184720537113888226970892781566581552299400372062227937408380858020051452953836980085733204392833446227148878347252307629189403817543663905935821219106308536505445031728826158355523373659376527559975908641417115714933001589594123902696404449186674467522360780424494150614887618321670425708736215992176432736141870025693581504367623567452666566099713726781258135459354301458712623478628883933288138344519719351878903327802975452663819018279093395765667139287489553986017662045859267270351773273643052750197314933549300584141118468172662966591397795557480881961344359991618853655453782863312841953998936441272652628102881462506396349054274353421010980510106342151968912312047852550833457094059232326130356652127035032636715735997966365166572450093834018403693754065411570169382283528910307413000049664111595915604164682456904)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [9913353851761654352623507684466718641314741693560311583246651993686136677614323546610976356932671,29856826164950110480574959574228032,303082807254490927408365843099301452865,153389468671470865839441568127165579479735532588403235707514747861383303710324140910754417796272626754,14986323062073815835366965577810842665874677463153046937471920503981849840836285688881234373418051,10000865737349224923881374833480344613377952543666677410499139371773173585627290706928054174279632060272778309,180786690887019920381739585985157635142,506646052782286946726394455970137815450218886815367313096240064156017702116436,9913353851761654352623507684466718641314741693560311583246651992550183090525430040279141583003003,3268310416200443119517873315197,11419337388782131768570388366828925458493218179,9913353851761654352623507684466718641314741693560311583246651992550103856314301856882710661930428,5449923915134968011587230567683523447737922743530638457326648871628355968453451262638779419419989167870942693,5449923915134968011587230567831745463813939181907118486334470290353046106491005436432402205769131818810973690,24097285315337684024421934006705663]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 26543248865365936956081923873051004511810062811160456087696110587031790369939197131950375663114477201082670238937351192142227362035048062309896555043059374661591673848115147337956172921662352768746445333937610510306130814328917097474178810428165231780536210586688210794278554191206919645595147072376223003827238099459466345101465470403882136325770420081934626910226871113340612987968203271967516552816150809562739822006305869310852391161154582564687140507863906851704583512640412043610402821956441593220993252867846361654614012543018844974458824340428330664046959069997819215135490147936209981702543204665666965160581028305425103344678655607844796006081120082238534382312685173337319046839887569518854657690687722275866222967853568483064292231261728593673299284090588781492463120849549163067232713475643848269851586173621609064176760068782308503916796688051275960095186998004059504049694131384790431116973605392404473508992852014108516146178625214415550790131885046671354647477953602444329977800033395089570748350772813257228280469727939625786937736170512653883806495147295093850163295084362806105485904547071599265741440312183615851854338200475893916552738262759896502839948640537242687677601704255633145364757067866820490195620391997067901451793862463257704195829116978448776886397836758994512405294474473836011258832515188272448847507849910780227291957221763975500847837991280890054862191279895675494024685462896009375515043295934877637406873314487292007496625782741375237912316345760018304070239559768823998408018943350342278200999367711798196526835433930690626454215856539728627725491901717192979104389749079265390516993576129433685142537648793988978044303788459630030083460003125676655889515234983829957674202203255149760814093934315774809871899368122350231151094162960142244687077213588652283278424172237036871544311954925830269024305768550790546618632848762242678324267564298082649632903762187975425917079219966260526063929871139958661989532569767934320182904083466959326315177519474600021277223527542115634748961952695837201189535473967605704202144760444254610451454564308677301120473569886764852863842270881358552764939060344896408955202027417257507796037527274414818445019203243509665290855606220776438528075513633924974420443147202303424335636468310703228152768902691730122005805972682822700805161555968238089015567018027140804048391538132418911944342957863855592682143660907161933149029620949572651768744956281708593652300823460476050145776646885004062597895512601010825841451324390393168806031594101368709888904170858471614070573502537409853963159553598877116219099672199506557754705865762271183081109283776895365715404213124610595627825465141102883034208315611818424386699599468167922553483236654267995295366616275178052332559629180989502099991819930044789013109855092893)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [18724304450996775636955319842983999076016195299911491420991579207751796090377792084604044166209116,2249015048104296588942690392452107137889736062603373069575691879197125831986635791629081288333,5516518345920857878089835912849,204715715834672573900997509266607873682,303084186705946492017031807291598577302,204715715280074227375363577874783805079,353595011656118440685056017081438379672,38332820853848377894456413829764330669875042736291712258341119805333924117316392588122576124424085127833376104093,289791906470745565996116862691509182112,40891804034951787901651199498919586,38332820853848377894456413829764330669875042736291712258341077891292638159092779586696153950363598656015968607908,38332820853848377894456413829764330669875042736291712258341092865107886527428216435952442164489463909872824327845,38332820853848377894456413829764330669875042736291712258341092865107886527422899280540769548847902527020559605415,38332820853848377894456413829764330669875042736291712258341077891292638159097432046980295693166716384989256195752,4679299420635788317194386453828653646224980802769984406535776109776933368365671990753112226629820695084900009,38332820853848377894456413829764330669875042736291712258341119804968548707983666858670694955533845111197050969770,38332820853848377894456413829764330669875042736291712258341092865107886527427552227632457176675305956968035884715,4679299420635788317194386453828653646224980802769984406535777937635240054618432417917683881509680388323253932,4679299420635788317194386453828653646224980802769984406535777937635240054617621121535956256879983488353279661,38332820853848377894456413829764330669875042736291712258341092865107886527427551821954549706257701951782852337326,38332820853848377894456413829764330669875042736291712258341077891292638153646267549419194522590832485403616976559,24957435293893301885103542560066740207678710754196699021765192291057906009067201968144417937306325641301036133157562749132464,38332820853848377894456413829764330669875042736291712258341077891292638153651584948249495360551617256918993706673,4679299420635788317194386453828653646224980802769984406535777937635240054617621042300537531078561335271857842,38332820853848377894456413829764330669875042736291712258341077891292638153647597101963243657833312202215080959667,38332820853848377894456413829764330669875042736291712258341077891292638142759225974491107702793415897186987777716,4679299420635788317194386453828653646224980802769984406535776109776933368365671970941233828587809738653277877,38332820853848377894456413829764330669875042736291712258341077891292638159092779586696153949035397053911056621238,38332820853848377894456413829764330669875042736291712258341077891292638153648261715961136115769764105744952696503,38332820853848377894456413829764330669875042736291712258341092865107886527427551740824911290322818653889740512952,38332820853848377894456413829764330669875042736291712258341077891292638153651584785950600823303536749665681776313,4679299420635788317194386453828653646224980802769984406535777937635240054617458783023708317715169759945924282,38332820853848377894456413829764330669875042736291712258341077891292638159092114972698259073247305921123103907515,13993059674162261238032779131219553029322532354966952199612738949757797933646063701034690570716981402729153389578720050742963352224505532,38332820853848377894456413829764330669875042736291712258341089871952533273739039954805904761246529599963144494783,360820133009094493633250075275370495198711297438803724068634608676201316397558311274360695685512345127828971778301828819968958144,38332820853848377894456413829764330669875042736291712258341077891292638208098092883595434431892659855163878645441,1365925023934465614586856837162196759098012636382007560872080406725577245168393404490956743074130231345621699274074189347213152145404949013044930,38332820853848377894456413829764330669875042736291712258341092865107886527426222593958764789056596542618465312451,3644632099622890358545768160969,360820133009094493633250075275370495198711297438803724068634608684433258386403659563894872498045043673013256336430913916198035147,297767274564311812705121484557297426124,29856826167367962119804217386639053,4679299420635988574143062955911075403813981309806262152834775309326139904610148558281950913411151552399384270,29856974723795764439373782738968272,8141586158628819130934744450660123121291832237798641999594,1142339819045469265921793401815483050240322605870621771457506602879873256436878195178132225342584842002179,8511596062154764362629769409665920913948831774473999583812643955991461112789407939115536244383500,38944692687610243103752560550125326,36348613544294089822331010536087311,1595382863628683746732840535666752228087485845148376848,40242766921589124632250649773776657,26936278030309866492907713909137208,38332820853851932243764156870257355647492862808648976343772268612119964975128980871693863863126725248666027794253,36429733317878731265539546783621013,4679299420636222197725116805451337359313093604571408245089388258315425410673415610465268268236170557107838888,40242836246231619959596417774165929,3654455818140601883448685207468,542829093806449887855222701,36835302284205626273263096877391791,2091599010592977511314385551874867167926577647389124408004085133931718652774915370083743247022272565951690565159404512205212685306451836372397997424875340421404186630553207904382590975]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3408006152560491176734529547196980413771703966384190526116318042627391575115479307562650300611312469660465855449228075057232397578588489829904941357174038817781785905340036333628151919051492586287333002740644812515468630569679663644793819889301045573863389544641942319866884389389810083878370602712524663569641161329866065143604234781389352771634758553689552163508013804035925750869126629579871285129386532459593060979369597280635449050113151022195625061549991037871969578321787063045976149570040174471919349287505609137834338231761749493824196159295890268265366393404095318008718363984584270406340088326844791631297545905091226673648786135033675105976120006089652190478037801774971281578494129969275186829954405627790808262961284914090024981812341935086974686708708940963814604092060697492686477290488491646414862941702129047470280559354650933712587761272439015040805506338659254290992139192343663172832343162290752772398385618457561778553730445234054915314283642226296973900894207366622293430432990499485849050333526458687145098268590317678924100391705810658425057368332002881224964536829741723763252350749696481818339728139247495207232699773561835031012571115233278596880521595681431939448301893996628625088380514523478453247358277865194195936814131050958415715019873830837333520659876674966179399356526533738053463314646630579187182593852465244708769025125996187182324641867990754449794363391518115580628615235552758791054798559610008752510567553431179445843047595133814337676486845973279926756209701523844582535511737773990078890741321939506959713505685001348385702095171716856432539411808454685629368738290024890445459708338699553929671420767617487165264607893477503264939893951921190041041426511750293386694357955594891416109512703595052036434709517785077438112232234587426637896956706668519672944078236199421379122559233085448587531197338310572353495126727850345798907831910204536015504702874450389199206098048241920344139546986700382636529991862712928172617773184022812601439504739050241727425755835680642389349040445857926868147090097925282470107428904953364685735855874212655790888581923812776248749542845673104348914278973812677244632611678369508149501279776847385470540457063274563901502094680229995357148077457971986039862839001084817492636752890307537607901793369981170619301574168862010165161203393559193260796358020682311877259395429828352008260454539526733605977376114142739696861379491998199750595779589448263561552262121166810608803644644087128951096809277630732946135410349969047828219838568036157983517212803502640845991596032294302591979461734705595038562404067269968913448961635505922375226127168198102953465247321274786872159191846507792848888717904056483342010495416504955191034095251724636627408161119848232997917352312858220722451293817359083530066812566174533089167757627296154705263895951210423112022774583996019638353573317056729496752361973354689903790642049983106173033356884505241004370144364142814670327885682322858905826626590048357525579431806375945608588625090893689172237785041882299972778073559243757420078170976)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4446988934242293590981405941829,69726994941171829658663071003983224127068829896491004590593179296788430347680737390647757108804689996,7339766774710786916783191543551911845821534650355887501155639784258209442839041178651678831288245481747095629,4991224191936953688893710036055005813745374364284691779562599453830743469189626574857161644260896017741881422,4991224191936953688893710036055005813745374364284691779562599453830667232647156326794606889411373623001849935,4991224191936953688893710036055005813745374364284691779562599453830667232647156326794606889501465409442914384,4991224191936953688893710036055005813745374364284691779562599453830667232647156326794606889411389018848993361,3763492480380742175149576855634,334955385490206921682266297265050481673847658841867837916584466233596526389575864318741205602502913190020607408971859,60127369418430766422287905124777261843685324577858321063603879940451729574160096192313903566020124958822848634964,60127369418430766422287905124777261843685324577858321063652931770380851032384269221768863071686421632132115963989,334955385490206921682266297265050481673847658841867837916584466233596526389575864318741205596456955854316560409796694,334955385490206921682266297265050481673847658841867837916584466233596526389575864318741205602502913190025006529224791,334955385490206921682266297265050481673847658841867837916584466233596526389586756679499796240330648018749588473225304,60127369418430766422287904627939774180013912974937691807302488350207194413650572607913241811739170249182739013721,40888108580347524619417272615362607626202106792220195058176814725780825969845504629111323159110287676358432759898,334955385490206921682266297265050481673847658841867837916584466233596526344974373921679959319431476644723884397011035,334955385490206921682266297265050481673847658841867837916584466233596526344974373921679959319431476770837867297611868,7339766774710786916783191543551911845821655978343814469882998557979286262261911725969918250175862366651129949,334955385490206921682266297265050481673847658841867837916584466233596526389575864318741205602502913190020607140536414,334955385490206921682266297265050481673847658841867837916584466233596526389575864318741205596457988944046681302868063,551688214137298088192765067512814272462932095283264143255310289490392144136846768626353608003025766733432775766024289,67344752700066057096963970862687423162571636998004587876369302555579129587638425982377137599695125742217077039202,24957606776349820385537224003744302047566261424625380755276387026805697246217570215993159019494415821232094709194553454338147,36175377190621843296873086366920133368953507520612,4460688102808745235149595802857950492928090213,69726994941170834587238851902350395999767781751142590538478060935417466452230496089114643900724060262,44045426392711730179840097079512999902186437675635220223221998129419106005561317294217147147736288351580613812559200554950760,5376638963954068625468761850526489245872367880328000612778293119483704889702387695390621055181276943607819004703651504233,44045426392711730179840097079512999902186437675635220223221998130423981736621540474102811632571865319831315892316219449122922,1341043953006007098719740008198173119256661470361362540,13720589426028859495853630526298618731602294939104304562618862300309650562429058189031946096277956693560271490246049845968027676932415597,166738894523250197093122172505150971569581620652100532333017627774118316060594898009149993051041288006057336337167259441798480475503437389936,69726994941171829658781659293459337495312132212830353626231095142740339528971985754870350441418432625,69726994941178792305626765932378901498119654056987452107269837601718023758435386732542530568878923891,8511596062155614361816701539531835675750336080337405161593894842776056933622485277917167299764340,10073617124970952158623290536560049240219113424892955414449653937506192942105524258681266008190606756713767029,157801685569310737515067466594182095770012945561696496876471037815835263062642815679483141511584090504578520433073252164024274853132165554294,60127369418430766422287905124777261843685324577858321063603876947296376320470919711167366163072500703473000620153,303083537579696609788954856536368488608,1829385139413307597090694040258465317749024982141020179711012116449995530781438404200816025986,303082807254484882779267769953964794243,1005715116232775264856688083066654017949907690667766329098574648217751678626795456830069322453661115326969,122767958524508699323326182013315846882777284095645944537191626243722903664412065056521989169749271039]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2075051447877221218171457446353201982985843671876336251684485186631632306410722485959826527505575425043268937398793620236261061596339113641420484508010050509323257360410941202085897181266438929111299975150971133644456949977439247217469050663540449154504166976761292961259125039675680514752304921494852957753999190854251556960367527332230438684810843888610007264922661630863254612427072335705822574572426999385057433162119994656212343984799086290751017551661850921816964112288892908104635197535398640537069780930480040230268752948303580707128737118420084779057810338132680545109829391569603671261881481718331093623690307569722845161300992712584321328282787524733512613672880744722436121013298793108883634974057315677621092574313848653044469321851428061207739914797559532192121419929449116645112488213361416766589959786620207666238991779031987691161303865555285412587814505312812080832011482683394117884114132874837277458226279620819259974808028822715933425283186880770370836294246355170191550736360538133792632365284135071717475888389157736492199953552212360817337755753186987783374309436402390007120620633735240455722777610212956167304020888555807662546910578882186174046350626919060225020366940895660220214731430868859430058642210971531675440303946001329776611470368826526145380434645518934399672321649105321532865682926945307776832247790242353966121395067931402763752226830718840352482656880447006622881586696789105004389011479321771617677517057070953634493312271698669446441786718283500127409683440238647318629435923636456592194842628709474797436521436462236980515489563552895627772754607849125334277569324807204940761115625899394637299818371429757917445425979552566909808277374529535384792212157897694298323720774226050114697531761875673077049824590760859885083902661501919538265969601892039380441170765227677653032543069949414203023930388616778440984321980264278535447243638673017871741220345805470291685377021938661851270479148819747770273993955723814588174988651003099503876019381842523913246653404719042935135883277514667168628448461742396616318728347645395858939417980803731058805070503707875639720102441499258113927841186992182504299688632157317698223053525669249429803749270078678956048611160585064671102146675835517460863777543536519665136411893918725483201147204610879514295019331858617888296400395758762226298282852203662268647203841654326567585737535182728349002745880235525117569574011315957591276721174810237416617449021822959229400401014861453234709118572869903183262623625187581506030668882299406401621853339141132060110472814334210333115393500436050032204852780499990123780109997058442514677119157350215745139637906539955110442308593435918608240379214586033457119855744735140579881064114159257773546316843111593842163571452092530502065349316855333055211145092071383374997816584507251967548399152525670882047955425508557522009755493344365720499758571013480074966409538098162925900191614765770050969902698887355423466472449856827769478571361340)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [16414992865384680386298219078722898397281952289,6770979117945249181903707050809425280686999731427955211693339422583161431662489029489714470198464863128363557,40888108580347524619417272615362607626202106792220195058176814725780825969845504629111323158372255761831353754152,5568567401268523104676451142975339235287700301300460706772753733869819362429703836424566660431402135024012083180177826350,7780118508980880667383824597369737471128990372818597519470612104979723816554138728646281126892627660976005680,93181836479570497475268013209216162269107357229618,29208918073456638319475421128958516,38332820853848377894456413829764330669875042736291712258341119805333924117316392344733660878980528383802422174261,303082807254484881893734002214568206902,2482854357028740152465647364524919084032567,211377918715251113651184710342198556367298755628429466748836519127553062897538925982032451,573444380992459049732363886901954687610218520873771534798420932564832748503787725539998276671575083295300,70000534789118536344282701038057121460515948157006340364084169216382277768410292857774494018036671045,573444380992459049732363886903764380716317781023347227263556866854669048885162578257854331823249049100870,69726994941171829658663076432952411077273581701253864023722718102029481666523522493638394043661656647,60127387775379220858506110803679191815745496747889904034181830952039335885820066553880434636947762139983901729352,8511596062154764362629769630643148457433192941568873581044070296348160678332605318929880763703881,7339766774710786916783191543551913656066955705240543449855819807632419552372691385959918007037488885437407818,949721497678330159592752026038872310710685184426066613506455736651298138256678787637856267201486436541005,70000534789118536344282701038057094485758936521453561822536588572689279005119986425002902747871289934,8511596062154764362629769409773785386801576423759352480635746002575854996668965267488553797001807,70000534789118536344282701037173657473394602853436591871616710388779755557712922179974173667230851664,70000534789118536344282701037173657473396410781342015738657585804960200238109965675655859095419855441,1110983119115132067228796997927880078160850422233728865542195944060570470021483243109718026630399533359699,70000534789118536344282701037836238602661638480255649634943723758210843518010534055237701972709712468,69726994941178792305626765932378901498119654056987452107269837601718023758435386732542530568878924373,8511596062155614295120454825729843081464945616885894114155033087191248989276646334475359416853078,8511596062155614295120454825648961595958936376295850913924791637819832573273158983452185237496407,8511596062154764362629769409773782093181064853793905992050983661259583332892636821752002493129304,1039013191181001509110079273644153107077589469531834646415946434981698889877317265283101074010,69726994941178792305626765931937162770332886266630627022914051770573128642089323586806068051596911196,8511596062154764362629769409773782094988992759217773032926399841704263729936132503437430682133085,8511596062154764362629769409773787032306133744965394635604928559926359979404830901068417145610846,8511596062154764362629770072354914652029275337393248766773699253219134897237344849331431086858847,70000534789118536344282701037725810666050306600642441162749969879689847870705276568752732571592401504,573444380992459049732363886901049840962804138338887558113029769061400992288593647189984166095460812038753,8511596062154764362629770072354911358408763767427802278188936911902863233461016403594879782986338,70000534789118536344282701037173657478333727922327763360260264333678422334359434374053490081883333219,573444380992459049732363886901050061913051988097024886478040558284729076748587408633440014296513261970021,19535299221070966480474747032043497680779903086264937890531846859998710296135948281594602521056391991872181208348612116047692338322055782,573444380992459049732363886903763718027322397840129921003834508887083346696056701975039021532771820610151,70000534789118536344282701037836238607598955621241397256546402286929065614260002753635332959173190248,70000534789118536344282701037394526836465234568040105241843787688166536301458844899439468825509208681,573444380992459049732363886898335963884784513342271978895763571990107418263380523046783279412748589572714,45397310339273284416965075361319618232531612277032625106974601921483489547348779792508151275352245555040899670635,573444380992459049732363886898335963884784513342271978895763571990107418263380523046783279412748589572716,8511596062154764362629769409773787032306133744965394635604928559926359979404830901068417145610861,153389502062565586017937984679614226136675931497631885189932989791436634485326431512720750190871880302,42270492671591704640658542677893748,8511596062154764362629769409692902254987540839833771987665340949683352296668510785994119851385461,334986226591489999765774822905111913079,131516961423640747020801361394389437541024585640875658881526996386764741474130590656782662244810629757,1131140821794732306615783687703163609047537023460029623201056204594267449143287616583489689877656592196223,3644777172049409687353820619392,8511596062154764362629770293210794457514732870763856911929167570783030739956881850481083133567620,1110983119115132067228796997935118298539902826542467449869051740447210524132266549605438283655571432383112,492563410275784838531382514708103376347087312693735752828182455606349624159251463330647741542032909043895363688309387,7339766774710786916783191543551911846152993722883095832947483551985742766534987644773330095471604336416629418,74556815046993198241716565973902954077468781543876640144532743125616290091606527011183208587239837336305531986653,8511596062154764362629769409773782093181064853793905992050983661259583332892636821752002493129438,69726994941178792305626765931716185546081415405450401808036699105710621366762348902216684710173713133,4952056379684330959547406394094,4714342874379803979978128138991,77713256278241229632724328373019412215452809159081257866369379447649433902938378052939781157611279619597801726704,80569084058894210837837936778715246040741639138553774829149445269032600077477741920191639139647158362484634657521,79967857157704109531498229745937175761733464406033244942248378780320354567048402158664932196060657574508459303666,78915710080621432245403742438575552773469158624122317640171512425073924923797057575993195044784281195550152434419,9853441257835905293508650334095430128234092141318836340438807603238371180236887326087768894038687505956578036,9706657346412540716765557796796096564023111982012066348519601917517608116167224298371287706639639462017082101,9633265390700858428394011528146429781917621902358681352559999074657226584132392784513047112940115440047334134,9780049302124223005137104065445763346128602061665451344479204760377989648202055812229528300339163483986830071,9486481479277493851650918990847096217706641743051911360640793388936463520062729756796565925541067396107838200,21073691127130314086315473548323828686648714362748832827573405795442184048993005301238746109782042531407025733298988905505529,80118163883001634858083156504131693331485508089163377413973645397016491198071241781761100262338346750696763794170,655096685835912065282033498078717343840120540414224342566898718968386902642539253137441197548648564332156533124211451,2572472061417274668739681829629373618975673139983988382272144262138944470681299469566500195880167121007695913173746033404,79516936981811533551743449471353623052477333356642847527072578908304245687641902020234393318751845962720588440317,1708137167256135405033298233791449344399723187862176782179289422577856193072029260380211251248334242432678422779257262391729649197822,38332820853848377894456413829764330669875042736291712258341077891292638142757231483321656801440733615610902192895,314022468434725911711386942093429396847616350095701706820330110085469291308628092551685373498380118092405594986226432,80118163883001634858083156504131693331485508089163377413973645397016491198071241781761100263371382433223008166657,5376638963954068625468761850526489245872367880326564968655029068532605713569050665220415705234357567668933706760058938114,175401428183083481921464366653289968014589962920707,656327998529549392757417218081846831771529282266601637302037734311975694543748497970946438833303328714699726506795780,1191613929833533011846217956333416339184842473358411266539221685766213864531583623760974566701604930691845,5376638963954068625468761850526489245872367880326564968655029068532629660639467408802610847342584870603357417074659009286,5376638963954068625468761850526489245872367880326564968655029068655271208083684080010779253617728214599658674670996136711,91052823015155026116368034973180655253739626392665528453872540851815239287323952465980862260008035080,4697656369090224584297384982929573092544499639396023114161654787212619276081496422197444104410506848133817097,4337688096481496281369752861001027965470334500107768359129295833726012856815968067547821079908205859638160849718088934160,1633829685685196928285573481078154397893571355272201212696605786775050159998515960773538325360,11182446443465256829501446337271535702688162318627585139569,2029766851774149928744394279152045139720072965443157378875817828499690571734766034816175486929436406041226287828927745098543104369522,2703717867969429832326157804403,32298552723571063886619654483269459165114004944555566603837765884761462484148645110649,8511596062155614295120454825648961595958936376295850913924791637819832573273158983452185237496698,12176887524888820518897852535025448076375925641,41038415305645049946002199373678608709722345466258783426941869878319441987793684153942015629103850613779508339595,330042799737249488999392141,26936159154215434277492537510208432,611520041609481721311840405666189271151336289574637037000124508600248245288846920099529424933085700531160,103118622825044332853713089316860275887045399930558714055368676480605160169983990157793375634805426030228278185669439000715724038386326209854063329256447]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 387883217522758742873487988181302775649901488608067061636436403139355698751958974668280162030144122481787284026794611616710428288383876298869161752453495009801672116879792540196477217979589416509531419665167087438305080400815703887510002938139564061408494824431887053022494884819192038904590317099616589358693769164306489516067951069577636641480813359664356327632150210343892155579596971355179565358388784828662201456153848684083483969072303820640809371628524276688568032974542617341138574112436131044888492913131539405148159312254046202203302149155685150672710156647472254899751763367833842010093063223629036880439821975328372332091279617561941234451422802361674434012301040915673651276622444167110162556584205557546916900490955104595229207172943458261467895450764980670496801115538587125510201809192874288639461309909489619081698792809291094514877954795111360563428501490840971909022948905759551486474888234199166437917075879166261742605972987962263737426770174336014610168506252478085799745217852896251713604535282707033912429528695423766684548887891459286204995851689869594488269320977048329783549300547517901001311712464286908691331566789377870206474719291952336301473042477877663997754121639450679775469125794819336924314431136592312349030928548114828029581189221096791055620842674170728145003531521843539611992894560117172410603296754749495943520519017723089640292764342490325928464833144376569862076012626224362661556842995233341022154678986083542190154358383285615677775371684495694370726568906616534764461713984910940160817651392569163506921493587715301928856975574826119561746193743882377542544611084700285262516700500624199724907034812401652726172487913253779598098869275941586067251012457888665174857986733740898162792427463372598847481239791540060034019896912490590576998968526718238612337955542093815838449822841136927063372305511346075767967225705713003396450778072200348846108121963076374880665255522405869480027593055440586803452604720515414335298796244186960530965754630290315246958247866477319919314341644751032927863362139166462982894985501324021643965128516757907110184072830495888492904012568690381875398000396104629030258891861936653959445135577691618242474904587229107066634780898902404245038069887853331200635501412567503236130795080491580330288721990733455476492365519183642170397352278366494089691226410071217770282135143424809889397593275231193840859797347395973998345163362295205987828445869831911228983302280320301407296674415238541987154433801903617575652119876077993399863735317485828325259645065046340926347187743488082308175941313168937790409959963818265228783145360919812085921441963463386177843672113898286006577309480541583047813419559261224703372377133731332673954102063667165847053031796679466818933448002532144132431426088945739802043232700267509111831145512310567099403912716804126048295633678615897564517942039814661124173754178309710450533800894109148918103508872509774970926218073507979315220909110723402956382950209759227405569950993420443208829179711852893082074743841357260127616442508785510895238828390898428667758509074779558990335737743556271378324537215131693237353135436670201041287738171425810884117408242340654277338979225248792774637897412920417594620038501750714185200232830676871316014661565938963193734)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [364891909147621198474514203784750834739,24168801814300757705723312441651616510273511404589405043553601738286828853655452902096640530035680494989743257956892221073046645099308300,9112358713291313071725374544653136598338727497676566794516511389616771459146561650626298902586705,571203542558079628564253626415271139713476269751736232815761448248171175132847077476320954242200735163755,26936159154215434277492537510372720,8511596062154764362629769409773785386801576423759352480635746002575854996668965267488553797002617,74648442579282436683574268269798495013590855660966435180679261313046972665418410724418800159232730583,611520041609481721311840405666190044322175011379320961843122822561887848594191463762117842039115259946476,6818679365935173538869741593671766537839887216507368052976830122215798335391538432563489919114872459109172032470262383390653961215291343471382734335]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 14612631529480437441393813271638309998925241532059395309307295173022008184330884649207543516454039110414104176572439280516477276720723459849612382914817547180179105377183165574660474972895167064985173153310145949498789867768485403285734584703382119503424130981105634402927550374589670650072062949881684877177765097535485272187872583703511347775271533942913495978005774945059265011160545014764740907262163252508395403030728840748228037234254426546138717964245570942185547846916234348720954679636678874732300578617538934240975070549922982657119395401571358881313286797364335934918399678357059622374057703984283846367099999542666032378761517941734501481999613774122224293800915591620475642688850362550716764378726980142886966129255671018314632307305184782498634693790384437774529808953095006922381870273898830346657298326941417292164350469546050841899336842353439241098587195937990531578022398950932556475008581953083788224274769911499454300924133798631638195270840690950170619501031592555852076257613183535802813974912224134338227570749115154689718337734188839479538186801703244407341482491677766647888916423270695239588323623328658558688662128419129951106168160025173833149780016637692351627746714389866830117838250159321125561274381385868244754318658126263749320823990952567669591554145218239041936688757685537355633293419327025768403034568808882037112606967276412370874411547148754695245974841422276332300604828247469526704559845938682000450966225819463921804023287665178538298274325868399515978043603198932599463609395894269189948620229141356777308111801486064053673603391335949930815517621247650886130205174500880097977366101322713098522415308881506424453800798710771728564729025447898721582259345678078621884486923686967503819430397054429683874457774752261001379973833891464973441714050679530428376235492049781189805205672820618401079178570046643773899042865083967004069653893750701597433725217773049316228532170552371415900079453607668386152482409279788999161215237359858359091179600656598616839687950934808127690958312770933707875697268724883746711894966777504515930288611470857269722715230528348079326556888650270403568997079611918905470380764349436612440523809502515393231987535617458163458932965776501902779860035337075162640083125153805974728599471097478530111164235297066878609155379329049886398263646007297846383245145412155218399932429164566716406311041802624886981851293055791729839995369089790918756309478850201399600348256640298334091921489675462291007367998856168145076573305568973348961855399741059808355980929992615187415059041186773317430105913704556229842570352489707412042917237497433471898341148486000187474007450450575413718322186863011490612727208794517261194015478565283561362923209561367870886455223770635473124238580183334496231450645832183167538082380360)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [38332820853848377894456413829764330669875042911541239023972297507891331849574121719942435981130243164269491365459,4679299420635788317201846970233942867851325805332373497231069227178531226120039643209207370046161205313250900,571203542558079628564678585233635272526685017387905195355498220056239355889792827619461335843284772300373,38332820853848377894517530380156459973438060997282804693800343285256240973528365208818499157798492925080081901142,38332820853848377894456413829764330669875042911541239023972297507891331849574121719942429935172907460222492190295,38332820853848377894456413829764330669875042911541239023972297507891331849574121719942435981130243168668611618392,38332820853848377894456413829764330669875042911541239023972297507891331860466482478533073808865071893250555618905,4679299420635788317201350132746279196439722884703117195839478982643370716596455242547453089091451565203629658,4697656369090224535407525872163914928023495836915344075182080814784842886090401209740278297683342366366344795,571203542558079628564678585235445517947739902043853895535521594266348889540000135858637085086688462612060,1674865130926685626718357263581730699520442355698723800245019549920876567140723787472412520035641975564738400433421686871809641784925,3046561925524084702771428535164396998007655121361901911304848090223234190022009669761986960001334387647850152887234700894,4679299420635788317194386453828653646224980824162748904293493348131260650400845295250995228234093978508699231,38332820853848377894517530380156452562744349809046297585208250898935641496692447848816519918667748990416534480480,571203542558079628563767877664630572048947854512054309606139324799290821083632496801272693262523799021153,571203542558079628563767877664630572048947854512054309606139324723054278613384434246517843740129058989666,38332820853848377894456413829764330669875042911541239023972297507891287248083724658696152909693697867546479404643,571203542558079628563767877664630572048947854512054309606139324723054278613384434246517933831915500054116,38332820853848377894517530380156437729596241202727501513677525320122704193404707542316218967855265465769459295845,38332820853848377894456413829764330669875042911541239023972297507891287248083724658696152909693823981529380005478,2572472061417274668739681829629373618975673139983988382272144261893745184142757197783985720787142315502793099120901989991,571203542558079628563767877664630572048947854512054309606139324723054278613384434246517843755524906133096,2384669249873474457296473935565034476077431909083778504551628566503648421645669900098665036325075533367215802872387612647875386910313,38332820853848377894456413829764330669875042911541239023972297507891331849574121719942435981130243164269222930026,19262901058964509285189956130964499409118574369459128841534329106168496130630427949878283394742397559481642682860566080072765855334770283,38332820853848377894456413829764330669875042911541239023972297507891331849574121719942429936205997190343385261676,4679299420635788317194386453828653646224980824162748904293493348131260650400845295250994490202179451429693037,38332820853848377894513456308203783590571812917669478828788053278102015536330687969413355971463533812513809475182,571203542558079628564678585233635603985757544596236987199265947589563051836258949270725519202139441833583,8511596062154764362629770072354916297533832658599290921742881810569639879973210482911294435469001,34401432907374064148775029999183633,8511596062154764362641530758557784027751573190368100602641829266940600442696094362477328364316523,27436395176856734131173229066918963590208184670009293357322363932580405231772677099623799242287956865712501377174502692202350,8511596062154764362629770072354911360216691672851669319064353092347543630504512085280307971991426,2024940593141418256849115053252755004815453286856060972818744753051091369553076608360750622717,2572472061417274668739681829657898588149986128118215117961181986897365969728437769213748005043527250404081518050434721790,2572472061417274668739681829629373618975673151744785040051249653224618315871938192423063754302650270080459517935375984639]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2089008605301790499657640308917841865949121998410835013893640400420350073326400902984766651548004211439765770252606930442403361998356208891385554987472270433144299440780465866283348992876059840264174369455174715768386445865687239862855894883977923899804921294326727029977674915231172232221255927848281390773021640953173757011312863910072096458755474861401146759002587782391673212563615904396967804380217696902211687228303780003520638406727696493331018527848257220857591550789726244097520997603722239723523631001722119397741474588715554280158172699265070010229745048334996682238635575630852810534422464667206324841531723850327784621504525931010739720528483737307341747186368868235489503461586633793297068738789923522658664459141195271554223135694462650846735937719830186884049741164109872818851718436361201198031158444311912257786004634444785468874906823865456768487671444867879194220748048674776813808761024176445138209132021013155916151231865636514160454515192322490652449137874189542745696540800273268768885593395746591729274350966149926664290627183775999779774053377334193783350168682596411719838383061719629786877920603289629303238815788792188115855089401055908835084888653180808595159019615878153490604116472538548668670318519973105921409912293494067652140318853092564432951798164273185112207808875859138945805537301835930820508018790555841002443709833058037370395246371868289139954593660569279488893867940873130468690374685555589617317139289727559929591368510063175096191203885499250792795602214285838406048711894363285764239996623462622570565778881159959087018201318778841282335659963806201077850644025916783016088535630737152955557494422701917071196538857767920434698648261033163867795492302927610997934054508996129286014999746146782949149148918445997674540724062478359054343194942755659679014276871541025957855879557020310755664003500601795733733893222868873727523875121900190231588364796697700173651894192718488016120669555557879365357466049442500476559042432818340024142055763292568730931890892712255652615843687436561366621990652113761346637142916118201517578898194504605929599690384266542496093180746883675336226767069486790802189834358835656980554606919318156040863267998820789810464578220029289029463733440511344081193334804910681703317930997491471498800733119151921402372547203425362022166571575204573772807113012853613882826730406447008747217208895071038974508407912434283016363140076055846937581856494216202204864367409432078045344352924864034513431126077417468243085784768809816524816264027598713328088999815417744749132707330778222666078810699968048311474334372758153895532137137715586118590959860246374106821397169713956367342399683308972709981942816168136947746335655561961516746290855077883429563521599189809366140902570232439024995003819786909378023054423135273938633019698734813132933388482814527316623890152713054423347565134803925916614695951344844697666277921332943460699930793904)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [38332820853848377894456413829764330669875042911541239023972297507891331849574121476513906656053192022090483607553,7780118508980880667383824597310441969673270790168164462153663636062981456822837582165535221504683284241688580,421295773395142802190216546356938808294835485081749681136590006283,27436395176856734131173232621435023093795206041485873405509433762623094931370654956974269729437849858410435669776582836332556,314022468434725911711386942093429396847616350095701706820330110085469292379091088658760883910637209007869278761887757,69726994941178792305626765931716212514255605342696231801349982529701916123414200802789967682403936272,571203542558136671043725248165851734476180936262743246237753501171222219857899223819312113962205577324561,29856974738307891825163979291404310,8511596062154764362636103004374797997738948797652633298711556495697284785629370900437981831735503,21073691127132869612657666496538252960829061710021597568241253369405822067662567750606536414094906317760309927138173151258869,38332820853848377894456413829885843819180745888606857257215692181267848349081386665130102706181456071423317616889,8511596062154764362629769409692902254987540839833771987665340949683352296668510785994119851387130,8511596062154764362636103004374784832899021205874800921187114990722663622481344334907678625212802,69726994941171829658714955811838331717504134975050479399685468461784959188976136999098061227439532445,69726994941171829658714955811838237336298236317252143980226209680665711670796267536485663777493199279,1419779519067570659637143580684632941357550339484506398337438114444678863219205611267633112116715180837752118475002065153111053412833,21073691127130314086331154769289246035112512909773804071332030222346862022092125734757072618486171167288722273953406995507705,9191439956450546399758700864098413931545163896472577343938463999918646341552012922251414422071169421251759303281342227007564232355151376610150689279]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 672210962882581730280710518028335855749330034730654653916061275876091189884374337383205783945724745426977589511912493226154013813056726303271521786400274261015457671506645186014870224267641002056530300851780775256945504668516411991745074734913970397824727586743881173492524886370282421876562141392416651067130737390434810316377316246655364362416987582056696653847332850848099745196533403696003675854289311577656501891286539031714924805131393320658251195689788188016544932222535553455309920448883450306217474269814747681694479806999045378123616810394770150258583528930036613071790108750714109542312486937536503212801141974667226750290969185155408981720126384935570665712938270543162863506277275909530012284686072043663097056005866800982031721903238783668152403483783875995186391831352637907619351423876884160145995049083246127760850528217428663850142145908419707048391877846800698271376455410659841428670535633783627738348118704455474833298948097460332018049912265429744916820770911849064612517919164310850437157065112966573834420063798034641569184143039418958864426386157109825432700383608236912308885254346405811538187456303198454646867031740128095585410251530143143366219865734106580335580712243769192696918924044277172331201080562457875182388160344153580731778187969100490803537408113776908333459449841550126489962104156142833338545113873241297230293039945827203349102308011171140093834257314764101296562026004530264272715916025131978734241740885034945359396538189324522591678583581425796616486247283670966192066227423149846285944347959693356646500589911726759491439499537990936886721445794332295285104785948650578172729798699558935717721187032605530224325269444673075187818104554574285546399015766793774677146834772051649048263624310061888640331229040970000085026587315017690837593977891568915490692120186636434582821380454741257695932313738362855575021720852469810327577248373697116105173664094082135403687546155028003057440510351535588727507194413219706259005958786999272020354693524126869778443069437604295563054840560646701483175299807466276070606584970733365521868033372514523942360465243433934910105313248876240803625236354773879845151626614044929007934644576971888297720050249346324455383598412565370864969438192026771793138780653326443136227234803296233843422972188787885195473945537888752646746662299736421335548953273099169839319751379780849679592370159362453802236855270304942640286709476019675771546913739750900255020885419012558354215689011227917725894289894843332108174257808638052157698989108244046003169825055053522898152951523215040961329945071416600445513513065017725290360920769141413578428700377590363485865832508547822581073788624562875554880725402984342702633432852025415645337539471666815708381784108287672817147991903353998567714366784840723886587336256467569504596706657363801448643771254737994657170768)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1039013191181001509110852417526218851451549475152077436152491117725755448204079173109463231071,8511596062155614295120455709220775337324987008021312023331840077617290288142476826481219088788069,115932800009561786756105255044864004315083655605194454311861309358389986821506311833443481122668391115,69726994941171829658722366505770402797055208709928737530248088416064530265655995341815894936245086925,69726994941171829658663072814228645195118526640086387498123090935266706114842600904167409771696204528,1039013191181001509110079273640859486566019498969822711162031250115441365288016129248584641277,38332820853848377894456413829764330669875042911541239023972297507891331849574121719942432354352910434365673155330,4337688096481496281372760397627571274335614792519136441068456203577030202844262189984554354584058606807971324992627518211,69726994941171829658759419974105366755340887575495480136841865364083698559087652739107775783784000260,1075147203240287192897231017039358802923962644017492069452001097281589088860055848809133422013953714793221,16020941782598006619471774421684757918914879659842704427065815224308578581886302382548038180776710,8511596062154764362629769409665920913948831777469347457142162900504794874276955064441098473679654,38944752137747086576724577092152115,69726994941171829658781652055238931464862213204659054582436920164964647557583152663787347770746186549,8511596062154764362629769409760302119847489533891456961156982272054170166932367810349019093379898,20716744867737370315180178451591608584906785098636781403953835599848831780488922425425326658061240797530447963065779942276389556724017980,4697656369090224535407524961456345923875225210655198393569976896180011049692654321417040007412386898888469309,8511596062154946502688752341857055931751568426054150892225760296629346662891260688691140436077374,4679299420635788317194386453828653646224980824162748904293493348131266094918716030266410642227812885994777409,1414231471828594958295829375450061247291607187944558088384359139543144641220635149744055079203581286271803828459734636054875006413639,1414231471828594958295829375452304546483094910816983794072643417254274876423464192147281909691763866944381032316350358398981292272460,91606012786574575342713579363899172356328901202660156195154766,39667958168844405351486814660379473171433010727568626018984755564178040588752431321231415151497666492278185329113569268181843,91606601315752121078816562572296564375896072538802866756954965,11389522891601454009329938427654419432244226346260212811244192777243205866412969369417338571286869580220137418342113763132004276034412830039688194908,4526217096461319905216583183202,3644777174263631465747751414760,8511596062154764362629769409665920913948831735560787649839360000945695658394799032744457583832048,69726994941171829658663071004866822920504324126190790643578098320683977970654062635867799380755065855]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 52540027853223033911328303399211729650412915514966369743664404716914915686354324396799578870498419419496443184377308400074153284658830001196295374248542638741952172375280778761660847045814704354358393041719590297197311306066366319608802242654210955213268214167888414629831219024590913279624594397715082938664258182129860977172761045860261754695546002767484991449386760902152940691738754699454176154425413418763303867041983035922506952678313927469835139862975112477378332746645705742425862276176855568345596000208258222643029875787448807768223685195682852462123181300131721660833724929970718647552291213649428151999961163258003718344822910616768013039201969007303118008629638728120703367979464846285605391421306309170220462301442256685690871265957102084112678828713231775647311563841205242902012927773676694043403927182268131383340531054039931897460777385737882470218454419993926314310228766698388645376935723424441106689838972746243653260402807264983914203650930388767903139253906241084573554268858459090614049668636780924993394750320207448767207585751253586631174385700695445984418009646928841288892627416291534191335494597201230633312675996976606417145904619102435879394941796585998352850206786215955856853936898253002373361654143571360572786877286959331749977263587068341964192529575499166659178722608841829687614898099599174085015336577854321589829220292730844011386487033588528118524117646354039533914482094412902777528742524217419765321746223177091540186967643166174026615437216785030540736409601638222016919862174786855806909114921953735896163209784710158838509262251955938423360245144896156953954859400414986273510054686084623471729723331155937048069012570930300112070124337678424321267968003061974981236117998281229970311871125777664582353583847430129941785661722777592081887567888655834268255820973122400121027757407999527443973892934727661431176846450970905856712401846266033554365498745370433135000687125928569081997717689897767016877798231755445714413102547913547565573345294023305789146907447411321482128658402073571728021975213932551132460872969748844138863601028038839426891333166912401747691290686695382318338574713296817456399167888358903440567275891889355944457083758955458338446998191252507124067177943880658544379620059452368992202172530806200074154130658371612039434875625572384754874822834223779999612570877377510467354234079542690816439967002495588722145676150505580773992242155042821044266671240122211477930417208083724700671592693994627926906741818378232971959885966902149563224361229063847684396975558348528255538550989070417375752500426010298742542372781560024551534998685990649024557409136632439690872570462594643338250240326477153428951340781155706483768725324600720914608553772283882669429786438391133799388013873085195397544422572341694406104941438533901389740967444440183555452378411877930259956743976301056454781583884607012672935343741466417641093465611515549752575726915155641499660)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8511596062154764362629769409665934078989675688579911633506500777943915247774147638765839714462720,46299150691058436376474635910365292023892343932407939351063650610834725174445978819048335494855212033505390341125,949721497678330159592752026038872310710685184426066613503167357967303606690720496764244630407260588321798,529502941465026401534760790726021884074171727491978724703484480898334480943448406135110325584568839447501757636258824,172635677713451532995096359308142644834362171730588842049883229645297226125911156267978748741670393914109012733929487109250460681,172635677713451532995096359307868804601026268059638438523481340276262773586503314177741098535593418734351053278776200688681724940,69726994941171829658663072814228645181953485796133368374139423794489707895255640588206576128114142223,1039013191181001509110079273640859486566019498969822711162032305018624248931812464878917102609,1414231471828594958295829375450061247291607187944558088384359139408344907884881944782582420214439822065624161812864661521305237040148,8511596062154764362629769409665920913948831777467154937066333132472607650192355563386279792061863,8511596062155128627897398393381218565642302904791357934690587097964898457022697691850580728851881,8511596062154764362644244635649283626081813135334357248832631856074786077596873014597806828137898,8511596062154764362644244635649283626081813135329241725482140282206201393415769149602513828294060,1039013191181001509112729692532545884801731728746616787075557819366185793347083379698336640429,1039013191181001509112729692532545884801731728746616787075557819366185793347083379698336640430,16020941782598006619471772875545281719006849937173865597313974089916773294287249131705654449384879,131243555083042870226712789633483561787490902423477865304763544120985813306318081658104711710200933808,81320617685381837470762571067678929438996174947557907187042893426284654368155904170639749131903938177224813948337,9247959864052960793866551628344528939927471391209097685683489360970388312297870311069269212798337894527905202,9247959864052960793874012508948354263532022022704645804195410832584721265591596730797218874160815847413755315,1039013191181001509112729692532545884801731728746616787075557819366185793347083379698336640437,69726994941171829658663071003983331975083423240846636101685254372916634888946012151493165285109771703,276204969003942672967404967370054576094512830043584288011507121740735057002649508584893744775270658855547141657945089302276976056,287035709996602106764258538849329366298579112321432143034261116399093906135056822978682483055229035221930009248781921277060427193,3000337320195551289850226261249094508150141961343742120020292071336633220975865497215579207135575679296905221838823645447921881689530,14151953126167210297376128882646923620537411385540776987836220437385596115453788197116283812163007,15253321441563929558611061949890598927821502999451943508114256012105663080334831434041152449392066,1039013191181001509110079273640859486566019498969822711162031250115441363516804419207550840259,824295792116373121314797422320191477680740626405591917385664961636021456674940798604418703078949319192048,314022468434725911711386950246050000618831594927293274668639116837582112012767356866290989302100233143924569264991743]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1459032889745016065674497331093565715145038441052529571715010393820989480014990375041519704932731767007983472273864765778629024957332890647963827232654787394530751627315795965253494406856215319596016154160949658942917392236814890835012680637937883744079455035091353618364526057706475138918969317921601031314923711016637315933658828435930615260114132779050566012104843097054629674071579017571078625719374375105275154457807729378437155224283394851448806190798559130101611792436766163273183659365533702470598270992760009440074255261219680860861720103147974914658040243102036026855687093902352789158377184957118294727301846603630215271776344064850211416935916087493383163365691058543137390935169745290450565879241979070708577885000605011163959453549046007901638248864523560836327067485840686410210653630294602408196996496529501360928489319612464738154689462308806459263487040100423766911968979109070764647431362913634100136039710839823730063249505357300842162796830701758857161907523747088565361385900238141371176255592025225443303021484393824498941105020708838276321928358666469283450457888181962803543557808453846803401938288094590323045793407570077543618342305756523051727307373626894376648416304832870935018790860197209450227052481428012127229889047254036059278439675291073051033590829721845961124496611717701783506736979067135868724974049513939533601071308341275573743418238290275040460826169754311725887920167292857609030854746973615639458240265504516455388480303772083163105109706369031537914681869397346938599688641830538212390599561673600117437876884896102310636061130058158862666535038799180148782362775902949410367562271115452279423827215003413387169228833916362452454698277728111106704745683088173963776806932246707499047356920211637992396188431859761550517837902100913131232340239076848528616450480437988100261118716542905603245696162315251610768691444634124161239375669407024221105009522033627518667047375532760980595537038719715396749858504654683064888103048433934492079342955076204874639860157679890400452899267729413413610968261686521031665104222088765306933029597305798024622226623490200583754596647570348535121290030554820004951103347427708650589370760950677119150301812580792101939601493954165673653686240011826743138774798679669483267475919824630844764553445000861548499090622795614630231365718243025539735979918986135850290699130707580633161667753477223539428126937233519414528170507942804633551479039150229031014487403719436624623461127512313605776155535405506674148122010526294749054930820937470905328506530294064202712290629617494906710787723146001474999886744624202445816197040954950928474246969830247774279499759194594050017355074682189741400554573610913873777482412207664638844149796038673820946853341537892203298330388000692009305046849010380732565676496160063727037876140205083770366524011553415393236082185686699001186063743249485761767854547093365197858032006514278388539370729)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [126832664939087098280038973833112730293703552120339686421146392836357588319922414453632975]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 464 s15 11776 (Replay.Compact.unpack 464 11776 38823447892870084305528235381485760535466164882798163727572502312736231579955512415665586601072713514512645562351514713193637613639904135885736132876737098397665198928458509630451451963791963039758656731383329537185628689534234348066094939359320611880671000197442194510372923304168231597666495334498907582555939587268021603048653017895417677195276467717378517768712588874399181119328240721375975710907290153901507097637119644439816026783110911379922031641113999137539582132826775141913850989878492364961986133562233799410126897699890395697710716087928422808449808588417489741279180960102597883105127723419056737479236649417655880822473864165742954074750809064172376347305134132483819583599417160958179362930828426097475382265376305759314965948555782871230011342762275975532650792817594145341665122016318018638482246856482568814949414199603719759186630148249387530657528131281429626152474345563582033892709729061885274195029455202028295139700807934902107537280817675484758694915808946100999017556425820652385046436576840914536760562661069593848691152265024824043091245953310440657479857616009924133741130212014905777069081559091181336870245478947796670618600904453776111291917752151727033321731987897956840652598439930922114748653878333413572717921965492928613177389437539155404864870148467140269721672960485586197524406201273278929133721415588180184064398223469729181474072874181212178047594185323474564729243960345943844765895190042177373510423164653806447267334187005336067528491336602963720343168203105555658180634494835488802739346006705629617093249178871131989606161958754802504509405660134014981991120719263436427239383546900594395910605828032264405147480032666429503721520279552138404108784360346260698418574006299605084686161845266623969311174139501147936196788352145497410260824417925870997169962597034571985675092354687104750978722122909977151125421772292951760371354284162535114930033109344121341414837416004406044710570521095779470110886061371816371059839965345589733798363056671094829635674939977742504865202976916848754577156444806071969743697548214143811292414991417757656805782934938224812451657988079310510242104798920756524394172270040541118386871025638528142894825324143321767744677389293016173170223374938806362798870544806394807452802053950058860885411408403998538220147849605617643750526389297265546455638135581167299673293717366387962351141799494786026781770922974997180158256484510307617475912578538949900508995941314543268595557683744491008017888443730751330924439586349867167426483112626927552)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228279585477479992805843027274601577925444598036001786001883144 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12239
  rw [show get s16 12239 = 62419173374090228279585477479992805843027274601577925444598036001786001883144 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228279585477479992805843027274601577925444598036001786001883144)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b96 : f 96 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228279585477479992805843027274601577925444598036001786001883144 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228279585477479992805843027274601577925444598036001786001883144 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=77 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=182 ∨ z.val=193 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b60,b61,b62,b65,b76,b77,b80,b86,b91,b96,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b96 : total t p u 96 = true := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b49 b60 b61 b62 b65 b76 b77 b80 b86 b91 b96 b112 b113 b124 b125 b127
