import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4342021))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 57729259741193) (leaf 14844413698051)))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 668530540958528860065840054278))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (leaf 4292879))) (.fork (.fork (leaf 79715733987337) (leaf 79716807745551)) (.fork (leaf 79716807745545) (leaf 79720029102097)))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 53331750035473) (.fork (leaf 4227345) (leaf 4260113)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4342033)) (.fork (leaf 4374801) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (leaf 4227349))) (.fork (.fork (leaf 4342037) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 4260119))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))) (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 693273020434023940974270644232) (leaf 53332286906393))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374809) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4374811)) (.fork (leaf 51129237069845) (leaf 18144022454287)))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (.fork (leaf 53328528793625) (leaf 53330676293663)) (.fork (leaf 18143888220177) (leaf 53328528777241))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54429248413699)))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 34638307647527) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4309293))) (.fork (.fork (leaf 25841409253391) (leaf 96211495673895)) (.fork (leaf 96210421866511) (leaf 747768376060085867642511212558)))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4292911) (leaf 4358447))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 63225610018867) (leaf 757673105447744465411428859922)))) (.fork (.fork (.fork (leaf 4325683) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (.fork (leaf 65425170161715) (leaf 30239992635415)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65424633258023) (leaf 34638307581975)) (.fork (leaf 65425170161703) (leaf 65424633159703))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577832769376733023948816406)) (.fork (leaf 66528439902263) (leaf 4210999)))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 35737953558569))) (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (leaf 66524279136281))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 35738222026797))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 35738356244527) (leaf 35738356211759)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)) (.fork (leaf 4211007) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 802244386511778662864833232900) (leaf 802244386511814693861076803650)))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (leaf 4342085))) (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 807196751205662006868798095366)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523123271) (leaf 4211015)) (.fork (leaf 4342087) (leaf 4391239))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208)))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 817101480593356629586108497930))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209390692394298373619726) (leaf 53332689952847))) (.fork (.fork (leaf 4211023) (leaf 4309327)) (.fork (leaf 53331750412361) (leaf 44535523123217)))) (.fork (.fork (.fork (leaf 53331750412305) (leaf 53331750363153)) (.fork (leaf 831958574674831012416107118608) (leaf 4292945))) (.fork (.fork (leaf 4309329) (leaf 4342097)) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4391251)) (.fork (leaf 64327672045589) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 4391253)) (.fork (leaf 65427317907539) (leaf 52232641372183)))) (.fork (.fork (.fork (leaf 65427317907479) (leaf 65426780905495)) (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654))) (.fork (.fork (leaf 53332690018391) (leaf 4211031)) (.fork (leaf 66526426882133) (leaf 53332287348809))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737)))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 67626341195803)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725987057749)) (.fork (leaf 68725987057693) (leaf 70926889394269))) (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 53332690001999) (leaf 53332690001951)))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150)) (.fork (leaf 4211039) (leaf 4292959))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332689952801) (leaf 53332555800657))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4276579)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (leaf 64328745918563))) (.fork (.fork (leaf 64328209031237) (leaf 57731273482279)) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 67627146567755) (leaf 68726792478765))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 61030076637231)) (.fork (leaf 4334095) (leaf 65428794531939))) (.fork (.fork (leaf 67627952005219) (leaf 65428660183123)) (.fork (leaf 65428660183091) (leaf 68727597867123)))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415221)) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528305913909)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 70926889590901)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (.fork (leaf 65428660084791) (leaf 926053502972486242928262037558)) (.fork (leaf 4276599) (leaf 66528440393833)))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (leaf 4260217))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 4391289) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4358525)) (.fork (leaf 4391293) (leaf 69827243532351))) (.fork (.fork (leaf 4235779) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889394241)))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 74225961426947)) (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (.fork (leaf 4538757) (leaf 78624276406403)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109412615250051) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 970605443289509502063450554376) (leaf 970605443289509502063450570760))) (.fork (.fork (leaf 970605443289509498214958530568) (leaf 4424073)) (.fork (leaf 4473225) (leaf 85221614641283)))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76, 84, 100, 4] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 4407695) (leaf 4456847))) (.fork (.fork (leaf 4571535) (leaf 114908697059465)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 4424081))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 117110136283269))) (.fork (.fork (leaf 134704470073493) (leaf 1015176725534081272640691126410)) (.fork (leaf 4489627) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 4456871)) (.fork (leaf 129204361732267) (leaf 129205167038635))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 93, 117] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 131403384971407)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 4407727))) (.fork (.fork (leaf 4489647) (leaf 4571567)) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 101716973494325)) (.fork (leaf 134702591025205) (leaf 1079557465668652625654730358836))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493))) (.fork (.fork (leaf 4473269) (leaf 106115288703145)) (.fork (leaf 136902151184565) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551866543) (leaf 141304358510783))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 125908377215173))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 119311307448517))) (.fork (.fork (leaf 121510330736837) (leaf 118211393167559)) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 119311441666247)) (.fork (leaf 128106595131529) (leaf 128107668971721))) (.fork (.fork (leaf 128107132035209) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 129207314784459) (leaf 1134023806189564056888371396682)) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (.fork (leaf 4538827) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (leaf 4587981))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 114912858317001)))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (leaf 132505178595473))) (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 120410953392339)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 119311441764563)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)) (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 4407767) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 136903762043081)) (.fork (leaf 136903762026697) (leaf 1168690358751333830316596068440))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473305) (leaf 121510733373595)) (.fork (leaf 121510733455565) (leaf 121510330736797))) (.fork (.fork (leaf 140202699579599) (leaf 4563499)) (.fork (leaf 127008962797667) (leaf 129207986053219)))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (.fork (leaf 127008828350631) (leaf 132506789404873)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789159081)) (.fork (leaf 1208304440598833874761887842408) (leaf 1208304440598833875861399470184))) (.fork (.fork (leaf 4473321) (leaf 131407411962059)) (.fork (leaf 129207851638955) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 130307900154029) (leaf 132507057627309)) (.fork (leaf 130307497500845) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 140203907735759) (leaf 140203907735727))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773485231)) (.fork (leaf 141304358904047) (leaf 141303419347177))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134706483716307) (leaf 136905641074869)) (.fork (leaf 134705544077493) (leaf 1238016210762704572061983342708))) (.fork (.fork (leaf 4522485) (leaf 141303956283609)) (.fork (leaf 4497955) (leaf 140204578857083)))) (.fork (.fork (.fork (leaf 140204578791547) (leaf 4465183)) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4432411) (leaf 141304358969537)) (.fork (leaf 141304358904001) (leaf 141304224686273))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1925227))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (leaf 2007157))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2089087))) (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 99517546799151) (leaf 138000454344751)))) (.fork (.fork (.fork (leaf 138000856997941) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13825064971)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (.fork (leaf 9663963152) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 109960827043856) (leaf 112159850332176))) (.fork (.fork (leaf 113259361976336) (leaf 131951059927056)) (.fork (leaf 10201751576) (leaf 1204259))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176))) (.fork (.fork (leaf 1204291) (leaf 13422977096)) (.fork (leaf 13691412556) (leaf 13825630286)))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 10200834072))) (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 22 0 (by decide))⟩,⟨(jointC h 11 0 25 0 (by decide)),⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 131951596797976) (leaf 12080021539)))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13825064995) (leaf 16107044899))) (.fork (.fork (leaf 16107462768) (leaf 98967723868206)) (.fork (leaf 105564793733166) (leaf 11677491246))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩,⟨(jointC h 11 0 55 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 109963242962996)))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 131953475846196) (leaf 105565330604086))) (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 112162400469046) (leaf 113261912113206))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (leaf 109964048269376))) (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496)))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 13422362691)) (.fork (leaf 13825065027) (leaf 14227767363))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 112163608428616) (leaf 113263120072776))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 113263388508236)) (.fork (leaf 131955086458956) (leaf 131955220676686))) (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2629643))) (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (.fork (leaf 2891787) (leaf 3088395)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 1 35 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3530891) (leaf 3678219))) (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3776523) (leaf 3776651)))) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 19932512272) (leaf 20737818640))) (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 25301221392) (leaf 30133059600))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938365968) (leaf 33354285072)) (.fork (leaf 2236563) (leaf 2302099))) (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2547859) (leaf 2629779)))) (.fork (.fork (.fork (leaf 2891923) (leaf 3088531)) (.fork (leaf 3121299) (leaf 3285139))) (.fork (.fork (leaf 3580051) (leaf 3678355)) (.fork (leaf 3776659) (.fork (leaf 3858579) (leaf 4071571)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 37 1 (by decide)),⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20335231000) (leaf 21543190552))) (.fork (.fork (leaf 22080061464) (leaf 22482714648)) (.fork (leaf 23690674200) (leaf 25301286936)))) (.fork (.fork (.fork (leaf 25569722392) (leaf 26911899672)) (.fork (leaf 28925165592) (leaf 30133125144))) (.fork (.fork (leaf 30938431512) (leaf 33354350616)) (.fork (leaf 34293874712) (leaf 2236451))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩,⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩,⟨(endpointC h 11 0 47 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 61 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩,⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩,⟨(endpointC h 11 0 62 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (.fork (leaf 2695331) (leaf 2891811)) (.fork (leaf 3088419) (leaf 3088547))) (.fork (.fork (leaf 3285027) (leaf 3514531)) (.fork (leaf 3530915) (.fork (leaf 3678243) (leaf 3678371)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743907) (leaf 3776547)) (.fork (leaf 3776675) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 18322145326)) (.fork (leaf 18859016238) (leaf 19932758062)))) (.fork (.fork (.fork (leaf 20738064430) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 23690854446))) (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 26912079918) (leaf 30133305390))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 33354530862)) (.fork (leaf 18322194484) (leaf 19932807220))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (leaf 25301516340)))) (.fork (.fork (.fork (leaf 26912129076) (leaf 28925394996)) (.fork (leaf 30133354548) (leaf 30938660916))) (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 21543436342) (leaf 22080307254)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301532726) (leaf 26912145462)) (.fork (leaf 30133370934) (leaf 30938677302))) (.fork (.fork (leaf 33354596406) (leaf 18322292800)) (.fork (leaf 18859163712) (leaf 19932905536)))) (.fork (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 23691001920) (leaf 25301614656))) (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 28925493312) (leaf 30133452864))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 33354678336) (leaf 2236483))) (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2433091) (leaf 2433219)))) (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2695363))) (.fork (.fork (leaf 2793539) (leaf 2891843)) (.fork (leaf 3088451) (.fork (leaf 3088579) (leaf 3285059)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530947) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3743939))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 4071491) (leaf 4071619)))) (.fork (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 21543583816) (leaf 22080454728))) (.fork (.fork (leaf 26912292936) (leaf 28925558856)) (.fork (leaf 30133518408) (leaf 30938824776))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354743880) (leaf 19933003852)) (.fork (leaf 20335657036) (leaf 21543616588))) (.fork (.fork (leaf 25301712972) (leaf 26912325708)) (.fork (leaf 28925591628) (leaf 30133551180)))) (.fork (.fork (.fork (leaf 33354776652) (leaf 19933020238)) (.fork (leaf 20335673422) (leaf 20738326606))) (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 25301729358) (.fork (leaf 26912342094) (leaf 30133567566)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩,⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩,⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938873934) (leaf 33354793038)) (.fork (leaf 18322456660) (leaf 19933069396))) (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 25301778516) (leaf 26912391252)))) (.fork (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 33354842196) (leaf 19933085782))) (.fork (.fork (leaf 21543698518) (leaf 22080569430)) (.fork (leaf 26912407638) (leaf 30133633110))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩,⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938939478) (leaf 33354858582)) (.fork (leaf 18322686064) (leaf 18859556976))) (.fork (.fork (leaf 19933298800) (leaf 20738605168)) (.fork (leaf 21543911536) (leaf 22080782448)))) (.fork (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (leaf 26912620656))) (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 30939152496) (.fork (leaf 31476023408) (leaf 33355071600)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4342021))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 57729259741193) (leaf 14844413698051)))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 668530540958528860065840054278))))) (.fork (.fork (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (leaf 4292879))) (.fork (.fork (leaf 79715733987337) (leaf 79716807745551)) (.fork (leaf 79716807745545) (leaf 79720029102097)))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 53331750035473) (.fork (leaf 4227345) (leaf 4260113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4342033)) (.fork (leaf 4374801) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (leaf 4227349))) (.fork (.fork (leaf 4342037) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 4260119))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))) (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 693273020434023940974270644232) (leaf 53332286906393))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4374809) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4374811)) (.fork (leaf 51129237069845) (leaf 18144022454287)))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (.fork (leaf 53328528793625) (leaf 53330676293663)) (.fork (leaf 18143888220177) (leaf 53328528777241))))) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54429248413699)))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 34638307647527) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477)))))) (.fork (.fork (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4309293))) (.fork (.fork (leaf 25841409253391) (leaf 96211495673895)) (.fork (leaf 96210421866511) (leaf 747768376060085867642511212558)))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4292911) (leaf 4358447))))) (.fork (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 63225610018867) (leaf 757673105447744465411428859922)))) (.fork (.fork (.fork (leaf 4325683) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (.fork (leaf 65425170161715) (leaf 30239992635415)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65424633258023) (leaf 34638307581975)) (.fork (leaf 65425170161703) (leaf 65424633159703))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577832769376733023948816406)) (.fork (leaf 66528439902263) (leaf 4210999)))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 35737953558569))) (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (leaf 66524279136281))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 35738222026797))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 35738356244527) (leaf 35738356211759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)) (.fork (leaf 4211007) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 802244386511778662864833232900) (leaf 802244386511814693861076803650)))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (leaf 4342085))) (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 807196751205662006868798095366)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535523123271) (leaf 4211015)) (.fork (leaf 4342087) (leaf 4391239))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208)))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 817101480593356629586108497930))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209390692394298373619726) (leaf 53332689952847))) (.fork (.fork (leaf 4211023) (leaf 4309327)) (.fork (leaf 53331750412361) (leaf 44535523123217)))) (.fork (.fork (.fork (leaf 53331750412305) (leaf 53331750363153)) (.fork (leaf 831958574674831012416107118608) (leaf 4292945))) (.fork (.fork (leaf 4309329) (leaf 4342097)) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4391251)) (.fork (leaf 64327672045589) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 4391253)) (.fork (leaf 65427317907539) (leaf 52232641372183)))) (.fork (.fork (.fork (leaf 65427317907479) (leaf 65426780905495)) (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654))) (.fork (.fork (leaf 53332690018391) (leaf 4211031)) (.fork (leaf 66526426882133) (leaf 53332287348809))))) (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737)))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 67626341195803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725987057749)) (.fork (leaf 68725987057693) (leaf 70926889394269))) (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 53332690001999) (leaf 53332690001951)))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150)) (.fork (leaf 4211039) (leaf 4292959))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332689952801) (leaf 53332555800657))))) (.fork (.fork (.fork (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4276579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (leaf 64328745918563))) (.fork (.fork (leaf 64328209031237) (leaf 57731273482279)) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 67627146567755) (leaf 68726792478765))))) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 61030076637231)) (.fork (leaf 4334095) (leaf 65428794531939))) (.fork (.fork (leaf 67627952005219) (leaf 65428660183123)) (.fork (leaf 65428660183091) (leaf 68727597867123)))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415221)) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528305913909)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 70926889590901))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (.fork (leaf 65428660084791) (leaf 926053502972486242928262037558)) (.fork (leaf 4276599) (leaf 66528440393833)))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 4391289) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4358525)) (.fork (leaf 4391293) (leaf 69827243532351))) (.fork (.fork (leaf 4235779) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889394241)))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 74225961426947)) (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (.fork (leaf 4538757) (leaf 78624276406403)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109412615250051) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 970605443289509502063450554376) (leaf 970605443289509502063450570760))) (.fork (.fork (leaf 970605443289509498214958530568) (leaf 4424073)) (.fork (leaf 4473225) (leaf 85221614641283)))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 4407695) (leaf 4456847))) (.fork (.fork (leaf 4571535) (leaf 114908697059465)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 4424081))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 117110136283269))) (.fork (.fork (leaf 134704470073493) (leaf 1015176725534081272640691126410)) (.fork (leaf 4489627) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 4456871)) (.fork (leaf 129204361732267) (leaf 129205167038635))))) (.fork (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 131403384971407))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 4407727))) (.fork (.fork (leaf 4489647) (leaf 4571567)) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 101716973494325)) (.fork (leaf 134702591025205) (leaf 1079557465668652625654730358836))))) (.fork (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493))) (.fork (.fork (leaf 4473269) (leaf 106115288703145)) (.fork (leaf 136902151184565) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551866543) (leaf 141304358510783))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 125908377215173))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 119311307448517))) (.fork (.fork (leaf 121510330736837) (leaf 118211393167559)) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 119311441666247)) (.fork (leaf 128106595131529) (leaf 128107668971721))) (.fork (.fork (leaf 128107132035209) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 129207314784459) (leaf 1134023806189564056888371396682)) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (.fork (leaf 4538827) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (leaf 4587981))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 114912858317001)))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (leaf 132505178595473))) (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 120410953392339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 119311441764563)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)) (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 4407767) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 136903762043081)) (.fork (leaf 136903762026697) (leaf 1168690358751333830316596068440))))) (.fork (.fork (.fork (.fork (leaf 4473305) (leaf 121510733373595)) (.fork (leaf 121510733455565) (leaf 121510330736797))) (.fork (.fork (leaf 140202699579599) (leaf 4563499)) (.fork (leaf 127008962797667) (leaf 129207986053219)))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (.fork (leaf 127008828350631) (leaf 132506789404873))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789159081)) (.fork (leaf 1208304440598833874761887842408) (leaf 1208304440598833875861399470184))) (.fork (.fork (leaf 4473321) (leaf 131407411962059)) (.fork (leaf 129207851638955) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 130307900154029) (leaf 132507057627309)) (.fork (leaf 130307497500845) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773485231)) (.fork (leaf 141304358904047) (leaf 141303419347177))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134706483716307) (leaf 136905641074869)) (.fork (leaf 134705544077493) (leaf 1238016210762704572061983342708))) (.fork (.fork (leaf 4522485) (leaf 141303956283609)) (.fork (leaf 4497955) (leaf 140204578857083)))) (.fork (.fork (.fork (leaf 140204578791547) (leaf 4465183)) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4432411) (leaf 141304358969537)) (.fork (leaf 141304358904001) (leaf 141304224686273))))) (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1925227))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (leaf 2007157))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2089087))) (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 99517546799151) (leaf 138000454344751)))) (.fork (.fork (.fork (leaf 138000856997941) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13825064971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (.fork (leaf 9663963152) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 109960827043856) (leaf 112159850332176))) (.fork (.fork (leaf 113259361976336) (leaf 131951059927056)) (.fork (leaf 10201751576) (leaf 1204259))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176))) (.fork (.fork (leaf 1204291) (leaf 13422977096)) (.fork (leaf 13691412556) (leaf 13825630286)))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 10200834072))) (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 131951596797976) (leaf 12080021539)))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13825064995) (leaf 16107044899))) (.fork (.fork (leaf 16107462768) (leaf 98967723868206)) (.fork (leaf 105564793733166) (leaf 11677491246))))) (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 109963242962996)))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 131953475846196) (leaf 105565330604086))) (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 112162400469046) (leaf 113261912113206)))))) (.fork (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (leaf 109964048269376))) (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496)))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 13422362691)) (.fork (leaf 13825065027) (leaf 14227767363))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 112163608428616) (leaf 113263120072776))))) (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 113263388508236)) (.fork (leaf 131955086458956) (leaf 131955220676686))) (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2629643))) (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (.fork (leaf 2891787) (leaf 3088395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3530891) (leaf 3678219))) (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3776523) (leaf 3776651)))) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 19932512272) (leaf 20737818640))) (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 25301221392) (leaf 30133059600))))) (.fork (.fork (.fork (.fork (leaf 30938365968) (leaf 33354285072)) (.fork (leaf 2236563) (leaf 2302099))) (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2547859) (leaf 2629779)))) (.fork (.fork (.fork (leaf 2891923) (leaf 3088531)) (.fork (leaf 3121299) (leaf 3285139))) (.fork (.fork (leaf 3580051) (leaf 3678355)) (.fork (leaf 3776659) (.fork (leaf 3858579) (leaf 4071571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20335231000) (leaf 21543190552))) (.fork (.fork (leaf 22080061464) (leaf 22482714648)) (.fork (leaf 23690674200) (leaf 25301286936)))) (.fork (.fork (.fork (leaf 25569722392) (leaf 26911899672)) (.fork (leaf 28925165592) (leaf 30133125144))) (.fork (.fork (leaf 30938431512) (leaf 33354350616)) (.fork (leaf 34293874712) (leaf 2236451))))) (.fork (.fork (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (.fork (leaf 2695331) (leaf 2891811)) (.fork (leaf 3088419) (leaf 3088547))) (.fork (.fork (leaf 3285027) (leaf 3514531)) (.fork (leaf 3530915) (.fork (leaf 3678243) (leaf 3678371))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3743907) (leaf 3776547)) (.fork (leaf 3776675) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 18322145326)) (.fork (leaf 18859016238) (leaf 19932758062)))) (.fork (.fork (.fork (leaf 20738064430) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 23690854446))) (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 26912079918) (leaf 30133305390))))) (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 33354530862)) (.fork (leaf 18322194484) (leaf 19932807220))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (leaf 25301516340)))) (.fork (.fork (.fork (leaf 26912129076) (leaf 28925394996)) (.fork (leaf 30133354548) (leaf 30938660916))) (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 21543436342) (leaf 22080307254))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301532726) (leaf 26912145462)) (.fork (leaf 30133370934) (leaf 30938677302))) (.fork (.fork (leaf 33354596406) (leaf 18322292800)) (.fork (leaf 18859163712) (leaf 19932905536)))) (.fork (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 23691001920) (leaf 25301614656))) (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 28925493312) (leaf 30133452864))))) (.fork (.fork (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 33354678336) (leaf 2236483))) (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2433091) (leaf 2433219)))) (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2695363))) (.fork (.fork (leaf 2793539) (leaf 2891843)) (.fork (leaf 3088451) (.fork (leaf 3088579) (leaf 3285059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3530947) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3743939))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 4071491) (leaf 4071619)))) (.fork (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 21543583816) (leaf 22080454728))) (.fork (.fork (leaf 26912292936) (leaf 28925558856)) (.fork (leaf 30133518408) (leaf 30938824776))))) (.fork (.fork (.fork (.fork (leaf 33354743880) (leaf 19933003852)) (.fork (leaf 20335657036) (leaf 21543616588))) (.fork (.fork (leaf 25301712972) (leaf 26912325708)) (.fork (leaf 28925591628) (leaf 30133551180)))) (.fork (.fork (.fork (leaf 33354776652) (leaf 19933020238)) (.fork (leaf 20335673422) (leaf 20738326606))) (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 25301729358) (.fork (leaf 26912342094) (leaf 30133567566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30938873934) (leaf 33354793038)) (.fork (leaf 18322456660) (leaf 19933069396))) (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 25301778516) (leaf 26912391252)))) (.fork (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 33354842196) (leaf 19933085782))) (.fork (.fork (leaf 21543698518) (leaf 22080569430)) (.fork (leaf 26912407638) (leaf 30133633110))))) (.fork (.fork (.fork (.fork (leaf 30938939478) (leaf 33354858582)) (.fork (leaf 18322686064) (leaf 18859556976))) (.fork (.fork (leaf 19933298800) (leaf 20738605168)) (.fork (leaf 21543911536) (leaf 22080782448)))) (.fork (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (leaf 26912620656))) (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 30939152496) (.fork (leaf 31476023408) (leaf 33355071600))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,329669314667782341886561420658827857922,1862084285640941804983915515910,249914984625692740376979467474434691079,297767842154853557047076814216054706186,2535586541190792238241093783563,186104251986542214890497141950568992780,204715715923834479875035254791665913871,22717804197570936019325552790081553,2795589178279578608743152335584827031729545696354209435669,43567507215594198805125342282715159,252573765135816230549585931142220648472,42512821916204311943080085215842329,180786690887057399296261342489443831835,252573765106100831984798803976665862174,180786690887057399296261375476134842400,4536095224758256227553485590561,32886730854116157514563312765433374896712696565797,329669314529127012267222960764056244262,2177945403340812686520137377560824216293415,43567269502090665129625028923592745,252573765581478272060221599536183152760,20771485298711682736296312020930684,196739373710084838569004015051107209341,180786691055417244786286724495748370559,140940972160,145237708929,110339657859,252573765135816230549585931148931764356,35569088025425112076422,149531234440,129667010697,139865002122,212692057483959033993285391561339703435,212692057414605377573633345066795798668,3347527697054309484932488564877,42918648374063510722972253082226831,3723878398533872701730916634771,1393966071032206892330924618769496099524757,2341300881777161219535163002824500014649546,212692057929625910616795628322530791642,329668097554835392535778668967513034971,51227231701755758613524869294838273925507619844303509349765342,329669314667782341886561352488838500575,212692057483959033993285395959386706144,25962752021863400093072131648688420,25962752021863400093065534578921800,25962752094399687139706233443357001,19797345269583599251689457998795090,249914984595977343288003923809345999202,28162468445911168578018566475745190547789339102346599317510966051212628328,1644360053834124851057981014944967000494441,12333161007640000872594811848528241,1290475696832765104652269197362967413690742,186104252075675106644611919399380095355,15482362212188650707557276503610832737445367528445400616460352717607248679355705037273,162181475219470175152569332468890636766,15482251020120089456459203386156963750281569616622628005795104724406385489682582573557,196739374185455023761037313553412002295,230706941832423652996739599709205055741414565831710893854520669750278097244671]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 184171727825362086999335386508077323988145023629033938055699168092823470365141723962306724358874311463731423997165985267541270778482705908572583030380159422738547273689244880984667565801186497747014025847127057824348689012546497603706620106915758734858225042401186285137943470145792098545082435088731949824358891515698634466806348304411792956169016922402960942114367236228961161721902198970576409632278055540701695655388734223265701386193238662615303554170792227970243437084895539935978942585843371650370233879448543033968298880065162435167866851326732796256259742014644071991123801240757806010919783196535928176527752546635130733755862751068540805312182039496567456791392971532508708455598033314240390156172300765790122634277993813792713447594863190682832456401728302914930525608737726123603728381186234877855316287195486172649137641745723334546264883187386976721749319716413228195094322760142935314024738597009630650104834934960038150701527248001952186018590855691449630509477006389609381266353963708008681829345585020151414722183171434272094335255094754164110449566207079225337874366760919524035763121174314603262829293156255468579202708690304900991043849356290050802186466359268213815004413480138538266721734742613734330442958123167694496206511268005931706450140842131521392121380219959834640302160069580407003625056142037043108707568997870045295566781512284701964377263075807057281291134519849843239370550884710544025119888901418394126460879887050320628229545878774619759453210379968267662171593489813391525404395023853022143435982423772651769316034497395814443649131524429067547770541193411503327311504345565440642429277146237496410229564115541549674516652580262960144161994550681371923456410876409118600993344350123318970259824654471387695425657106140630176397661015595712771734869688785301780198446500520418491392224991857260712502772790763413403537315909679944483141722822990629932427821280784621247010635126580988661342434875173732746151303774624775174198467101257037573617668733645383172949782856493418076454639235734459124129021687341144009572107064045096422111131297711082316476403687033264130267697202035764010605460260962385724557555026464554289932552312667554732962422595519721808923858930588624225127072930969604608562960436697148633199495675970539333254661182232891628170667185329829275246759266863012015756272574023175071979477521536395613320748778049334553989348730771823205313752553477739315107627649354802204420499029220647080903483955343413293018940575855386302641863311664886156169895625470440136077961877111660958968936087960364456785123494506785199792504521180786869503049423383202979678580001022883780504469798493301154888608399955890065906159680661042594630829029366222395820498610324592245352081972728085170693796022821904903509260208187543465528348559544411604300166198961614434209128991821022525951983416841073039770770956499072770962256065402369124723097385253696777022048819667422338903883134413994444849269200594463114014309666362967265859450920073233966461648802631783234024855699407642158534655351063014)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24016036828635119678110564402598439,265862232723678548598829126245079847465,25962722379003041012121119165551188,43162096766047774152942870219264606,2341300877964058310528334680080217579885172,43242750948432238402841872903017078,1676988604278473241580881439276315462734455,30830530399284353119650688324735772,252567355894381476621443718037472711454,3208861485626584720714412200735,112105111131176153656699220776044850335190839284087082281559431097236120490120795531723179949132190496,105543358956815181883007561492780719793313113697843401050348016128329065887536581484789391492141650721,25962722349988821341376621411570470,265862395022569459364472591800288678696,2700651025758472944734267859712008238142250,32454242362093741088905258800255789,2911758290802637286683556647726,2341300877963929563555027474510490168103727,25962752089568706389893164498195249,314021115398985120120219565799868401980741347449225306918635465091367886397735489312366729932091458940329330296853299,40242836246231324739646833957540660,25962682735907564155164629111149366,38332325388706213320596326158621337879354774798454371083526737054078692153757270086958392020693376983364408546106,149533594427,140939268924,36348603640774365979220955191317310,25962752089563983807211123655054144,41657524977320113908159717963498964063937754141515,32453915510862602248077773164221261,42594189297145527381072347183256404,487103097633259052834498305780437666576614059545738941324945625949,24015016763624158979734246875468640,127618220568187833417452039377167061859,249914984625687903935524994637622907749,329669314529129430118844100839923422055,152295843199052061766469796597419876477737110283185816878948862840341811245423241843691985651009426280,329669314529127012267078770800868201321,291386100670714598491165546,44542568424457712653901311507501932,160191122265759653997735013575931204464,212692057454248473050364196373801210738,1312285673601271479247810171397950893986676,41945152189828673927506035142103925,38133366589275718217158620500136823,204715715923870748239973569215937516409,32453915510860388548708134814192506,30830976061325863755319076650914685,180789044280418483373714350468254405505,3268289863133308068728265839490,329668097554835392831448998308226798468,40242826342711010456606833787802502,914780033428878536263248119037070944768904,218009618434841479800169116966624727947,150108592474269049842097294370302255112383940852292604442523092233931858246223865920468472473986372494,305741993383089884747231710163694392208,170155869668251019964563625116552663954,51227059990419452799017797980609621776926490266975161815405469,30830530399284353119650679734309791,3941850149484205748954369037218,3704068939758483449699226031012,10750097204917298739114990341464076493489705899,2674044785497858175912212894640,24502874109260193320881697697502130,14767099681306550539882710621230004,24502874146735860711267074377716661,40242836246231324739578647056716726,6277679480876034028726740227151994090091899870011596739513,1644360053834124834132871930343378427253690,52030774139983314903137589336643122477531926403956324077999048,426237309484197361769485778273668191664967970481180889676442571722,30506011845625926320801133582652364,1149015620883599972800226468431295743473654504518632328311194532931147390940541412863707255796,53214122511018466828347249037029090798586167115670217566109508485812721828697246953514019401396936498068297421823]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6285375686079134059593808953855335827486334811361341636184085222690469688093222955906206036236154141438781081980000728236088081677886283503692242528801306788567295461476627416513992694278327572888930934231316433209055384761513916934416878547457419204840645266419415108779776516847362265718009051760263066896625478501137128654517511879148195047563967417221145184738457059342334942664674386907854193512673092422428989080908076524914017617811862264271855408398713412515686620740489204272379100971628530710980545615547347393514271517875412230483894991430411858456264267059898154147287841299961212547710014767606499859355296240940409015237789386694719911698058918105460330286336363697873057213247696353789440608265300033338411539504786408526192448275496180290305396165291545209015356522149461060847159267710752343954552099764025834574355690580744408685835346129561473680491737660027274820598156357894929778672286571893402946840037756291524315244587541419669025338088931534416947823701515529550817017465414578967246063208274647698931140145116554220006606372394684024305825747661651278562960581622016378227940895281314746345653351986971496261054406718522323457555062191625967981914838596820545830587419149518703849146568922508389234403423396040909362078647241199518740861880424738783181062128246627394266433031748791514298800498968452172262777821150595119199479990114840296048692566292070656870209852190725674277039727859916533393126121316107458250067926968451449475130123942508043601267227396379214958710761271305146944222065432314555265233812506588850219754998039321566363092599790417183764511658373595581132272687593121375360443030033254725192135471345620394927586440678298563167113467845008803035152461412470182020287783329698252372233538983957006494243891649555804466574485784975132580011490369759784292146158111990214776309010272659576246995965494051164254407767848656697962987308156363540194364672977966841117649146013083722225520639278658551172338991718933384727750363327898759489436242691554686852760113984233841452620802385041885924791018950644852595450537248729757229215424224463962913532457128712574877087986239439135262691897130833508979686761779859834134394019707770633234659194092339254041168197581759024100092131074567916736959294846946252309680035505089825359414313320366784180870583196343732628716480575860969222326577069422464395755840075504837398646438683653903950410835216458293183432067371295699544972704191526156375059412940412456219852346108594805720295885454485216358002019975889159040125579134390532735410370947506427238528461597465347639953923098022327798154721858545695383627988743132325678194603445528075162508851146736894740755654428254031693856480087503682766181417529006746739675097786865817679928406721903918544538415834005893648489747996109083475737674261458549249140972893108836135362363750038413873063498428707010079187420144343043204133327828142351188388068715831587592527407000928354167457154006991021742153791357601318963172029203828683858337435315942614353449224376577654117051560026196114478870079063729470725482813732009919565080670844543252991595116377730484159705085760274392552946796724)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24015571422417713554258430401975336,329669314667782341886543331485206189098,24503042583951422942627205405414469,25962752089563983933327306921514089,126832664753779041601262718155909243162179236810742403763415059799541715754487792789460192,32453915510862602248077773164025058,42837340469862738669863241236419816,43486615319706200879726026239841513,149835186133683109352124884193823818887533011966994996809903974057807809726310030207328782252779869422,45110475893359959425771834543510767,45434994447018386152554990564087024,138791064817,138791326962,138792375539,138790016244,138790802677,138791589110,138791851255,138791982328,138792113401,138792244474,138792637691,41944676733798531495709248820712700,41944914447302065171209562179835133,139867362558,139865527552,42269195287456958222492404841288961,145239020802,145236661507,145238627588,145238758661,147921341749486037917724792143184633747030771421399392006097321627521905247024489997244959296963319046,146312434953,149014967111877543879911043256743444429707356136845998224310206930726881746624177958856715885474845962,140937827595,140938351884,140939400461,140940907790,42593713841115384949275560861865231,142012093712,142013142289,142013338898,142013404435,42918232394773811676058716882441492,143087670549,143085311254,143087146263,143086884120,143085049113,143085180187,143086753052,143086818589,144159053086,144159970591,144158790944,144159577377,144160363810,147385390371,147386438948,147386045733,147386570022,147383948584,147387094313,148457952554,148461098283,151202217836660555804283545483861065795060525567739210660735977537136834745823553882080229062497899820,149531694381,149533660463,150607009072,150605436209,150606419250,150605370675,153389468561443567728656047710978687160413694998632423097161748143546787745022929805303742239520953652,42269848960903835281478738002482485,43243404621879115461828206064211254,44217594224227918884573400583509303,44542112777886345611356556604085560,45191149885203199064922868645238073,19148456740462739700920832449975610,45110416416619516040888584421905723,44217990394058842542234905365321020,45435014256477161523720047385777469,25963197756440607443559670334100798,26286993318058866233089087030531391,37159692081219635016118158491751744,30830976061325863755319075576124737,2931508511770125558515583161666,2931520601028285667213412930883,37322020676646271670718814619047236,32291636424574613711617968346076485,3169281252668872081673844430150,4437086614293784211702045218119,4437010451524426632295009490248,4437086614293820249297304687945,30830500683885788332523516058834250,3723878398533908730527935632715,3723878398533872701730916668748,3723878398533908756916214699341,3723869935610413541557664486734,3763492480381300689683561190735,3327718237245794467389037352272,216680227991626147812073671582868936017,4516285764802221305012859180370,4516285765982939033117443495251,4516285765982939033116906624340,3307889435804919377075756275029,4674761435005335321266384278870,2753282622960706511864854680919,3466384448673483194015612343640,2733473164185317259833700914521,3723878398533908756920509666650,2931567749578026538715247285595,2931509719957967308410813945180,3248480404358026903089242707293,3248480404358026903088705836382,3347527697054273456135469602143,3882421773158038008253802222944,3882421773158038008253802288481,5051104882929962842485103203682,4516285765982939033117445461347,4516266421989107470946063881572,215350837716757361802056456785755215205,215350837716757361802056450171237143910,4575714142308998702819847902567,4952064843050818288247933375848,3882421773158037992859834127721,4833217762395335503445597885802,4833217762395335499047551374699,4437086614293820240499064182124,4437086614293820249295157204333,3169281252668908119269104424302,3149471793893482829642153792879,2931567749577900431328611145072,2931567749578026538715785074033,2931567749578026538715784156530,2931567748397308810611199841651,3248480404358026903089244673396,3248461060364195340917863093621,3248480404357900795702069695862,280485769175771769356346497237945357687,24014927634359034497631122274653560,3169272794910591342927906903417,329669314667782337311174340452933965178,4437085405367964597072870511995,25962722379003041012127721604519292,26861197825991664506237,24015403004544226530929624579446142,30507200268063640538086415674381695,30506011840789484866328297576568192,38332325361829276280930893311253798585464181225986788909184572009065114916901930772975549206130539860131349370241,59459674890208201036099136939375703364598566099826459122177410,38332508882040523399139944004703411406267370833236459622957395577349702745547097750388814615391520243391010018692,4549711394572603867728902718383357571207632262,34888101768912445249870628528559495,47489407342369669460075766466315922644794980120287851894405381036712662412,47489407342370272061935151769084798347272148554913153397783299916227417486,4242450562759657111378152362174568001466306203283219846549,354244615838900883189965544579389298071,36997412994932974555177245632370072,1685199086658833958274888496145010446619486137383124591270292407555484,422945896697736022645953957058620114943754902603032102172925629862,2896563935180329289225474785376220488996263,246698432837038738041458500572177539318200319708854363030397279633058794109544222186542538,216636058848645792172649332188073387893309165019629806472463352713082800128637365494595926820815764945297679803855727877016360447]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 85614717323936485877045316153691652499460163211849949308751797403149457188417924551532773694163678475200129540548512319064527072439963812016570491822227902387888052191106615023488326398643708297715118774227918993379352265699142086766468935882137302068125578254182281028805801528161613462198842386309748823416764417164418788668849270775953049839342664434522122418333204344294461730548277843080410295563977546058151908899399690271064605138485985993167442866153527348412959414051129733049543444667153815640204754036458100160791518966622815806790095098094564460162559852833188545240086227951773792266540226939477460782095476538968201181145865602351004378685171525280418518391132875447509447549655571663659818520042691139241111919367582060577452336157741777633206859452148296160620905573101173567366424017165626057026429476342386295620843616280967334821879546130952168014812118933593205615096158298622320321287364689379866893481889239219770243204426457703555583393319063005426427879471739888588125659949282544022952235685231330402807691649348086024329550465964988537974395650901206058290961908693889957810285380213381948009148607534677579340330498408052865264022673448301265622763691529003973000811265474721962465107113621574605530699262441483725435814204276674774166654193045156461248107973659550173873544829969020395610154989253139678021097426729235087602562208147964927377612128207710880860585510158703897595618203567666237124775305557937173105624898104557741260496818674291982406746681179768089133712828688307311165333328384625279706743060493594158542045466993119402451681624740186264739359305088637881683338722295367773968132146221654727777024083917065867272466096034505870190870833021804262906783782597846713175162031573255295597939672309257004233026162710053675666782574499138327714744417094192908271455947192586659407521900967613434711848637564374605910834759026816098299874904536114540471150981089564860439896444676650111774620491567652060424624965076255289619888925160835710400146915679959461167589037291314940810217282973821059130026231776066723494846129542818828224433799997975642801089644177086912274235617793623055838413275864793155896947682581875038807532316846349756356651814292914807221409448464440576340219366780484901838983554427069680122846894677909385471969380571884064585503539459791757690072839101012160169321801695163854280889915071732425355893262638809528197304677438147254180143568823709283943168369136433653086576066761410259424558810627639009767005571115018142245376716609452249438993735409357333331335262161423377787826145452573402231583994552272896958514942284103971761844158617071899077224300287882539699246743829331068472029578720327426966833215462659440990394887409238932576775402081802302609750732198461095067562004352891137208372840002595469801194463145476555095462130183713846796004501209684806939411816216380298947811105294889321019448924980428971586551901746913830173636338054753842837311061343958672579273644031596023955265821947034239053761956045644274905567832906718720395728046489059706256512101460659740286675898875564033336482808054806464963517783524921655318397083707578583113599729621580108470145294617533000271580409256813041991848121633717440252774920707687520522774232860362479752081670606014480467972832957204942031692850164212373314176494344011041927204158379754395774387297507364228048590034202879700286200350531367400087220404638542518191768570602864109202820155852121309837257186366722256917729503328449474723680891999144048251216322815960351156303185594828765)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [28559851377683448706738262461388374,30506011845625926320801142173079127,372202987712335879953086845153663129180,34238985495089327314007140776121951,285803330275256584802972368094839117408,10544766670267242386942714080437423178983288814222006818401,1481023850745019859579198114395175669470821,108163253709872121097190598311940256327146248869479,30830976061325863755319075576911467,1211771631611818147094095474111327697509655864791174966258955041937683634814436735315580741786314576336493,7239232804119049745371730425634590856876680098575943128531986326591094,233962301564917944548451073376853661303,1365000885748603875825207972216688715937878905920624254,36997244631460116396829827500611199,305740289611161949215212099532488087169,212690516020761455292052988652118087299,12163081967999850499899420218495009789958786969045993789061,1341079759840499971006083916684386130050996685400184454,25962752094407951443202838046873231,2700651025758472939899007879572004011415184,1229689589549240580778555012349542650931175397446165074551894248195540209527863608609474208403986720069265,110356576607101797108096338201424233487612941473445,1256566526455374231305244319716363982268635143412980868970694117407105711982025539954044738323246005458599,904041075565377921909525143115272847847696676619228840,25962752094399687139712835882325673,1256566526455345706833150394725003187110268307261409790291111397370824708085830389556553514602983778784940,2945653665003042088581688901435088437089965,28559851265248772599960081387230896,265862475865002155865607695309296113330,204715715923870747649659740058528388790,24015403003335005581428613681813175,233962301564917945138945061923259389624,233962301564951795799709984695933474490,233962301564951795799655930503409702587,32453905642403350847595833979311807,24014927625896553688260121381279424,265862476172013705378482625205320029889,751327671079381300143742187551609514912241527158019779,180786690887019922300633359198328100549,36348613619248819020188510105638598,2177944740024889011115678203638620816971463,305741587804222453913786439643521488584,341258444614200906683808091031364788934652587824748234,2931567749430452586125570873036,24015571422418008684149211246237391,30506011845625926320820933382346449,212690516020829156466243086382749718226,233962301564917944548577176378059790035,45191318289781158529746954191279829,2572460977348486101784273354738678274882984375921740784768062143383847598412404493428152962604832887978677690185786955479,2901980534962489597410538748409165874566872,4516285765835455165716335204058,30506011840789484884347094132561627,3723878398533350242383841367773,329669314529129426429441249515931178719,108163253709872121097190618865302575331717933471457,2931567749430542671314674816738,2931530272730134617810258925285,180786690877146625427060645501893613310,40242836246231619401088478442166022,2931567750906282192812317611783,904041075565377929220279179361894662864181291135735561,233962301564917945138872986736766785295,329669314667782341886561350289278375808,126832664753779041601262723097846527196577327813209831845964913563114038098192837940189090,43163374320168316665386566115465123,1595459959802725429652189596414422045134519129371416485,3248480404358008888690196354983,397739251164516792961963947,19148842992262549350840910433327020,8438462950027488275032746026440625,1030085803425866628615685380020,24015403025094932410672598896252854,233962301535207383458027994200604153785,52093929536524157818813,138253991962742876746046859520825104319,38332508888761398464226739822256792678307001862987122070095481747716736535096856102216813893580726620431470139328,19148843016445345784024781799430083,353588683574009687255113186076496533445,86177519558,2572438811314432405686887317872972450019356383779828394265025082341970428856736773009970949196629366078054103180682303431,354245183993966258135752028319805183945,2814898825899734948486219871193763530479562,218001829662727834747198721987784579019,26449272401930184010181749831210956,7405832655303098032851550218666524904986062293192180733902,289791500574969112473386972039515609039,180791640716103037802978328794078910417,24014917722375353907459193165092819,36347989618887069809970807240136661,186104251986539796595883853344057595863,37484418636611283793597867063973848,204715715923878005484186006542571313113,200727545634048443732645679314963470299,36997502145959059028320866741262300,206045106109543777319787973784808134622,5138008103359483712341795285878944314722548186493106168810218704013529957070095899476591716081761916094093281,24015403000916416018380011912566754,30506011845625926572996116450416612,31804799165710647363615147497199590,24015571384941013092152927922165736,30506011845625926320801133582129130,24014917728420868575359661779752939,360822198849347079678907837161645653927793823968414982560399863320260989745440886414393398703919512236803419271936900571234146288,354244615769565360657607717522465986546,360822198849347079678907837161645653927793823968414982560399863320260989745440886414393398703919512236803419271936915964933806068,2177967336576467158452663282452993705252854,5138008103359483712341795285878944314722548186493106168810218704058131447467157145759663152663087436125018103,36348613544293647100473243922864121,24016086405474498940258565040117755,126832664753779041601262723097846527196577327813209831845964913577621738481586922944829436,4421602406377554132421728800000528590452028005806028120045145529882623]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 22771222563646462483281665626475763408349692796516953530092300314635853617654332841100403219685988864033749017647071173963936769073653647567952833487389924338473838093203985964846160833284591236594245629668851836829473605938224581003464209618363873767077730109509721276494592448900009696806238741033412950975276597112375679109904961448430161116001375371015136920712529005021159662300648536379303901233825220863109814731153979788530606369745293179521895163403424431971039597722946268862875930399627383792874017925377355626220247359006563865261720384061328584605952226645821402085343575457356928659668248775726200729737838497842677228172826808465466481097330133034717307177096376634958659270680008644181244048466478866481625208608150735263215724430597775199349556379053352648276547232265696712853014457051541760393453340275285873396962333295239703309491663252219039914160355045236165222833647561427300541593976549087833476025255623247950328980320823020610309818794864606333470956978099048177148772375774730054283034451938974504472074092236463625362641533078422210362582428276562494397996493773166048907888334074081524561330455498853474214484370691990718879148184749209118124874870373284014423097159704659846982604613917708623762992539912996599009785324367549329022941166907999843610122080415870187870943953498403601439172742010371868066269858542586647864822576366165063353347755669659378208901217769274602238313073444118385425278495658076237871360914810780193071228166193777295112019577588434295007135248093795112020994969055077650083661405993853180831421541446368810796269391850068814277910265524561839609398469157307167973652988412811741343366918565210194742120384638446631094287561779010777132734109388686562717954876079734473968803290494608975918612776036487111178402893739108673168009498519249763662201550878120437845858287290601606339651024139885325155780581939973306643338109628439858184404318461103320388238169284865224343942696773241228242043496050091120273692572463732946833376558604620267028838524060864267068708686400806016973698301299476021283589397608343046847391794449132093989730883566981080831347215266238229629907024702514714577404575284163518078050172726297819531289980238048018270943769485548220242946695741530258890675211723742068784315027996728489240623895313897911441603410141587975478326182387274772243323297854968911166242375143901848907478001490660041511484374799377591366405550777429407348594021078892321228097853575962285394783727803672250098257863580337942661695395173485704876317436848735647892231619912071321988573594941669849385314524472347362815460998468996142650783719426352933956707040062432991820777570139998563333447688904120931989758348733772444346977252812105075603815448100146498312622054442792518457594415687042121043220892722703885190004063935096645949935881903602465537551091504410532082257566527838841461399448129706258780054781539453069483098705287683183259916909660967172265183317504966647721090963494940945172841036523456203830026012865361191826218975243647736800314838922812344321727850958375739621787161668019014113989970683215408895042573995510873864674986743370348648834987545264678797464768673708971675738412131242012889184358549172053000096248327012323933609640698359387208656104839746410818843253391679699438565309117301760788893257730659457556238179190388614513846812071690932)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [539746387497260025930386816404320520631783422925687570998591854592,1287202962679106736687261877917840783126101621098420227,5138008103359483712341795285878944314722548186493106168810218704013529957070907235485700110403284003438303239,24015571422416532836517127920326668,353584464743682867896637870471059150861,24014917718748576448615305640974353,24014927625896258540359344638302231,329669314667782341886993695853505943578,24015016763624011405781651561879580,252563705030939839788697532302248220701,329669314667782341887047811617607129118,5138008103359483712341795285878944314722548186493106168810218704058131446802543147867205216175155108965881889,5138008103359483712341795285878944314722548186493106168810218704058131440156078561251239229414120764551043106,24989711416483701102559725712349220,24015403004542750683297541253535782,329669314667782337606862684192157210663,354245183993957794326849152608494524457,180789044280397931634582743388680099883,24014897915335315691232747059419187,249905248999747460172139049569671026740,329669314529122172874523561740882942005,24014917721167018437698118224189494,348267877318712142683245419468543039544,305741993452420571576293064305409398845,32689002921395632641715080909346901385372881898038893614646134302807529536,354245183993957793293813470082250152010,5138008103359483712341795285878944314722548186493106168810218704013529957070907235485700110403284003438303308,200727544534682733232712511959215609933,5449923915134133511258638774055508975568859646809242143623802596740990290487779481918528294469412356513437779,41468604950067456088155,233962301564917944991317048532981880925,24015403004542750683273349849847906,214361797195513018836743863704425421574861912871579464782336642842741099750106592090101862,1756051842625642650310605731466655263203679289624878954363446509438370933459166410237691402347,196739779833645886687998519554443843694,2931567749135250637747737106543,233962301564917944548451073376585029745,3723874771756449886640411514995,1000039293707990480111345146673703504828613267146955793495496939344181549144914707728308100056864093933275796566591768989921938640341254759618685,22068687851210498055109441380161663,2986071227425027306325218303289838370888202611642770499220791270356187502462833723037237870082449834477042882264059451526,2700651025758472910881983727260947663198348,344805887039249535561760661355891194480288683980812498820246008817900236807222694090103600297104097069475910287202473,233962301564951795799818071074105235627,223319390613647755483963414978244155564,2931588303825807262225699215538,24015403025095965428340726094665908,40242836246231619959596413208762550,249905249039367588420165059879319673015,22124778550444591446594293426587290517248579770,36348613544294975410161736666749119,2901971893276794588750624522022908462209216,200727545010123036122355527548980893892,26286993318060046896767398479763653,4679238935770175327262071937408910960139670559812840443015694825325331410754630221310491846451481916519585990,1677031144361581242614537671884426062207175,180786690877146625427060645504041392328,2901971893439053865579837921443282954590507,24014927624687332720740317417150765,24015571418791378817263514471897390,3169277634155644630609611987247,329668097535028352350492895297073060144,2896650335486922270927977336381814061734193,25962722379007763540757770020624691,1595459957349382108992000183049648198050710214917855540,25962722349988821341376621411342647,3169277630613869768457377847609,265865153450081387399248813215248292156,265862475835275876673440246468148992318,30505942510100885079679265815664959,354244615838900884223001227105633671488,12163171762661072547773828258388825762527444209142890666311,28559851265248772599962280142051657,126832664753798944360627108638238521317984601839752752958348766021753268781089017359866189,44645776712778821123447741871227110511991857356963777754222844200671657759286888180389038540384993185058271631704,305741587804222453913786512211288922457,265862476172014912385840856168432933210,186104251986504738041974677508349729115,627198254804624476604223057358269569668279807921521749122341150392276606006528552439469455516822216481116,1039013189662957908797544227617558750794361469445814942482144571909030200985893487143324588381,8440646110385587357759043421182358986901868438330636029004576047766585500189030867979897897003698313140214110,303082807254484881893733984622384093535,27422946905149826026989546490665312,23853123972658047252902510973786466,26286993318060046896774012997835107,40242687689799242252896064964663653,4437010451524300507314308258150,3169277634155644652601455581543,4437086614293658086721343986024,24016086405474351366305971874011497,3169281252668745956693143198058,5138008103359483712341795285878944314722548186493106168810218704058131447467157145759663152627058639106054507,5138008103359483712341795285878944314722548186493106168810218704058131447467157145753617785659222544850458988,5138008103359483712341795285878944314722548186493106168810218703522804665033928905546073710996181922579847533,5138008103359483712341795285878944314722548186493106168810218704058131445473315152082289343307376845704501614,3723874771756449871246443420015,5397655544949697129464526444912,5437269626206829298261298420081,5159816296010221388152397011314,22068687852418981315028874801879412,265862395022568250143505071975924013429,28559851265248772599960081120139638,28559851261621995051026607250610551,4679261338960131648465178200959081137488647688352920076486501070015404711558471601711233077204725429809813880,2931588308253061875310080956793,2931508511032147689380639906171,3723874771756197669658719721852,24015571384941455814010702051973501,627198254804624476604223057358269569668279807921521749122341150397721123958393206268752171096580999453054,26611719832346299201820073306659199,204715715923878000761675388690687990144,22068687872975737888951016173574529,314021115398985119846713055998373812762990336321116711050407240648816444520759931385806215851877617267432918205176194,1377018814961397311337922372282001047773227418799970691,11280538132163766671033091220603794473461703446645128141188,1377018815095212671564847581162046185396555404418619781,44495928696170856152850662220863079590919652754705704736847745349918144469091024547416832229276821741338777196934,163706025371154781616953599482190788302644208736647,110356576607101797108096330946540970069349691234696,32887310717063413337113088666322112093838343510409,84326752130848025202152369669366095077199736143011630433519908337797110003275726921928378050925157486085753903498,166626084686108871560694332545982509267560241240460,48552154674371923909006,43829788191502278695311,55635704398676391729552,330041766593454182076881297,27422946905149825990960749471701394,26773830569670458128924066040617363,5546251880586926886283386460564,110355506171332270396523925940045996997198638979477,44045426392707971685931681440018941903748542072752718152705068003057218139892700083450768386583485150221550455643159344028054,44045426392707971685931681440018941903748542072752718152705068003057218139892700083450768386583485150221550455658553043687831,107872386159347065404812297706829627713147262336835170689194392,1624998720284922518620356310841280743772424418754689275845230510377754114748982543529873534167776465387184216954906723817911237559412132019280281,218001829662719371528303426259027859866,108524213413721982187621044777635611778373124200866,5278814491212348181706250033571,7282939682441825156102819972570534694166056436853437995440,329669233399483757972621903178487044530,24096740695467087333124574486206900,388070205934956382462777783,26611551472500956498200064340236728,30506011840789337598651277476895162,5279133646005376947520297605565,13069936163378012648173929256507739841480794166447669615038,5138008103359483712341795285878944314722548186493106168810218704058131445473315152082289343235297260628711873,92608436581651423226659007976780499443167662183977589790480837,696981374021534851088436015905430244170200,126048834611670782185972270201025114087672951253127941260207980072748518717286120272761779699549575643,1512268523614759770305435925492003201954873208850230776820417319087522622498281657930750121501402701107325679467596825405950865939939425316346367]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 111092036803613078006262585969269585406636970646404738657015936067892131276426616895773529756373033758270652906672148076980840535471532906837503406194797165427675969184432925695742959429366095508052877361548776894486535168091932307512142945346243731629923532034202869827156441423528495618663977164083995349671796580732635281850731274715801672376281224230292702586561859396510013169206396040929831100012613357859099314651682262938011710959858701000285843141513149847083485284685731121195185136080148684981243228310341844480249077842466022631095686435040379057235798118650419317393212841488704116085452221545484439413203520681073239921794422457082149028400217590870428672348062023021352906385178237190883068603301829110027328245722620193249038436823242988508845160207336156408666375521910440800620522737392110218260253024881149703980157026028578829684903279309186125874167705527361380153344171895546609628949994534446588160796725063280938611791248041728171919887335283249035569737286944757990735599296607143376676653175504210708251157371266448634098212384047303240116132892357473637040850157339883867174435793943266405492374397673334510656347151202664295140048825706916449405094839479131677136667191950139942478225208569237486802968723673774945225570838676544828912027888483335555588747687479996951125490943252884952507360670291352393144450933208388393315214912392593882649572941622244960013840339314698555673666434658322915327312680344310654493669280634553344520989051902146598784218527982004713093366441189294393820474561763955261523198721086472754444498838036105314032119169078517464133093677705011039326991361850475793278840883976977605499472715196271564123381465386962552182110760972029888256096441545407942234501308894213024497949707611418402014114254599547312494697691060878661800064020317771264282836591067218133535445417224103431943163674273671960100923270703628370231446395273020944292237661399763790433612027313176433173868500952514629742162578364269061448678649562649962910365828484696754925023855889298593889459851388860487076107094254912682159029363818119370333283980602975989088512709941701135493281029932310173457416073902918237286225919050141643722909529505949752304664301340508507809274588437467056997273832421931543800614875952296911864790312048418813509589174477265335579756935798833151412705908769963253981457856532153736801938476431290457243819433774732576249759772539844766174654853132071138574391175019500734699323932225416953774133766405434580605289750714627587934967367396211820638757456473026853746644733843121249072824964070162206110370821124252057065130167835824482211735731353593677093218980073301365984548700895460507484377347709938640272900713392690456458662203214611863434478012736684130335594927491717072519732632464081855260412177503883766059117486453611025182048235429265382270042272340333670997617955672376478776737436998307580565677377713615572223096561848508994887012836245088479210298239691056086177157872471888874324108903979352482533903989000957160546820385706183714769039385710939872022939651106737045347903192804598551152178628650196981794809860574266561986626590470628316507785459503985148796440237076566866476807779986025322300698811576652258834566167048275704612707133456075335940810058959418165732379833094579913663098845218421987593476951012852769671718438012646863724038050698228600164548412500147007114991193442359480822282661664437743542572008319580294522760764550388925131442370791084938721039756608388013835197865203452248338884918098310592200251509439854488993420761)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2901971893439123215611988925883110001842697,3495972896744041673226151107132,25962752021863399894898354881600061,25962752089563983933311912147688016,25962722379007763540733579691072081,8511596049720590567730787705095161705154485560805000834110679479827796551187232521609339081955962,1110983119115099470177084215387173227749858277033824358863149696798144083484825877955831993367215015565948,8511596049720833356891724033583827406196004543535969007195019420575816345721008815112485584607874,10385623761770341198625959405951620,1053713460474265207640304190184732580617089451913910935,1039013189662957908797544227617561563328281727845283091683589681614596522572668879625145916058,8043506418802142182666729138110498995158386073988648508067,8511596049720833327235378809346661566807113855964223858211966008628779183122341321669127511841447,39593719909542588390183142310386345,13045727517036719166927110706241671148081301497456006077099,8511596049720590567747976587368047647215896440290316819116226701762437727947736760615724000582317,8511596058175996227584395491071011574358240217519894461776123656384106220688433648475732847991470,8511596049721319157521741278394478924054431526397185444353463538357264142783512516300701373143727,8511596049721319113029534620626178837632690672240930995149735177950229348038719558364891390778032,1039013190695408392084918362411344613484350441167931436683403532645276225341829254871049673393,8511596058175996227561778854615126435636349448112296231089954403918263142488579835218977001413298,8511596058175996227578967736888012377697760327597612216095501625852904319249084074225361920039603,8511596049720590523266625437965742662503227317468844218455005368221819960035520262570697300220596,1030352308396629253404970756819582669700243669437759095800484555468401126781130269609355379228055093484213,8440646110385587357765011664269693718931933822707505408495576517027435995074476670417442637012402189623204534,8511596055192056883228994247232417025455758989195897085964412850730482076956097381964688279050935,1039013189662957908797544227617560759663100169119311546832675091558055685967973380589227186872,1039013190452515495007012722654355006787086129628809707569737284520011471841454167698022963897,1039013190452559959169279852073397658045329465785425363243848890496602623553713206339804699322,8511596049720104826400794160945066768592055036374232955647321456308309753468689232562175558654651,8511596052208117331372359838728867211960579328662408088532682180738566540702654048523191752694460,1110983119115099473161509471514904538820248767478844244319621468216276827551459131319999402883958572161725,1110983392654980002994067318699932398484602482318635566965289059416141086006300472898425222004038101473982,7339766774709952440900027326674952975189720817657165478659200642218470898585157679969745512422519470794316479,895967623866030261982433904733935172523377962224527109937932759835133606499586124111545036455554914032320,9101173711790894884139085590835373468193548032123830676718006116422624484400202684544975386239788210293152449,1030352308396698514617762616987406881855456468627781743073442562953886658959820229607494097389686332955330,8367254154673771570201234026181377544734542053492402087402898137875830921343061913822837310376940631832500931,7339766774709952465344458981980383128357035612335514339638634699728137819689636963382110157052860713066928836,895967623865960994304743528073777237348270948771425090287919274869157448692533082052742872471440264895173,1110983392654980002994917547595749404739228774898905098082704041958670880575086497235579642524740601617094,1110983392654980002994067503973607889529753416878539086770130339697976276596978981555255429568363103361735,571203542124207261395920503158747268682085509978579769905748579757426736856132655109512758703593407748808,68544546035089997627188937660914504607053671786775306895965835834433503371290927594353959273412426857166372182729,40888108580340687958824572916364171277237684844988325107070602646800996791129884468114721158042374037023286729418,4640544229233920592755315663359393530579151233346571220342274291015055613017136415976923380067946163973389709657940007627,1254326782614442271513216880292965989459651304157099963817076773488656579691546824851682852917507910638284,566472684232656322357826606832252816844930294736420954963979816337826473928813098584877725729585840955448393289800397,9101175952629596184531380610671195889948899959420088265704575823615532480465115282264049752394999395338263246,4640544229233920599475096702574001915232571200608683460048549075076727520826210161519901481858228844096828067767017118415,8440646110385754231752193288948948708828836832667924523763638193185311773357655129446569387640829273023027920,8440646110385587357765011664306747187487875005243047952058856070560930254032614610075440498596152706544540369,360820133009063704051152334356635172075508056659990267106959917081044731173670431579605439523113430699286094316960649620303747795,68544546035085349151982398573653972014160038891086260367942536103714898332951368592621219578396116730536878250708,1878274001205711815486712472771217952866767393244835129401615585644719890601642523620488092378,15386820631307650831626363370391648367188868458476555515903767030838162205773120477918204635749083,4650382417656082850480441352471130631494727790076128443252271827158060788069063410579369004479746708693299050399662185321,9780049302123388451842096777970368282894795724569707163255098514977263346676408403616006894730191650215271276,24989711416489013764852949767592814,2052702877929124645903210152585007542147953,2902234423838251931440130062349815307672437,82523071487755204457504678573758888259576858904531919297979066867569340812130150955002231037279186788186455120758,25962722379007763540755570997369719,9101173711790894859690674256702140374272070933838957100882383560839032443843099067532614170441234187888466808,69296079661577624093239572830249386834938708377571694190426135551545021767662527133837377254028182366965901400953,4516285765540217175348414258043,30830530399284353119661683441015676,30830500683885788332508126117272446,24015403004543193477223899436587905,36348603698803543262541502466759554,343610791872621557239770770623390915459,107069505615490646057078536305330157016746695557650399604349831,5138008103359483712341795285878944314722548186493106168810218704058131445473315152082289343361420040427641736,3169272794910591327533938547594,27422996422752135257797150006942605,30506011840789780320482649636117390,877108569188086326858592598543887985618277684290802119848149228433,8458994099313107261154263942276366204995974290808777235997213851408896308249948518914895016805067825891875754,23728934877907250036687133182407866278515841965,69297290637808579782819385672212137684523441744494009767725323938437590685004646733440256016279782616789275483063,886073739766463936135585282934099888884527057478982585,26043059639074307014221981877902266,960911027232220818239393647272359377425656651473591229,4242321845751000509274291622072575882432573820935027661760,9101635100575282514927361869397561922555217388442431325175355867583775421486194323091909139378485146595466177,44645776712778821123447741871227110511991857356963777754222844199575130008984114600485517398308315518018449939394,1595520254550901872460393870129360730479366339158973390,2700641055169211539279876315016958179711951,343610791872621556206735088097146543057,5120677323338031513768032312276,329668097535028352202810854116779629526,1110983119115099470177084074578564629531292917901925730714845406452086676255324277357272307216593616739306,831378412617449540781829156515214156254829195401498844044684011312766288638090659491740603131479409306969532244136235295425130300712356478084395895919582207]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 13368872744680487186066015109646108426412583384273783271781619537372221674427523982678561634400007402259908990360659106256474423229289695015175616043048455023760348020176210810174450756968193309833044366503637472470564692588539766368849773523749691649831458637453254853971681287052172251620735980927338580530240435399889008434394222339563684908830257138265153179692669825252040026517484298738472198287167166026098700432783612756105798877347028626699703990900951449211680910723716621733139716699695443962098164286963972086798605095811281215744541495025176356181907788539908951295829637231019902515102386326314998247667831109364846466459291337895380348758536538485742580281995814575662139956451562326791180996587253542578267605327783661394768743437021482389012884620964467082511452436267925765188933948308089870109116265153969831858581438225990442305965901092332109347310344094188869061546022272513321675771752883291636163897572513721653142672889214021642521769829110771952160784570504379382485294980902333304620369808245818810812422615321882604847582926974422746591112925325349827425378598161907619170207661701866532331631267239144702096153024531237684889891825363563483985424144358429945338976737103526189935033652696153056338806359104736119315717870131113952979228794811175594618796449572326529518701027835143423527111571729682083786779301012779173759436212846600590744828325204942675665720136438854535778999169885151378971138118270942260356044320850970703515599160224037025046568998974608301363850429414094683188158124384801761946315919017402135047205288632595133910728569056035647559175614788203181714981406726785268002486512391541884757645450048465926964051488231900000130017970187792660761455131728251056000478358889394735980189524828983055766648893409622445946914290257837557795146990730171479546722867995472206913100387249182574426047231415999139538269128234313640433711983792663808891487860799863007399984050635849208869305144514931788258467502632129407750139579150545082529724646389315963749688117765816999073101433131954876799577120798807489802394225733272202282719683271493116941500787101681168211636258831925499890821730803400140574573485544837611317396654171048967241802392790200541647693441308810782884771736953315917024813812107112516654903460260440762564378911612376295857338271639187874261125376283239803935834727982262069237491822260709374815838437342543860607540435422696981630227338043305825632298849281174753064899088485645614253687288929131154905967304175524082667847653739725433284493410310996847457248320847781258087506509875384333017947411121732274468349454100883271532317800430387994457976924483280003788315097872617025605397651050690364926591036110233781519713056171507444044743213691959813931319616785329267545609213235594820849163405640395178112853943401326855971158632492736528215453598248288479737008836212070769379902386140813804129861377547396562926843623175843977087035798018566434278672610454218199226786833025405727437947313984164415394750011183037420935899581657030166546650874649922197064853818782805067130504164011856064537500419851161495708933078543792857828932614322780020648389486854576670800)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4516285765835365080527230213128,36997412993724048735553802916240393,329669233399488593970904145081876880433,359576863403677153798818078271645522994,2700650360008570948939381839642366060174495,1595543630771462623844256757371095052337394431509503205,25962752021863252519119547878776068,348930787247542048228223717425398521095,2836646320513669412425570823782266377968904,329669314667782341738987399898625220019,34238985495091836323404952289516980,19180029382980763326010922409612572752151485877,344805887039249535561760661355891194480288683980812498820246008820893391402251045187315564245839231167110317911154104,94768700857,960866084763298995719095220484887620528316991672524221,1481023850745019897055898432343699773169086,34753566459996380427636555832741417969961038425321494710164937,42269215117469833962630544577699274,8029210258143395572575752797456063657709018574,571203541823821860264391622153804894061041622943926298656023788155379985279365278950573675092176340622799,4679299417081505885355381186939035654445419216209357359228561028621534438491669188953518187771684914800467408,4679299417081505885361349430026370386475484600586226738719561497882384933377114991391062927780388791283457489,571203542291081248577545197235124587961568484614781119079476942851763057236583881286834140143557401484754,563979546506720717335901166481568892961136856560220724683259731079417205624894376779385892698498112001197519409356243,563979546506720717335901166481568892998190325116161907218802274642696759158388635737523832356495973584948036330692052,563979546506727437116940381089953546381104118672460430958043792751325014698639919757487682981178235439555628486467029,4679299418448537588350732186338252157250106467633423412005071833308715228040902964003723017880541066409647574,4679299417081505885361349430063423855031425783121769282282841051415879192335252931049060789364139308204793303,83575218564841162986833561106570793370320745607523701234501131015070911707763450692499930989270978838188303424985,196739779833645886687998519554444139994,1486468365370321746775119793369729260953051,16815703876996580739945405455302284090326228449,1481023850745009956058883831352976476478946,356903071761135192403415331643026677220,467937156403009172342026432468904029112596048014658069772580943532324035921626228572616663668189273742232226313117159,1110983392654980002994067503983559434766234569316875812030877235373560101210643795884505611296368622673384,8367254154673504535154101327632610397431334601229155789518997205251201187045002357897203531933069886403747305,30506011840787713978833449515785706,16227710442316818661999646230486508,344805887039249535561760661355891194480288683980812498820246008817900236048986462987084352623009176550501504375692781,40288013329350044786158,5138008103359483712341795285878944314722548186493106168810218704058180461420922795479839788566729925865872879,13069553010992042246355860416995210182237063697913593568755,30506011845625926320794537317670388,2297891170954439507351533886968,627198254804624476604223057358269569668279807921521749122341150392276606006528552439469455516822216482297,5138008103360017880232189113907438700673235489216193942183113646353332164408700134758957562030589197926112762,196742457884339277362333386737383153148,3248592836820578433420333686269,290171713678017475651083774,1110983119115099470177084215397124772986339429472161084123896592473727908098490692285082175095220534877695]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 321535660539314228495468843743071117479730827824939189314163412604208752688484920784742705076095516810847996480948739851807455428035590606537681991383049438400067969369665744255788620880078988872775412856439753649946732392168904129100668430363028006818057585796570281596132342745368896316936522326273022743021158494833150371131291147923457694911192049302194046362875291518049339108606504415720216530811224130890550126104149605939571315760483899717266795924350395663762560004722217049610439997085668021840189016761786912096471526464328376804865187794815646720403662701974723097919252412795428401030262152214444954726410769697040494597035907638073681863140802376675034214373857930889166662361702410423289815884968667079925522713013708617805593534772302829075016433269797262570958246681421717634057591125823409145794755449144097691603200760538432743513962169184743243941601546393198040720677571541192072328523632262481406968799994853402825355899592249659386133545547284521534330983828810455167577294055481760577719648411052226040102680701926819995306370236658762871987725428713936102089338033600338200966486521906591208356477030014794075787809925278155647439898671372091080351078991968040612520624317237958772049598645423467699091524303211643693878981714492322547900820571477906900776252071618453603482042303662895588152715482773238250501790028639485877225668719599606045806758207661910450442362123076707661539248993247685321269873741706542382796535551490634677470372392735826738317368664817132201247599981998778658615263365153345409462238462921710302782443484562930814737966593650569151006915702998560554647903066278933705537913488465270143803729672747319563761633931917302418130886649493976595982662744648110121772218251610691130369765544143631758455099803322280964539369604722545171010297940833456503181386221699307719951925971685699455211604441627803088738923995789069631602714004337508670553335161709764695497794344944938042245107740521464927456407923470699898305752895066986254423769405639948496428903345523262159380444737183669519211583355669539326836904381210733097780722713653634350389211529784197493486795429461926702185611853389441673657613157494352451437753335891297269544705899081603150066729551443748807356185026688006740717728022591381773191030683054448038999226092162620732177539549489764721296113403419167479563800092267924321785017654085253972595684184228913411839327358735961125719390358315791672395011073367569795855706754444387182795005422063575511459237685568853887180125993260695406595997725772312281567015512949669909935694751360530086597502702370971131257862962724146002524756614392262720351154121794656063062708135386934645557587200392421010307738498896962420970000193857713615206044183482619506057222656163248218974041119330759855872538181434310328005008663349116221995112159237133650709293090346920615791304381011250794298759045073325088376766796998282568855546012923951142174203303281295348846956464485032053738687677620361127409714782507470891480980660641964453740146447152632793325309667894871867696980110606908)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [571203542257694223950308430763953288929913479244225010914646126624921970494164682116003063907660043755008,5138008103359483712341795285878944314722548186493106168810218703924326976275973406910448843027197267089137155,5449923915134133560147502206083175046011556168634318008859044044723460305755961602432787883074986595240222213,42269215117471162128203851665415686,844453494795871499948538522836488121108564179895265860357800403067760125218159978722660330353516896951830,3723878398533656491556548156951,108163253709872121097180694791625973284947055877659,289791500822561956476607513468725763612,172633694293361237922487817812797525340344890065504010957763666570450933824937909599990397217758894728609215865792431856942161443,47371563053654512606758,213350911039757357404988684168257969708,117293223019939310667490138593108784160215018872367,1742442458415276322546730273846432054681141,285804709538530755002259443099572313657,388071239078751689385287227,5138008103359483712341795285878944314722548186493106168810218704058180461421166184395083608611817292075998782,69726994871911111882994000846780411591476067663867746511757346439265927508161518667170350863292145216,2052652361666616801837239256099342342266436,563979546506720715968869463492186440265376433167648553873071551973939563371834142866170248691514586869033985254727238,109644454175802172796071453675389722239641341543424546579699534315713090075657546241200779915956428362,2572472060214912604066561728891646628631536616667452281929762954009562730736552611686037982713240762900617894350196678221,1829385137773810139352426881413745737987317315564633137634143724297632070587874509165156212306,8337745602109650680704092812631174513895288694550258884181,13167719555614527817531649824205329782929833043260092816982,21054386332405059184725777192904591773205274203,5138008103359483712341795285878944314722548186493106168810218704058180461420922795479839788566729928281792094,135618056532604915307307888424601458858997771416439093575414413711631695259948253287080028962184863327,29089035098830401641121909763013040066551153582965285435065198898209552039187699643376903630948595599815221676941709498490465,344805887039249535561760661355891194480288683980812498820246008820896680672970288189968588161378855611899483491769956,44375954377103095985407639094035327423662744414234858762347392400694641744803947775601565048684943337181318642926443368128103,53062953329440239412203640330120094418106303612251196170837775042643094905297644841762935750596004216727142506093,28559851261625537006045940329487982,576292673443067111051369964458229253322524076805703145121921487220262401372719774001475707034785921837130329333276274,233962301564917944548577174166419578483,25111423198109535113332885581654124277511383157483258131881596,17363644247759757676430328708734590,1496748683559338275923789573420080080966150396565921409,1529978646076055321957495859084146369470084,552514816676287322310942345,250574081778457597195904783995239505546,135618056532604915793101083322247231055804245916315350406769716500134899467934777535066703858187214476,2052698227172434172356616876867954600418957,1110983119115099470177084259851335384451335771036062003243212516021410955873058914381359369805469216513678,16714508171728172569941815892156048,25962722379003040994113323095039634,10293792984722659326434615438155040902978483415894974369099460408949866994180249005783584402678545459424894612,107066489577462889866352630024235140246282740528980237018570390,1039013189662957908797544227617558750794361469445814942482144572107119951855807817640707202711,2060145019929749903983484870296,14318020414759203727827894992865140775942463130,122075109095213681654216936849817322366774080462274877135680778728537786760853846158240734870222221641668004421103432197062678859461458763419,696978715322273208258412663338382350360224,1023782637246374174374468139226923248000974142375567011,696978715322154366013312344543984573587108,612000741209937817113281459475853203464561345524741350906435821662478451717374862509383012706860251680260952787361454,4179560028158991884237173530287,44542469366282470133262180394639024,206045836910182508739936355867989581489,41038415305638213285409499674558688837942808961840598432939050901266674801223592274055027398977777331978106937016,26861702229149930004153,571203542291101618936033517413446847045787807333227618255537335976957469715129494441058764693639824252602,56671067013093254335383215819693601407963613048565048486578180157712557581413294044388080799278260793943401799357,30587775312967424449863800934932160,571203542291101618936519184636503279313517672809933497982197937686720504595442457214900047681974524026561,14604573000963122890918333606108874,16588313325583431681356937022001238004616903431234587846043887201369861585589967935697405467533003,22554980399532217126999318346276556,26449440761774346104072076018163406,348932491227475346269392866984326143696,30506011845625926320794541882089169,20892646864586795759316194190902671780450075600534528195665621,44045426392707971685931681440018941903748542072752718152705068003057218160848441354932304629286307458408947060160465238859478,42090562382720890571503986981920311826207114743751525734893311623644212910215067030478940140233480145189327707864,24015393153007870083274670648598236,627198254804624476604223057358269569668279807921521749122341150397721123715004291025670085844151692271325,285804709479109633116561196507926568670,38332820824733336751064456354505020515484274138149558402892397498820013343420310814384781723169121204184125906656,14318020388172696730525442357800960131483148005,1641610017960585033289444678744379521547615832221118480510322174646031308073189157882803679298897645831555947205782207281058883411688,10680974192794213369883906075075378131764316973252709664677690183683205734347358174525171729276650,467937156403020371065737341862803195850908686131282496372249235758666464624949344408386458451167513189801185828249324,4679299418448537588347250195041737742527135559731102339264109283266429244502735284779930105483065944008924909,249905248999732954981413646404211711726,16950243382032016258489582540312572082906767092,5538029581334041681234156430267119282559663712669198979276620853779687700596734822629280542592163612060284813661670842102,24461895495065823693416188340550355934316155794577575929522340880457275034405887036094177269538299503296825891478916097482487,16950308711590272831140363584301844052973494009,159522937622840962524201858569100369658,1039013189662957908797544227617558750794361469445814942482144571909030200100287639817510035197,196739780002063761798353350045605306111,24015571418791378817272311907098368,26611719848063515574542745813032706,314018409584281299522325112045040582277753464816873583284304819615835885766764331784809616550236584724113170794389251,4679238934129737283674315367351110092557807534779676814044216764190984727797098184247371586211061937398193925,4679299418448837973751864140192911327179125301445145069439721121716745573016122809027859560528738603210219271,76562286963455136304226447431429390828647437490420135390910784959994702881656317436368581985118035725,5138008103359483712341795285878944314722548186493106168810218704013529968369345278890484575794013435567644431,169708075973042943899585259983126299908710230316564957899157596188161287334314074553459320384503329600338446593501967892811869201817760014098,12163081962518817783158759987986129997195563074266295967509,13070103765463135331502226614322835946057890073998031691543,2700650360008570947729570576312198826991384,13045727517036719101590237639160722680409099958580824579865,26611551472500956498200073198608155,24015403000916268444427422236155676,7339766774709952465344458981980383128357035612335514339638634699728137819689231008176070496891903569844870941,5068996596754191876322357357470498546721096951831635387357164959964958,343615579333458902830439810956124036895,22799647050246374306324046809145122,26611551472499923282298785941790500,1617090935334447697361250998844663466663722,233962301564917945138836955728106528563,84326752130848025435824844068031816198936907751530248372295075602598861576927840529046416344955990646811862867764,2177973983284185192088931761632634967269173,24503042583965442486148619364933430,5516518345920857878089835913018,204715715884220399208252957143729348412,25962682735907564281258820534017855,30506011840787566422932642013617985,74707121711806404534389531543582691734806112031201770181878011783202933410058404344619105247571978039193057206083,18323973918710024800923986235522662174992366616600784450241159253618235068036336486249713985757000,197398795817199367060891443150150803289,16555109654589660577075703501846798135405575482733473563786071833259273544017716515316373336989549,128627131405549952104529320090909648764060173868910,13247862305009914000015025851476462140643614577,96167538006717522145164910081545658792780958831146947136572203495825517570861600389648215467925460047812594937712110203356619297477695446379808463888244,2956001673348795982635445307198224810746006759558796941703221835787550866216862195641069764406140719489609026185415155851883628830719]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 52907931919358135263931447326768972961149064575016403569483136990870371662059935403907814470028709320988434538054226969568032525156409898051864675706629632866519457625977946008889154349302818807593519158445722728210366640118278257345323969929519944741794661575059037553758573892645336949971098404590765377322108866614923453345901820448563871784926120227198763962735822764738111698172365361460188681168842691994650796541101191410775944311207570968499007662016656184044175524398302790639357261554101271007801749476419719739545201835243870786169912509402779596091714169384785296453558040404825430465851774715936692774628230247579780597482739046256329438377638387800345676295211543954937527419343199363128641929455145918815028079792334651387633783176541375052665804013988079387284529276352364778754255663373663069759964634405708674570523939370267728008496430229398670983244957273540824979917581106194835463523443816220333032259640269836787555065203686630782155779143838675502539582720495841367916544647934463168540469140055679951657274781852636069237471170606017707042084651311970732274935178661550249079771819423571483492107185563751686446634269201395439646526711885430290390395510657640441964213556019736529069213170969988002588248558915053092061252710759092572379487160901076865108259411264458613323390092291541577518347804853770989798585281977640735124645653491255370214927862932759599884322703074589630951193379143463936641712862070456163043537543892066458865411827861954489031538428945495117691892543405164557227314717397006320623791819771987231254902787488924169456107300368058935688622019853737042978641723755298415593531815629566853909519225375305160462038395293787225429091275771267790139248364570584451716820070643983639169189897489427222819664528047118464715614410477988305204624491138773263554968840658292570317937350518279982792766661798594079030689931473282553288322725127503424269400258001570091032306827105962084762533405977903976076194023713972939258826567678960064946643671346308580478836655391173438315676359319457380064662171338666903722149664027769358589549912015970123608955626747952495567613940692927284236048691765893929047923115261426866881180071269908906990459218772768973979413779014444859143317305386312597302222828187476662385960624464176260202834088689596747266105230511545642540433130049206036087737763576316110627082308031241717092992983919882158277764849507501714178360714109338967009420027705470935378222815137401839596422287466659245820708779761468545907448173804106461428786522320437470975631307597787828075103638015614149615125729406406823061006185586817249630913510558588819552803437055678137869951318012129172630074329917006552616668617263577371310568919205570608106228633371346273730422531235860600591579927936442261775030928919195716370114055477616426803823692048116295540798660973083282588423111322538998027734749081523375911878873224081169737506954078261659547031651839609645275795969441023687756619789013251454294020793912902852345069382282652447001545146444657937528117129821641785690319315178013859896527294077462202372765861193806698296932617939222276866265153744531056738389733017267601658190608511389633218079501806419998606426453143432600828257586702075816826621867204474221711164135043213604867784238485228287194801279774388525441644870128358146463694380516066450646929573848255884886588930361819783254456909181306677637135413085153536757563624231976883734620616878476538133622978538)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [186099059659935638877296115249930477604,30505982130226771093715440998555694,1110983119115099466196616222810023191553615171228377077650005994167869504815199452033503505214972245418041,2989205154129295549692644940396982658408507,5538208122276341453330297836856957971238246009711665036985919432476360133283286077747423624891532601614613247206594027588,16714607140439362303886676357587337,571203541823821841363983533194811764090973950929925868259878421192846310734874220054329060291291128111500,353595011656118440685056017081438380429,42090562382720890571503986981920311826207114743751525734893311623644614339962193382564521294970674542177205461390,30506011845625926573037897087492496,627198254804624476604223057358269569668279807921521749122341150332373616337149518557425197180046608015763,4679299414620748524453753103931897971433258606017952712799890534865531722759775945521030911840439891625353620,4679299414620748524453753103931897971433258606017952712784924026411704417413054827066176022000715672907260309,571203541823821841363983533194811764090973950929925868261705387556827602875919496702646207138258661515670,4679299414620748524453753103931897971433258606017952712799890534865531717442620533848415565589111599192449431,4679299414620748524453753103931897971433258606017952712784924026411704422065515111207918825118444646194848152,571203541823821841363983533194811764090973950929925868259878421192834347682912155811472926012352757866905,2572472058110471571912848108268286822209867258823379955337913446001408923382867166115996103380389427386402697500032082330,571203541823821841363983533194811764090973950929925868261705387556827602632560296855915011493774953128347,2743954517935371439933719887844541460081635539764138583684381470045352884719353758748688553186196831605238396438278414748,3046561925523681040284022949241407272551931156155569344094117142604920754401167354165774365261813313907787527709677167005,2743954517935371439933719887844541460081635539764138583684381470045352884719353758759987883616016139525960005325468836254,571203541823821841363983533194811764090973950929925868259878421192846310897192920423870309181658530685343,571203541823821841363983533194811764090973950929925868261705387556827603606165475432766607054238979826080,571203541823821841363983533194811764090973950929925868261705387556827602794809670164814253992534249415073,69726994851540752119626896141944795421261468619375716340317190087017371915875782248038454378044170658,4679299414620748524453753103931897971433258606017952712799890534865531722095161947628572975388536361485181347,4679299414620748524453753103931897971433258606017952712799890534865531734058213909692816126670705082555802020,4679299414620748524453753103931897971433258606017952712784924026411698970901017550106748249234545060555628965,656327998529500117551435086813444477549041388478190595131637018717729421692427710832691920207182643583274860643721638,4679299414620748524453753103931897971433258606017952712784924026411698976218416380407586210019316575932359079,571203541823821841363983533194811764090973950929925868261705387556827602794789858286416175935185928429992,571203541823821841363983533194811764090973950929925868261705387556827601983453854014463128735355915837865,571203541823821841363983533194811764090973950929925868261340012147494877065268652476949466279819459273130,4679299414620748524453753103931897971433258606017952712784924026411753421397123730561740349830402667572208043,4679299414620748524453753103931897971433258606017952712784924026411698972230570094155883491714261872019612076,4679299414620748524453753103931897971433258606017952712784924026411688083859442622019928451817956843926430125,4679299414620748524453753103931897971433258606017952712784924026411704417413054827066174693799113567995273646,4679299414620748524453753103931897971433258606017952712784924026411698972895184092048341428166165401891348911,4679299414620748524453753103931897971433258606017952712799890534865531722095080817990157040505238468373356976,2824649826625587333360467361969635581154342501343831305540215529091350853347239366555546117497073204023256621729651466673,571203541823821841363983533194811764090973950929925868261705387556827602632530581457202812543610602496434,4679299414620748524453753103931897971433258606017952712799890534865531734058781817161718078294670429460210099,4679299414620748524453753103931897971433258606017952712799890534865531722759532516974779249712968646537617844,4679299414620748524453753103931897971433258606017952712784924026411704416748440829171298905707980780042559926,4679299414620748524453753103931897971433258606017952712799890534865531722095080817990157040505238470789276087,2743954517935371439933719887844541460081635539764138583684381470045352884719309157258291491939913760168693099715266453944,4679299414620748524453753103931897971433258606017952712799890534865531722759775945521029583638837786713366969,56670314736581668871041841592437055694491901798665959793138316451664004955035539677652791923899660160100714258874,48102831394622725255701016375349554218625411900691620316593935461301388209564630030764551113123608043463456694715,1552867664385147857097607308663677307660269436371787713105434791710552129483274907042351621685186788149419674774496730449674997178812,23139531379716811434888948629255254680816373771008666054891064408015733204850938067796158432358894146619408845181045866340797,4679299414620748524453753103931897971433258606017952712796897379512278033583294798983627964216184541777338814,571203541823821841363983533194811764090973950929925868261340012147494877146388387371241702784028792431039,44045426392708423376743270245791638815389671869754059614768082558568522083623884284076966105555135486411985079950457171976640,571203541823821841363983533194811764090973950929925868260609261328829425687296448475197844316400019153345,4679299414620748524453753103931897971433258606017952712799890534865531720765933951843655774283127197098156482,4679299414620748524453753103931897971433258606017952712799890534865531720765852822205241167601431408093012419,4679299414620748524453753103931897971433258606017952712799890534865531734058781836973595148008991686358311364,5138008103359483712341795285878944314722548186493106168810218703924326976275973406910448843081240461812277701,627198254804624476604223057358269569668279807921521749122341150397721123065927558746489163742440182620615,4679299414620748524453753103931897972868902729281802502383440552322695882024988286077430231431816035143098834,30506011845625926194667358667448787,69726994839297648139218799105171969468595461426543117136156194049811392317049048373102368712695063037,2923872924840597328651607569360796778832382,87498540587370195926088958567017497655413284644886197573039637984732821484720746760306473175668072959]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 61409477239639128364995718118941597127282997764483875741477500851291900986955232515843740115129414026144485893454374392388159818296298552392865311168996161053477827652122821792700720004996656687381035245348049536748000371989189518663033867301149859661412255939521330155243763571627998110475519621850922199234959728715599913774047620802169680906040495443515317933293737322956466255451461340187352139515797657112326500923760428816369640068862069407734788936240640877337383866075197474813341322128592125412309959187228664234548964864630236675245682573573296097253934558696130535203638104646199323270907495947540403309607638033780730000692851679443864834935062356074169341859033314100985438799307762225012584550255985447425246723691550601195315118824393536671418600052784011942898389273088247366733370946958459455990419355101689145460145376621633841921604365881958045926971137186466746227854862859938169007331787549362411201689847031750877789459181536423762613935917169752328434892933870391746204968328765103691754885349881787122566839464728365149906236075731530121632565290235677123630233273281524434472113321878791894318804441136519118744764803155111056322693578277621133963323930526580316259327585329668486500029601006237905425364492855329717876048057680920567096705530456587979458832281586761111076297576601346982476660542672154436828517552499065262595969219608182687884064303352179738602266918167170288586075252127422282302743489488836406827891118687553257824547457750245069754587217061296273902642965251545622888998396233135323340082108586324737198640361164199821080043236268236233138421963524444793502047186932430033441406952620118213028968331742041294897845422522955902429433656525217061263449445027380862285263769956522398298567348376847998512259642530057385702063482540760663377600917835495184864342124448251396166517863365611000293121430030788671725871283361963802133824639174501025402509116573538196776441757813052879203330252053884797268030839765473275533393023225925811543653577411339580835317246438096557351281499515323843769598461666397778505747400240521329657345180398733091311307905585015108545473982644882027165929236634238063626053042118879482467417102917561356941468466076671245419724306155294946663378367139165815322730895890094511969237385822685888686797376074740289818671068542566571739130146649960989906415337955569902747698264845155018831196578606894249741019295822756786160965515161477998178007409676118384289432828848732001032795195719215651206887097191567623362063850795795139840367542816293112259620100051353981032153978561056666815701796465012304029193074028210083700317070254580511978538532137657311390416022310277003658035702180623806887909181788395882404166373300371511572386578237626963530252281857949657664185114411870205119143032012632362546270033727349664767063934347637641059692541962317373742939374964058261995793179324532667487133331611622057784670936353629817921128235359090915901467659339214152295630237742579487113442191990629317852341111857820768336946711020769006692)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3793024314327186247323410637805445374452658012917793107627444100743066606521707304833665906143067014431335715467046265370,8511596051213470717727892595452245537433378066055961430470203985637022999257010893686081163731513,289791906470754029510015992413751484986,329669314529129430709013854405904572987,455775512447950191251792444,571203541823821841363983533194811764090973950929925868261705387556827602875919496701022731519190519358021,4679299414620748524453753103931897971433258606017952712799890534865531722760343852989931830284605321696617201,3723874771756197669667310641906,314022468031063424305767591341343606226793150966062727615162421442596845824762665148463705510937095551494098893513474,314022468031063424305767591341343606226793150966062727616367821150186827819036653461840350926299099528931227159601924,7339766774710052659008921799118496955200939913158344088090020947857235510680545799986772645127930035273048837,40888108580341509579624531982012710870528750714125314111774883716147351994034880538191168364770324799158902432518,895967623866030263476953433592345455332559172270019494888213749905135135721898434507426345583889986200327,4991224191936219431106510251710535994937591639907875257785019984881268553959336003197164107027627536543752968,895967623865973224976614315905385780843189005489233273745423528555350109106259415370755006280098392417033,1747805223165612392653747998189517231203082,334955385490157646476284165996648127451371525850114573203659847402679107535133743363028652612959522720296112266257163,492563410275735563326268107805171291006516979470609323920792710051562075259072140257796603917595068568179861790761741,60127369418424751382601087378560948609193967220533364736302273760783842938564181409612375365048995924367368102670,334955385490157646476284165996648127451371525850114573203659847402679107356575333280236485680281162749402201882469135,334955385490157646476284165996648127451371525850114573203659847402679107535150095525995097549819526258749447526785808,492563410275735563326268209659954168662429318559244501980528471900188018281149664599792300987947381115273910300025617,334955385490157646476284165996648127451371525850114573203659847402679107490532252965967406329888086174999389254296338,334955385490157646476284165996648127451371525850114573203659847402679107490532269581479652543128038376600805067301651,60127369418428579171559047542909139650225142501805248836737824343405205377744482313479334474406334015676398805780,7339766774710052659005440536485872290525660275987031079925683669029607652662687367881505033796759653017821973,68845159485681767237397625499085030707638496449169665665347452601159673830593896100259568282553536902009119154966,3723874771756071516092595741463,334955385490157646476284165996648127451371525850114573203659847402679107490532252965967406323843161929025462074450712,334955385490157646476284165996648127451371525850114573203659847417645615810467988128502020652611917920561325274145561,334955385490157646476284165996648127451371525850114573203659847417645615810467988129881333449220720156977539712131866,690804753951345286863047077200866340922600323587760382359665145857706806742635452622634278785831558485759973753201435,334955385490157646476284165996648127451371525850114573203659847417645615810462543610631285637196503926842416982762268,2069129481395296976457563914099343244436254,627198254804624476604223057358269569668279807921521749122341150381387570346188160023248149774793833554719,4519429850212745938469116393378162245205552055097605930520893797269034776444037970021744587081789291524456018268389483297,656327998529500117551435086813444477549053149274848372589113115481058275555447459980809928581512160475324541690815266,38332325388706213320596327153935617953827327248153513584509847716463453972962691411136408915916115113012856202020,5416986618298772909694729968238284220618245051872514485637993694589382649697546066220265423582305487381112787318608077606,2572472058110471571912848108268286822999120964975919838751416725119647367725634718581677536637061013419696956801013621543,5376638963953664962981356231175737160081747054413337355318369452950259043411118670684901714951682593484931550670481367848,14901746715724326373805778424049966109225351618930038712851657559635960297955791767363370955837673540242676320935477562991884408172159786,9119521695523527519602797321615405006662290641195759187971507988329043981901050121957926642094099353508619051,181244044937473800445988390233830422494896011617068,60127369418424751382601087378560948609193967220530072722851353686830610786472758995375783316940857650395148821324,1921983935365441807634401953642822892626782,3495992240590191189818653909859,627198254804624476604223057358269569668279807921521749122341150332371622495155841184058599356021430395750,68544546035089997627188937660914504607053671786775306895941315905779649149557194041919554326474527031211434550121,4679299414620748524453753103931897971433258606017952712799890534865531734058863045840172268955009672791827345,397747368002151592428151699,38332820804573171912325145427410108181981254500499068623134097624365084000861318694542661615158896585744454886292,343611360027686931152521571837562430367,1829385139413144554587072363340436687707624677799643935734703379280889867477634471727368086510,1625013978083422934034437293004678522987273808553842130174465638948467705249127867681686709364739324812377758566236224133925864673652114876113919]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2084255617162232531388217826056061214018123904958067775968064369903836061082158379043728889701254505898531076185270463488762456317248554854166813128654641442372460543883573535785566309788860626090671413288702416074434161724324241574586661696242343681758966937095090456859227369644599951712378624884290952089821863820654253204018359734406545511471563725710222551346120383852595287250308459430150168615369211682832305391542999965389450665835101098351224691244077415646560298512979945555517161105217771076042343499141629460118941359058530500379734421594593221388588822485822717525822092755015394884709026458261663344763685857039972141866329453672694944111151642086276604004074965643699493587290137314117403653531572634952138016667280315613851279598230435116510591186498631377795680447803638781570240268335489108090513354404134742613471367810073679483242992135109571942868658628783523515527494313203218893774865082427218304881805944038993146596286332886830521694524740317149840284352435356173864227425532753272463798690554600783466415201357225368212811742345955588835650485115799091764866501639358923448899063600973074135648171525118804942579639952832992110417519923945015012317675075722972151391614114659186698652317514438230654460080872783005423216830871595442775416108442741163242014395167731260345870941301771170913973143769278231801135680657803760539787497981565497269830899265282166195032676944918876029360698976737701919769779642136110542030925458003588807316434379884394406047520624407384420405280413551913130030025830974814285870975188048659014644582667091757624798129367318426037304484506068914124198872261169021800968242934462467395035803830967443147888272047968831534556121012777224200408644248574017350318214357537094767734379656315090430721970027243878287248738128730804991019971148388753405836144833896380588087010634259127448397922154763616676010618727006892458944486180859031903048955421409582826063255402644687045748425647710874169818703699187555558841866090391019255720546398683742351215928486286909826567015684327840991512456578632168026030197579568192553448681420559521675344783783327142317121076114804270608180816422602731511218873707589474513510855503811854132896767816970029982978336052140001990456630589652924280788996196215101164744984797685966849845344955408904127962114084813966030317368996987137114689796560888787950587370744472403395145135102507967501571905672625597094438121403921665630427044225572873890157592251785147596612247735727198325334388573657695701675087893847697695897697166836157007864183791353441070003156235819102302426913547165316750339287949809866499226865354182271783615139218462530012276495695256685631963529428624025016885210968748215835911116517315705986540863152792457443963996710347467098614116828234611192049586836696646044680145595403691313802287856069964942883428310730381961262632160285359093330420446635788127239092550631584252848495735620112544822068147691347178703241310054874921836606394374601647437639630554739924469956106583113452656955856397044061631602556663258565074092968905936)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [15992315341173478412426984622808586827794426890097686136522439966253370737910052622032805799703868003681503220723123018354532896299131957,2528945550636690743959642716626382103774956465105001534806067173310707574029563389429700046299803751315815199958064764589109741200460,1307903929471516116502350267107635878478448769021164255571851424246168254738220274944418358489,30506011840787566422932644429538522,571203542291081248577970007833281675525958242720087682614912782598621730391731292531211770649278421247196,29089035098831153174748398756677667689724578903627938927129501490087319868029488273560452194069897039339796562143784439227613,42269215117471162128214846781695198,573444380992369418655492769156873363132257460465840468888707026800284296989985698362904160709302483526879,4697656369089490277625796764962749365955665134692008737563134410972152273914829809541349865651687398194652384,571203541823821846835449937626772251480158380565647516396698346869666852488859981575118694606405617427681,492563560655906571257842372891465128566917646464783067239923322901437914565879419865218841548086511625467316081370338,573444380992369418655492754333675916365860540152116898443237497994668241753387984415922704743585181443299,9101173711790894859692167258535741787694359607322390016733142652444440424679683283473853811440994517476549860,571203542291081248576330925427771771688063700163494220683892300704175993683486391629355129552637236716773,4679299414620748524453753103931897971433258606017952712784924026411704422065515111207917496790719761483932902,571203541823821841363983533194811764090973950929925868259878421192833017968118728529562016122590604666088,42270492671591704640658542677894377,1113222863223086855420263344923755493977330400536591697750062578202407277900095773153876525851409085736171,28559851261625537006045940597925176,4697656369089490277625796643501474011494826711458918378695321963946602340115509568673906610822919926346523964,4679299414620748524453753103931897971433258606017952712799890534865531722759694815882614976831019218446165369,1340496505092867893882645398122185929055272263319819235582029671435838355534433662243352716745,233962301564951795799764034488533231050,233962301564951795799655928293380367819,69726994851540752119626896141944795421261468619375716340317190089011457437117684277401843124182033891,571203541823821841363983533194811764090973950929925868261705387556830262954781164828430153719596032566758,69726994851540752119626896141944795421261468619375716340317190089011457496565403121679649890499667432,1039013189662957908797544227617558750794361469445814942482144572107105444155532516543829222891,9101173711790894839320314129188385277840666853120922414293943198102770306440676498259191835479134864272369148,9101173711790427579922550984055631219237614130999796378724257535759673883131832897011874032194992087849084415]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3071340046934454780478210310676862861703370409187841522292039808730875527942630316597880906780964889721131029546504019217491407680017962899825638026397649972033261936274538102023801382321494235030825935805058436509387857505072864304783453079477373588138004682625302347270061537504337052285414094975741013428214715240460631456331434841904177583882022267577295080999164291180311407174478259922243643792795551584868033031063580446034433640125024903323891233857784067569919182304250240842867872204411604561695690614772504548910905306271126558984307947581412644097208607175079181555957531563350857790698209963300320585999381376238682546746323101501945015380926934466755785808611131268689152798889137461712677739442137505962820115610517985563627274423631520790127875640553026951308969023628411215717471121918810190979810671016456795412407444639851622010669848517180900802411844328049015722724007874602786486121774541574082907182036283205130067141145452036336525106160846951377174196741940841491381678869647138808863201258554313567832211063032422238487531747180979485218438736144435859510639542237036635492053196357662399195089628381840287954265138743512780756133151793559950142903183591945780709954221814235896999832519932776007102177040614991554319581294798424717408575684075737864421208198284453434790713202754238313981350397294686979092755134635856582037069961478933437946208785148667398771599769970136923171761777218446577839215470810810620194916165357249903202287926661536839672435986208547313563690495483775167087252434311199222462796425334246254614027312354611025943704821281970915262094510425805825439627608844890648280385697902229372736925398779507250471962033399535515208011123750679790461150976010997882578535148885947812774164924075402967617617952591532718056162102498142540732854314659652567734526982403125454977241240774209020698082035548721384133411069461303428983776957716535081473339960902840719480483978485808327548137339860430615345412269433003124486553215779066065176650699106767820670929515481820252650358707300035708792296340341046537617031300888614905330237490520070945922900842685710589528514097571238160675539432287211281837028415845979736449633987837114441305089425794158220039573474034582424944921655323883310842862626406564752432169015401689833689326561386926137641996857183590954097937534478455267892028641288261565329198888073368391303833559037844665417279666176782562490100248516776818306902685897420220653718509429115961264912140796239457856808564041254294894499561858327047858015498976874747653921026996656476825706596819765139520347763722493261926540572376338351371954749595898686625251363115535546355249028997469793418975167040084593596610046932686796718145610374715632342758076100935215023205630480706041661217001178625308963010092800171125389709971757451902211037698857293052986129949156157497514137601623489186183333770638873799022098018077623005747581204510625715442662451740311751216105010076554318500130194289)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [38332820804573171912325145427410108181981254500499068623256703261618971221419889642162129459691799430878831158932,38332820804573171912325145427410108181981254500499068623256703261618971221419889642142322419063233346480445171349,38332820804573171912325145427410108181981254500499068623256703261618971199639824073819668139777857672889843689111,571203541823821841363983533194811764090973950929925868259878421192840994066289899154971863269006809081496,314022468031063424305767591341343606226790436868088373454335137451343862717564368064212968979306464205012001104176794,79967857157698094491705489112587279006058672683836492910603706694371903895283903701335559402924193552924344952476,9633265390700124170606811743801959963109663928457710645566133003846268907272205442696806606349362825598707357,9780049302123488747349904281101293527320644087764480637485338689567031971341868470413287793748410869538203294,9486481479276759593863719206502626398898683769150940653646927318125505843202542414980325418950314781659211423,9559873434988441882235265475152293181004173848804325649606530160985887375237373928838566012649838803628959392,38332820804573171912325145427410108181981254500499068623207666398197768241921946915378545035830929942064377472673,9780049302123488747349904281101293527320644087764480637485338689567031989951384999288874450156787960656275106,69726994851540752119626896141944795421261468619375716340317190087016722898577924465338233452054554275,8511596051213470717727892595452245534821956618576137248573875743044033544865169171005434404906661,4679299414620748524453753103931897971433299049229364508616362494781011230839568801936949980126339346781546150,1414231470010660730432434532765153164203410729618890781761234826904631833252809843457988486762848397265637903121795036433223015048872,12721091906643131245343599072572844504352927222757684945707839720267236290720418377826005598438627062989090933965854580922118408889280169,2572472058110471571912848108268286822209867258823379928356573411579560424122374077525008876974753529867247716443816568490,8511596051213470717727892595452245534821956618576137248573875743044033544865169080929043810985643,69726994851540752119626896141944795421261468619375716340317190087016722878768465394584888066003019436,44375954377103547676219227899808024335303874211236200224410406956206019275263145784523485395033689717361339706759659028326061,571203541823821841363983533194811764090973950929925868259878421192840993985160260740365181573217803937454,1496748683380823423312947943000415328050303825649215151,80118163882995619818290415870781796575812152011089889232069472104621371527751954688929859537343551111074047698608,8511596051213470717727892595452245534821956618576137248573875743044033544865169080913650379761329,2572472058110471571912848108268286822209867258823379928361510528074023874050659034159358287327453004475526192992780134066,9780049302123488747349904281101293527320644087764480637485338689567031971341868470413288826910202982784149171,189559041062640119274610267170859046345247733932102992322440770472479507993563831425622243844178269431702242738847194084131579572,656327998529500117551435086813444477549041388478190595131636896112092167939071525779200593081118817965825777572357813,38332820804573171912325145427410108181981254500499068623183143475657408556218688984611321773251547951684401604279,1191613929833443380768678920158554300756136665997452928283134652723644325704996023635753872493058770183864,38332820804573172412983780084453067085582852893498847137475684781621371096894050643740611706872044745681098876602,4679299414620748524453753103931897971433258606017952712799890534865531722759775945521029583512715006914438843,4679299414620748524453753103931897971433258606017952712799890534865531722759694815882614976957141998245095100,69726994851540752787486039468564520336607564631466904532583737955393104048003102259763096801910040255,4679299414620748524453753103931897971433258606017952712799890534865597072262618624411562646319733118706230993,1633829685685033890305301577253136384246683712007714055673633896142869262700354147933761939360,5215248346573233176127861282925548917936140442361510885766453845841863804019261233079303622579557993064650641901508208547,611520041609392090234969228631033914028234757365528355377880297495974693415083824109123921310079101544374,74648442579271495390010892166874257083524750654971723068588903502926598317270974622695791173667235767,314022468031063424305767591341343606226790436868088370160714527771728959034801498205902690793729409675834899149465529,330042799737249488999393219,74648442579271495389929366392984281338211728785849450530277995819482690012381324777686809819406772221,41038415305639034906209458740207228440279358753132182733710587745145621618525198500163081807760233540524907276287]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3577187399665842944905710508749493359948817307539155602657015141999395269546885410925695566060073246577758042593223692925682903654979158347668032163820483054990623340850245568339613221228099404882070272782841792588339924378709387876788497461443046178328183637440490876229364389427743393376953637818892840865321037914482392961123128410416798874226462520369623753640411631269276276095087623210361247036657521912088643349386304893518514703374023841356227940151491366388321235864869234849827919895443102070119194747583650945145491018834337370981356856551594619295834822366062159379287214981467680793036786594578823281908330469744218111409493416924775894078804176876736008880111411264129521329863329789093403657302376313088340645588023164130001400215198476219030594982278621168327972975314826390277400639519785885640142593061828653861561323266061902690154915294398391805126624866446347616416423316468995782136629412847951015146374688975615650394884439932745769998829917220690720364977811296764951246879109321096712298704155932155924766201012092100298505897116053240901107850983701658459762521565867660930183389731459516599640132059917923624468114326334335278538386368671346336095684429158928298754072020739668983805050800542257539317283397307690998399393116446787402144520726491366455980196663278364158214526040087101509062370833529106504784028722332103341302155013235839491436431724699248264772587344893380539037323420654752084877142907003748888035044469672972771081858402945798848885687135855128313483471756291674681707486138557218175544800380788797953235624472664375233488121821010880554628142109842760570513290427950151891932458025911017209759027631982031835543027834028374918872856641037369208682982910327167745865037310856091413244901526046156282639200815188731044030302915498416497528111607884051432472899039369044361018656034367491426818877879232148555248625855502944662650887510740040431506017895838187757326127505492658569604738498591890716542769274173957652812164752693477804414552832712127102908561562119951088974818453099417316993589164560866947044044710819338158629540091379471228269012479251376723127890461637131895447115290233770901409521102566539684153421681405230488180894077496448010877744931933952099933370956951763200038062517941053863809178113005222145547521130673907474380846476548423036976418969165998606593014799428508960545107491419694313919481493501058636300925694884808207053894284068257011037121372789291321676276520138155832869381276704616169087486704366833357451087845170100635678430072853296708686578836532366634678915503287950501816073047010258178553236314947844507785219722989246350776213937776026472258157875899488489218060151353734229901286750543327521708832152396070278155205338045084735022416284647870556014320696429573491212765011301122909221424098990520714416173987396749984081226718981927163981050586958180621781390957327750730787493853536917006855469797248302842308164243840068683618930374533954205281464795692928174439647036493058758904847981911586941349868606688781746048621092515924637427021679085487916619692)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [571203541823821841363983533194811764090973950929925868261705387556827602794809670164814091843153770424404,38332820804573171912325145427410108193742051158276526099353466590472477407453166007389446437739773439774348650596,38332820804573172780106553376118443020238589791240571439042498490553115357007615118275731533623058097011911927909,4679299414620748630384100753920708376493968480376046195624889559291895630205256941681006398917126749832718438,4679299414620748524453753103931897972868902729281802502362483714657284839776754375096200888271216778978371687,38332820804573171912325145427410108193742051158276526099353466590472298849043083215222513759379802545863964862568,38332820804573171912325145427410108193742051158276526099353466590472477423805328973834383297743311893109609179241,38332820804573171912325145427410108193742051158276526099353466590472432805962768946143157321378982169124156844138,69726994908579253976521364967744083900973376159680928218109519618387249834056355075348275247139891308,38332820804573171912325145427410108193742051158276526099353481556980752741697931480757486090134973704987356538989,38332820804573172780106553376118443020238589831680490435285054961719731633170910876706521054625566905809261144174,38332820804573171912325145427410108193742051158276526099353481556980752741697932860070282698937210121201794525295,571203541823821841363983533194811764266223477695532532026670375324375590793060836803735459994042600892528,38332820804573172780208408158996098932577678426418631174804347116496137434531957113972801885935605191060421191793,69726994851540753637403678008069594530806595373459785427888169833360634195037218404008971455546108018,38332820804573171912325145427410108193742051158276526099353466590472432805962768946143163366303228143051336689779,38332820804573171912325145427410108193742051158276526099353466590472432805979384458389376606255429744467149695092,4679299418448537588344265102111749407669249752260146631175472180654334810506160808640115756255218058863421557,38332820804573171912325145427410108191028174066776927769113521629331354567142150741788495718064986325584000952438,571203541823821850813671519194079976652310648531483965399382991454449179535982057445663844357456043026551,610769428864950359577380734425290460079234665445067027264769975019911804093433050582022631519330750380050853639858296,308697191981900039787279319313597463433772400396721992828454690689156836525476255058387582911911124288715831727070020543908522105,4679299414620748630384100753920708376493968477084032744704815606059743538782842705088958290778852777613437050,646477496980401497748365326788408574097771453660574233464649945366667991249498959013447016134559656150565928480909437,4679299418448537588331831656936254301182544601535075190795441645988239300718874024491393044540457078363367554,8511596051213470895592684730875065440254885268077014893402186428765188683767358612916017526057163,2024940591501794813698040562336691774318127600358423698590729058480905945841249547047799990476,1113222863857220233400321966704137177317357752390211517156107394346619316205700629152432340949030127380690,1113222863857277271901025475618808129791996154387510543273425918126172389690701996097575770742131202828500,790699620983604183974916343839766001971159929219651165170040354751744376942339909036052206783621421443287,314022468287942000014248877537225182286587648031260458673842141847484716873998858198747556064910654890856314602367192,80122604105281717417917977555896941865460728400615795724044480412996144776746165619868387997167782287109156612316,1039013189845394374722643139093291691262445876291032378976303191289554876082173960072466639069,9119521700718348152015438219077187621445292255188294477370792089430512036641665960918394182667706404368918818,249905249039367586058801637076544170299,9119521700718348152021902753291375141112006620139653949447908205161928138764360975136195286675926407048178049,9119521700718348152021902753291375141112006620139653949447908205161928138764117556510390523781712442453764501,5013510074847693442569742735389516299375654002276267919394814244093725160481134526568088205209326178427829924475539925503]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 81688416809168127406128907884958949993777334695820556737019936119709452085518772762619879468615458301106539957372479729185881160074688668881763930665448911956288873701650615452715626436315146668941291149754180213027083551313690128485828884638423058358652951191357994727371744493063354405891956179745878014367294116930989044022946796036095320652077784396337569733312684083987903955241294970126406035600185917409885233908109355060224023548185560291213601064933419467786179504987706183769085211203402212734181452207490659192193431050085865415514503372194998591756771318490580808377868353136443735834170460751785770896153794551738205739924604833126075492349515118616951879070316609199027142545060135664411424006481365713414147295667586553559912030750254477295481574180325973752005567336759736156466558800748705050449014273836687787280616625929186111899347673938778826686495876591424121163098706605475435738576087196316070558809018804003696519396379741991548188773692151100363239738144915159987559370383739288416475564258782535554517197711908883612322725148371265437157580646079488850390039862417419598475774222087750613662115628825367865775874571179931760656409361094192884103864744735039052973074351542175227296863533722608634038795457487959672537168282577944260008460284140953890409435724513987139176024216188578167080896747111794985959786067247035719319420551761920737575859259579651218354254026396059540314620038570309178386564321767569227710498540191530020836715340813342619837308405181644718724982633269934278605353592211561434058702329601050025466400191074011371915689205762322214680235067706361417390046055501328443447996980432315915693908032017094376848154638862248046284683149265159081981633792377535957977377473898547467692729451549533785387075722376723241051824908252812264449481564236086642393884812305797774543540873872073636046929886336243538694231601452472186948797669896830785475162928090728679987837944624465156834601584545209658250544271493380858237840485526843340162080522384029504749151962668945860720537303973200024180827826501608741776986828368592029976974516596371831667995781696913229783111717603951780433039497400873187425459633439642790706527487640998085268896008794423383283635106800367352062184010761576143769989662568057634958322424121632906305324493076359054646587617371672082716079285018792945455982720421158120715458092969993425429771038563938559762795398168348919431294754533472697877015460010271885428893341194643429073795574067576528437618618554690906037023827083319133036387306884080031106586077445777191174564906641064020764916791757004994989750190055192612921458763095605134686395232846438958595884552160144521874231819553605293626686051352938258856317480738486519190868180977087963795288974470670984897327580039361504982805093862093097575782290752801123800185610039938491454915446661383190178727247312859027851741830016940595573719756864911060362857590966760122016603014047462614877531869853765435036344260946691681973514243001588523995781661104)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [69726994851540752119641729290053415241421830197163833842227316982209577785873217455194256590879435288,9119521700718348152005987863254292488371233370884015673848913103823625426223368722725670794901314339956959771,135891462873195829272359428752277679568100472924425171753621048237603255405826218844695016063532903136,30506011845625926320829730280680161,38332820804573172746731755442530986573029733517398991502280359920274787659766818566045288058951911212025169160930,314022468031063424305767591341343606226793150966062727615162421442596846226235979719140381629720785551182116547570478,1113222863857220233399168462582500570829935741064361023235162913105265787992755670800311071290507166591887,38332820804573171912325145427410108193742051158276526099353481556980752741697931480757486090134973720383203683231,135891462873198813394214353397229523337322294243993388529221625102500642164142399254319418756326075298,1113222863857220233399168440338658751021900466358811515054336416565493540350494544062902946999383950994390,22579956720829004762814308174704957838780434229853867194059040012874760421419612417143339871814134718453464573241162308333646214525463528,9119521700718348152015437551218047914763986650913745278526602275201562618437797202703741429473206288194317311]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1087254377574884285079452532318169110634725551139858884903433897350204992748493090564024412574350809539464081204379952213267353646808374553675512472343287506997487736935934711869359767452251323835628577482791231120602343663003265099570735413695143889051383115672268465675406259136679875097760994152255243815659009769730911359567850790988835074455976429769997471625085657765487185605873357050947977265495906475131341285607330693382346552012384586998585564076803825701432634782433491722313720419852541234059323231250502835166182752565955647693926937547455505230458388093617478696471544333304319574909037169728056378202784848393790410003569521944539129328452752843610043903540051039319752037284421374953269700653797192073754145754712041313852297064867037751690649570094350779324306133048174796629960355505694220556331121128522591771112368854177977660609531589685148621250639681515124992807235873148206144153824102902487081121795708720517112621131697633986453336578970456865040219330654959712334676879554751871158137873370725783221919573893788905157563207339744406158338260171610109175987673254374914567657678617690731968578930718168248370838240359178316951445703307102141065604325177920934801703632724476359250638671312327539400426215312964386611194508208371739737134756316827551332286665036463257269165508992715484043950649043417954664768132287563776190330103894794684224438862561309649602334160434864764703977456550984705982818380642299060443807474750737119161052104955219285233620371049099737260271472199612208040075375667624039532592608324862045949441152192251225561577144480770919468987260629042515372348755133257886112590587201834610983100307480194115060076022674642580128747472403775518294623671482783455795576054364965624419744900188042377962931537121949110732562776470375231420578821354351252637058345065183464401324088032389513876509934784443905273964290863483825848286344712321198666461855852473037270453741389222327924304504648638590105026150385637673299053919365218444688508919132470757493477135004023980036059785796491334876018619164340780651875180569196643105803012252480513239837347128920335900430646394558173523282080612024471106059751685324281352743867084008544133794572363331018502008781895023641457301103243986319223028530743034782207948267734822732648189603457351755601157998542256664384799400755573109285307064007458718673592467862702808082724894221760348829444802299265129758166135687869011260176832360796018247262629043595225707556266164895165656270594095728562250247384899140359239811708301086160723808120914515110319607999884702440492160356647692334335007179930338554132498846591477058458845805210415990341709270295236892641782700922117104313133130001015562754762719724501174292879775162617513844539968380286009022219836718157804607541351567028187766678235517714014010092331821)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4679299414620748569276005889038515568812735309055617038535518888619785863379974743959791105285339200136260620,571203542291081248577241588524471138131239733475032947951511441956376777089053671322847123468528662981812,30506011845625926032568558944955573,38332820835933427794062239774403437667372293718983493311176817652495695990209346301815388578732234493385968299190,571203542291101620429946036346356413523563908167882665794440374437091748601277394948660594667703184239803,69726994908581740775139879826053772287946046591859577327093285547858003119845363105480351477875715260,69726994908579253976706650405467390511064760928957647377860064622664396787570062081712408478309526717,571203542291101620429946080810518570225041402170120310174503193660358620989510431374187971105957385186494,571203542291101620429946036356307958760045060606219391055187270112675573214942209277910776395708703550655,571203542291081248576330880957276903647347949314929070399640766431049395729477309679131958211065457781953,571203542291101620429945895536843189607832016258894092364938791113867794432984990802410511533848637058256,69726994908579253976602890741634059646285393545399979922514072935680906213062558916166704252477091045,69726994851540752119626896141944795421261468619375716340406403970804373242939075505404892526661446903,8511596051213470851128522463745646397603627024740858277746512317159192280739314509334460659510521,38332820804573171912325145427410108193742051158276526099353466590472477407453166007389442810962440709870530440444,69726994851540752119626896141944795421261468619375716340317190087016722898575506023150972464389008655,4679299414620748524453753103931897971433258606017952712799890534865531722759775945521029583512734798123740440,8511596051213470717734226410963056204096358998091627682219282638830861849292544815175828177530196,21073691111123249050715827439536758128856533809565653478477672909556969102551546363605422389770011408540376103021782728027478,5296064324509092787302285354949632369510918990693728733126326665032229451689740029975127025391921916967680442863750065502,571203541823821841363983533194811764090973950929925868260609261328829427066569626165711414440209873481075,6917763029367879500859599864569035448966064268731326447084437633419482288413445785763881133078869491650243971,1952186931295590626516965896338933626731351874230746281399279156294738990148463793364777206754154594268630008657238677641987274943876,38332820804573171912325145427410108193742051158276526099353481556980752741697932859961339138448562548796291132808,258014396656234184020420439380926370765804335596426190969935498067367138108622688093514827811835938132894715299391672646974858693653515815573424747822578865034596822413,571203541823821858772846953249584415112706810811533934387539458659356954746954375268687804655645896060302,433460400981175201754993181765727845807708487877060656970497652072444700635654113176035560295144371138950032640814541,4679299418448537588331831596227851419128511135301086986412787353291113959450804793950643633757223311202430436,4679299418448537588337302576794601700967886164280790401673301132500547370797277124801386787573875927056231929,38332820804573171912325145427410108181981254500499068623256703261618435829291276965830267030696842712539394584063]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1635888159114450911162770050975857609971852309298394223811518388352211442033261188222618093023413985084432080018655840648634708297339425335867003602693524132943242139666301351699045073700502518324580895902650217197978262216299983330599729278819296540512528810633028670998274993487065569246878409143677724962929930286678097827787013829659189143439405050105458908799264829089075022367255541057023779191522168054727337046355479404705403903112185087266720336634710409218327284567313798770605569526148330277512371457710446520272167934147720917098235464387043279945482495480883443178606334129142502038660695984400187455192456852607015158259195106392171551670366614167396282441967244650669648784205488992018064986961219913143665448476256427654223372880522766154591171632692841444919480441703602052740074027268916715643017966797126147674733330467809512133832168170228612326424650227179235814408162517415557617725898363698051034036538248297109121658296885240159056009694057720613886343155396463831806409596602488802767854276312085328483561324446045018743954280654594017520050871162174159968110974179064686774155073066561485746992184543478246512109831060544098200657760881044157215309094207098980881087287824446739841868013351365503216742944239391861969040828066840927211779491882835715576149742584794127584163213721359934419523254227744677052216572067525418911017888950581448952299123184950692545892785008905134720660299389240206965688144333371805319173204775279446287517504541406463587761925971146419734013107170661200340155150323891640461274084372162817629368062284534927979191555241445978562236296280112291211383651717342905116403629461597197745682384555345257963969190324740162728187881768997019711654376050611693657252924182328559818647779299365105062525016045700486887352154069277079237543613372589198815006285877184376230472459809026273169945359908125393189494030633775449427655140118919233463798675380875794069004996360485697827475667464145081921971150693689738681924910868500316450240896442454096473202279748258815649818521880086841924232655140738481200048163740835804147430186952802468443475179469462835510892250764790781779685126029969360279770856661111559938290845144425327411200315229031926420237281190365692863573456994103849974545244631238015403237762010225636677235945384256543688791554701776859220248704399321944259090960044726735507483447221940974825667660972391357769189297401258767805689628813424873317262983192306929048112244536161874172671103943647089767479475298991346748564583044825922923045144721458158856236790881015920876070664138941632043084880583128284820768887280957980058383568079297012486603335947974843402837035868134868803823625033272458487513791831776238343139154537488187489683735396105283352829114442000625450380419256395721666965430147942592645102428889628707193955832340481345237235149183140272455029295438897793393084773265394755839992438191950933995996267300905230107147743281129938029823135704284567810383374643201356287801468343697540942392046310151725937328734)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [31072455182968309738073379944902208507516174441822561137684022073287201640625826241289948572351834145849870883819285813243460,8511596058176178463930830684539072741817916464389368577173237945829711655085293133648649538088646,571203541823821841363983533194811764090973950929925868261705387556827602875919496701022731527985807077065,38332820804573172246109793401244449601909878789783654645516790611989301032434246782423324851806410414629622755024,68544546035087536803249569093855108133826872031223407589862885737193513446523507580167726805531229259508549267160,571203541823821841364165754746999631691202094887793546872719610899482773427328625021669569475070599999196,571203542291101620429945895537747815304998549035640740685319165393971466188165495832636929365995373571806,290160055173617902876405471,571203542291101620429945977060806392558599323890094076723888539776662701330324481050125645187209568038626,4679299418448537588336805253550769459928299221414847312458552742825583479280729707545076787827342293489266420,8511596051213470791842972774239754340735625997253466375569343043534833791054495476434024695705336,314022468416377922509692869957754353059894724897175423347470060528670135319569873348774098558795405250916402879115217,571203541823821841363983533194811764090973950929925868259878421241848965575791830597649138059234299195374,38332820804573172279484591334831906049118735292804528914783378815796622971937645281868619511967064069587450572790,1414231470010660730432585078025506297128238871664840993651580255613919710403385100114204021429452422901124430731304379491297123217407]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 601759193743114333753627110232825344797843855498384213325402813644592086104327646554797159379596706636722727723780752851243563817650077816907006730852776525167852938600265312324078237531506327409333194980601095022195300769524299127575445106991025337950248383730037246962156170177088618938472824217063560524101738023717455317874549881847703745286636870742625029267114539459990256483518368669591186692033092482608726245991933312684096539257148845612094629172371398512729702333975064035232600708809378650955872599318965345477663946085918102549232392618268404717575007902764982630455451128771567550585129373280950032332984070095394093534330361934509704984079892812245376309274616512771864317848590382173830500369939771918462407989283662619340177531667251675598371107842343032375375004515739983535447132409241391853158518745453213245476745893328105639987043776343133466136242149805758885551072544786898480314400126676453852084606486459834524552877469444878027956882979633171887757600002017818168619930541534575335234459445870040431133787181806929472462617225357690376879533008535215581805676426892849913319009678037512695379599125199497011111176965569013158963442713444002925082724267900953894478565631103267352923938363544087311036572288141545103819767630738201780735004610059288309436392028610175579074662545100572973631851321658777500828682225812252421627752908110336999316723701468672537935865228405596671965609115972569132756315747606368438134916193877092937751425022906125466943849239982954945868705714994839559427504251348204922677509010168292825159369670753523581276553755541157989074622169075139641329870302450760704795976727869981598888319076383523801136573931855013708501960227768981062301631019706258364569451806701086360898758870095603855666100577515087135109739808804690594079596794423455884320176650018082362879033138832171318441936646175278429681077028398302042390192510663174632985328141275127207525513731194706904894839680231321159639650579876870704317675477436146834808550400419105908013151903238113412761834805322738312377721622000735512912568729129829468745680764944020868201027784295678546157716322170642194070222958634337629317630414205150690907066052903300645294146997757406104580988653914637806233538755494637736541675427676377163308332148560742926261250701173007163612375860408532296457601699330241032078956989465297680513020472446485684911835763406260765380511015047901917882614383100305963593454841059115524308616374370752695616398435745325503355073122187269685419109961113605506904207377503272708050858054620129266454696830875360799170472155528771246675076521287661842981199786835165632019453320686261345275865428200203818829965730680463772539842378098790036224633754748972435089708640667907862175549116411632122536562999224473323310502874456742510250844046515890495313108209835264969220974669593312792078196568554888830104118378047583322144068336886364341022609810022959064484733709370422753370309940)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [126832664776049118008135148815099083406060287633182663449255760655460290158109574677246153]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 202 s16 12288 (Replay.Compact.unpack 202 12288 45434928775746750859751526858713956692039722864849879834111104792433267996639515979414019792722804906317293174614736618951331150406369576987227244468526895996640956273175666001415455726216957572773397282526164103905783630120164018681495086514388830735762826150771394791463197365769676551800313474868515893419835677995252046425229554451338910717177917401263774135050797835294681412655303836519824022361411293675732270780278281183830330730103852611801238458983658806829734345998378678890077509173889652572471155115204906821974210785145826592894427916827230968725114098459598594805476836785978257813359763944108954380661175403625518734893436468727333795357142510068080758574770321295279113200885038054539149190220209020976495860031827155067909931586008139143582064195240108546026609215095221928291362154314972866001803315619652348767278918912696546708760625552160436457131518397999655386502182259977685568504550208253158409393462910351833015520143511702412986132784352871725124823051025181103126250479905418833335767195458669688894791474333905661670856216292292382575954661422825549248951298951536396154011283851813447019349996039441200)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547649963748823133985894166345957462903907251997834865523082305722384392 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12489
  rw [show get s17 12489 = 61514547649963748823133985894166345957462903907251997834865523082305722384392 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547649963748823133985894166345957462903907251997834865523082305722384392)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547649963748823133985894166345957462903907251997834865523082305722384392 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547649963748823133985894166345957462903907251997834865523082305722384392 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b48,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j4.mpr trivial)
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
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b48 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b91 b112 b113 b125 b127
