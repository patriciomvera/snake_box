import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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

theorem bLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4399639) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 40133315338247)) (.fork (leaf 40133315338245) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 42334217707533) (leaf 25839664226311)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 4260111)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 18143082831881)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 79717881618449)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 53331750035473)) (.fork (leaf 46732801187861) (.fork (leaf 698225385127853240133640929290) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 18143888236557)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 24, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524)) (.fork (leaf 52229017165851) (.fork (leaf 35736342749201) (leaf 53328528793617)))) (.fork (.fork (leaf 53330676293663) (leaf 35736342732817)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 713101822022495500225963294736) (leaf 4227361)) (.fork (leaf 4292897) (.fork (leaf 723006552590849304252500951044) (leaf 4227365)))) (.fork (.fork (leaf 56628003266567) (leaf 727958917284696616160911966214)) (.fork (leaf 4260135) (.fork (leaf 32438747504683) (leaf 58827026571307)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849811981))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558)))) (.fork (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 35737416622125))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 66528439902263) (leaf 66524816023605)) (.fork (leaf 772530197463219540782976663576) (.fork (leaf 4325689) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723570810925) (leaf 35738356244527)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823216705583)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 12, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216607263)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55530236715013) (leaf 56629748359175)) (.fork (leaf 57730333745221) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))) (.fork (leaf 66527500640329) (.fork (leaf 817101480593356630685620125706) (leaf 4292939))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4342091)) (.fork (leaf 4391243) (.fork (leaf 51132458688581) (leaf 59929625468997)))) (.fork (.fork (leaf 51132458639373) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) (.fork (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 62127843418129)))) (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 836910939368709853920291733522)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325715) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 53332555800661) (leaf 53332287348821)))) (.fork (.fork (leaf 53332287348809) (leaf 53332287332425)) (.fork (leaf 66526963769417) (.fork (leaf 52233044189211) (leaf 67626206978075))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 69825498701915)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 53332690051105)))) (.fork (.fork (leaf 70925010329689) (leaf 53332690018337)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))))) (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4366867) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 59930430972003) (leaf 64328477483107)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731139264581) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 61029942616163) (leaf 57731273482311)))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 62129454243913)) (.fork (leaf 66527500755017) (.fork (leaf 62129454227529) (leaf 66527500738633))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528037642313) (leaf 61030076801099)) (.fork (leaf 67627146567755) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 69826572574827))) (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 70927023743087)) (.fork (leaf 62129856913489) (.fork (leaf 62129454063665) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4334095) (leaf 67627817787491)) (.fork (leaf 68727597867123) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528305913909)) (.fork (leaf 69827109511283) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 40, 24] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440295481)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 4301323) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997098901563)) (.fork (leaf 69827243696187) (.fork (leaf 68727732084797) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4268551) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243532351))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 30] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826975227999) (leaf 69826975227967)) (.fork (leaf 69826975096895) (.fork (leaf 945862961526514563876414799934) (leaf 4235779)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (.fork (leaf 70926621089889) (leaf 70926620958785)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926084087873) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 108311090339971))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 108311895646339) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 92918464454791) (leaf 92918464454789)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 970605442699177659059233914888) (leaf 4456841))) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4456847) (.fork (leaf 79724190736521) (leaf 88520417992841))))) (.fork (.fork (.fork (leaf 88520417992721) (leaf 88520417976457)) (.fork (leaf 114909770817677) (.fork (leaf 88520417976337) (leaf 114909770817673)))) (.fork (.fork (leaf 88520417943569) (leaf 114908697010193)) (.fork (leaf 114909770817553) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 104, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 118209782210711) (leaf 102814874558491))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4571547) (.fork (leaf 121506840682651) (leaf 88521357615247))) (.fork (leaf 105014166282395) (.fork (leaf 106113677910161) (leaf 106113677893777))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1030033819615609698666218192928) (leaf 1030033818471898054197563752480)) (.fork (leaf 4424097) (.fork (leaf 4456865) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 105015642808487)) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128104447402121)))) (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 102816082665643) (leaf 129204361732267)))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4555179) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 105015105904807)))) (.fork (.fork (leaf 96218744217647) (leaf 105015105872015)) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 131403384938543) (leaf 105015105675311)) (.fork (leaf 131404458745903) (.fork (leaf 131403384741935) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 97318524526761)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 101717107974313))) (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 136901614297257))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 105015911211163) (leaf 138001528610971)))) (.fork (.fork (leaf 102816351084699) (leaf 138001260109979)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 106115691405487) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 106115691307167) (leaf 141300197744801)) (.fork (leaf 141300197728417) (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 125908377247941)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 121510330736837) (leaf 4424133))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118211393151111) (leaf 128106595147913)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 129207314800843)))) (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 1134023806189555049689116655690) (leaf 1134023805746833191920087416906))) (.fork (leaf 4489675) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 131405666967755) (leaf 131405532717255)))) (.fork (.fork (leaf 131406606491851) (leaf 131405532717199)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 132505178595533)))) (.fork (.fork (leaf 114912858316945) (leaf 132505178595473)) (.fork (leaf 132505178579089) (.fork (leaf 133605092925651) (leaf 119311441764563)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134704738771141) (leaf 119311307415637)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158785629363652716749034913876) (leaf 135804116164807)))) (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 136905775325399) (leaf 136903762043093))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122610379350171) (leaf 122610245001371)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 139103053766869)))) (.fork (.fork (leaf 139103053766861) (.fork (leaf 139103053717709) (leaf 139103053652125))) (.fork (leaf 122610245099727) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 125909316706469)))) (.fork (.fork (leaf 131407277777123) (leaf 131407143526567)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 136904835670185) (.fork (leaf 138004750229731) (leaf 131407411962059)))) (.fork (.fork (leaf 131407411962027) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 129207851638955) (leaf 132507057873069)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104127639725) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573)))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192058063) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456943) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 141303419363537)))) (.fork (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4530727) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664330421) (.fork (leaf 136905775538391) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775308983) (leaf 135805995245751)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4497955) (leaf 139105067229307)))) (.fork (.fork (leaf 139105067163867) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 138005018271867) (leaf 141304224719069))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4465183)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 1267728283084202655529647472768))) (.fork (leaf 1267728283084220674326203465856) (.fork (leaf 4424193) (leaf 4456961))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1286173)))) (.fork (.fork (leaf 1318945) (leaf 1368103)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 137998441078801) (leaf 138000454344751)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 83572547584016))) (.fork (leaf 10201751576) (.fork (leaf 10200834072) (leaf 10939990040))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 11 0 (by decide)),⟨(jointC h 4 1 11 0 (by decide)),(jointC h 7 0 11 0 (by decide))⟩⟩,⟨(jointC h 8 1 11 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 105563317338136) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 18321965080) (.fork (leaf 19127271448) (leaf 20201013272)))) (.fork (.fork (leaf 20335231000) (leaf 21543190552)) (.fork (leaf 22080061464) (.fork (leaf 22348496920) (leaf 22885367832)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩,⟨(jointC h 11 0 31 0 (by decide)),⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 59 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩,⟨(endpointC h 11 0 7 0 (by decide)),⟨(endpointC h 11 0 13 0 (by decide)),(endpointC h 11 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩,⟨(endpointC h 11 0 35 0 (by decide)),⟨(endpointC h 11 0 37 0 (by decide)),(endpointC h 11 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23690674200) (leaf 23959109656)) (.fork (leaf 24093327384) (.fork (leaf 24764416024) (leaf 25301286936)))) (.fork (.fork (leaf 25569722392) (leaf 25703940120)) (.fork (leaf 26911899672) (.fork (leaf 28522512408) (leaf 28790947864))))) :=
  ⟨⟨⟨(endpointC h 11 0 47 0 (by decide)),(endpointC h 11 0 49 0 (by decide))⟩,⟨(endpointC h 11 0 50 0 (by decide)),⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 61 0 (by decide)),(endpointC h 11 0 62 0 (by decide))⟩,⟨(endpointC h 11 0 7 1 (by decide)),⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 29462036504) (.fork (leaf 30133125144) (leaf 30938431512)))) (.fork (.fork (leaf 31072649240) (.fork (leaf 31475302424) (leaf 31609520152))) (.fork (leaf 33354350616) (.fork (leaf 33891221528) (leaf 34159656984))))) :=
  ⟨⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩,⟨(endpointC h 11 0 26 1 (by decide)),⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 38 1 (by decide)),⟨(endpointC h 11 0 41 1 (by decide)),(endpointC h 11 0 42 1 (by decide))⟩⟩,⟨(endpointC h 11 0 55 1 (by decide)),⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4399639) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 40133315338247)) (.fork (leaf 40133315338245) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 42334217707533) (leaf 25839664226311)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 18143082831881)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 79717881618449)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 53331750035473)) (.fork (leaf 46732801187861) (.fork (leaf 698225385127853240133640929290) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 18143888236557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524)) (.fork (leaf 52229017165851) (.fork (leaf 35736342749201) (leaf 53328528793617)))) (.fork (.fork (leaf 53330676293663) (leaf 35736342732817)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 713101822022495500225963294736) (leaf 4227361)) (.fork (leaf 4292897) (.fork (leaf 723006552590849304252500951044) (leaf 4227365)))) (.fork (.fork (leaf 56628003266567) (leaf 727958917284696616160911966214)) (.fork (leaf 4260135) (.fork (leaf 32438747504683) (leaf 58827026571307)))))) (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849811981))))) (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558)))) (.fork (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 35737416622125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 66528439902263) (leaf 66524816023605)) (.fork (leaf 772530197463219540782976663576) (.fork (leaf 4325689) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723570810925) (leaf 35738356244527)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823216705583)))))) (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216607263)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 56629748359175)) (.fork (leaf 57730333745221) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))) (.fork (leaf 66527500640329) (.fork (leaf 817101480593356630685620125706) (leaf 4292939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4342091)) (.fork (leaf 4391243) (.fork (leaf 51132458688581) (leaf 59929625468997)))) (.fork (.fork (leaf 51132458639373) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) (.fork (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 62127843418129)))) (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 836910939368709853920291733522)))))) (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 53332555800661) (leaf 53332287348821)))) (.fork (.fork (leaf 53332287348809) (leaf 53332287332425)) (.fork (leaf 66526963769417) (.fork (leaf 52233044189211) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 69825498701915)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 53332690051105)))) (.fork (.fork (leaf 70925010329689) (leaf 53332690018337)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))))) (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4366867) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 59930430972003) (leaf 64328477483107)))))) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 61029942616163) (leaf 57731273482311)))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 62129454243913)) (.fork (leaf 66527500755017) (.fork (leaf 62129454227529) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 61030076801099)) (.fork (leaf 67627146567755) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 69826572574827))) (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 70927023743087)) (.fork (leaf 62129856913489) (.fork (leaf 62129454063665) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4334095) (leaf 67627817787491)) (.fork (leaf 68727597867123) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528305913909)) (.fork (leaf 69827109511283) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440295481)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 4301323) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997098901563)) (.fork (leaf 69827243696187) (.fork (leaf 68727732084797) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4268551) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243532351)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826975227999) (leaf 69826975227967)) (.fork (leaf 69826975096895) (.fork (leaf 945862961526514563876414799934) (leaf 4235779)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (.fork (leaf 70926621089889) (leaf 70926620958785)))))) (.fork (.fork (.fork (.fork (leaf 70926084087873) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 92918464454791) (leaf 92918464454789)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 970605442699177659059233914888) (leaf 4456841))) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4456847) (.fork (leaf 79724190736521) (leaf 88520417992841))))) (.fork (.fork (.fork (leaf 88520417992721) (leaf 88520417976457)) (.fork (leaf 114909770817677) (.fork (leaf 88520417976337) (leaf 114909770817673)))) (.fork (.fork (leaf 88520417943569) (leaf 114908697010193)) (.fork (leaf 114909770817553) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 118209782210711) (leaf 102814874558491))))) (.fork (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4571547) (.fork (leaf 121506840682651) (leaf 88521357615247))) (.fork (leaf 105014166282395) (.fork (leaf 106113677910161) (leaf 106113677893777)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030033819615609698666218192928) (leaf 1030033818471898054197563752480)) (.fork (leaf 4424097) (.fork (leaf 4456865) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 105015642808487)) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128104447402121)))) (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))))) (.fork (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 102816082665643) (leaf 129204361732267)))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4555179) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 105015105904807)))) (.fork (.fork (leaf 96218744217647) (leaf 105015105872015)) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 131403384938543) (leaf 105015105675311)) (.fork (leaf 131404458745903) (.fork (leaf 131403384741935) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 97318524526761)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 101717107974313))) (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 136901614297257)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 105015911211163) (leaf 138001528610971)))) (.fork (.fork (leaf 102816351084699) (leaf 138001260109979)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 106115691405487) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 106115691307167) (leaf 141300197744801)) (.fork (leaf 141300197728417) (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 125908377247941)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 121510330736837) (leaf 4424133))))) (.fork (.fork (.fork (leaf 118211393151111) (leaf 128106595147913)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 129207314800843)))) (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 1134023806189555049689116655690) (leaf 1134023805746833191920087416906))) (.fork (leaf 4489675) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 131405666967755) (leaf 131405532717255)))) (.fork (.fork (leaf 131406606491851) (leaf 131405532717199)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 132505178595533)))) (.fork (.fork (leaf 114912858316945) (leaf 132505178595473)) (.fork (leaf 132505178579089) (.fork (leaf 133605092925651) (leaf 119311441764563)))))) (.fork (.fork (.fork (.fork (leaf 134704738771141) (leaf 119311307415637)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158785629363652716749034913876) (leaf 135804116164807)))) (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 136905775325399) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 122610379350171) (leaf 122610245001371)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 139103053766869)))) (.fork (.fork (leaf 139103053766861) (.fork (leaf 139103053717709) (leaf 139103053652125))) (.fork (leaf 122610245099727) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 125909316706469)))) (.fork (.fork (leaf 131407277777123) (leaf 131407143526567)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 136904835670185) (.fork (leaf 138004750229731) (leaf 131407411962059)))) (.fork (.fork (leaf 131407411962027) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 129207851638955) (leaf 132507057873069)))))) (.fork (.fork (.fork (.fork (leaf 139104127639725) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573)))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192058063) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742))))) (.fork (.fork (.fork (leaf 4456943) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 141303419363537)))) (.fork (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4530727) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664330421) (.fork (leaf 136905775538391) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775308983) (leaf 135805995245751)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4497955) (leaf 139105067229307)))) (.fork (.fork (leaf 139105067163867) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 138005018271867) (leaf 141304224719069))))) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4465183)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 1267728283084202655529647472768))) (.fork (leaf 1267728283084220674326203465856) (.fork (leaf 4424193) (leaf 4456961)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1286173)))) (.fork (.fork (leaf 1318945) (leaf 1368103)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543))))) (.fork (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 137998441078801) (leaf 138000454344751)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 83572547584016))) (.fork (leaf 10201751576) (.fork (leaf 10200834072) (leaf 10939990040))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 105563317338136) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 18321965080) (.fork (leaf 19127271448) (leaf 20201013272)))) (.fork (.fork (leaf 20335231000) (leaf 21543190552)) (.fork (leaf 22080061464) (.fork (leaf 22348496920) (leaf 22885367832)))))) (.fork (.fork (.fork (.fork (leaf 23690674200) (leaf 23959109656)) (.fork (leaf 24093327384) (.fork (leaf 24764416024) (leaf 25301286936)))) (.fork (.fork (leaf 25569722392) (leaf 25703940120)) (.fork (leaf 26911899672) (.fork (leaf 28522512408) (leaf 28790947864))))) (.fork (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 29462036504) (.fork (leaf 30133125144) (leaf 30938431512)))) (.fork (.fork (leaf 31072649240) (.fork (leaf 31475302424) (leaf 31609520152))) (.fork (leaf 33354350616) (.fork (leaf 33891221528) (leaf 34159656984)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨bLLLLL h sub fit,bLLLLR h sub fit⟩,⟨bLLLRL h sub fit,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLRLL h sub fit,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨bLLRRL h sub fit,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRLLL h sub fit,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨bLRLRL h sub fit,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRLL h sub fit,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨bLRRRL h sub fit,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRLLLL h sub fit,bRLLLR h sub fit⟩,⟨bRLLRL h sub fit,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨bRLRLL h sub fit,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨bRLRRL h sub fit,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRLLL h sub fit,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨bRRLRL h sub fit,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRLL h sub fit,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨bRRRRL h sub fit,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159094112616011870430550123876353,29856974738307892275596510602104835,244597423605448176702958263867608043526,1644360053834124907879560590187592116539403,26611551472501694385986224773140493,297767842154853557047076814216054706191,252573765106094788093570493781053444113,43567507215594198805125342282715160,252573765135816230549585931142220648473,252573765106100831984798803976665862177,24502874215652749248897149037776930,2341300876828104719811335405163223560130595,4536095224758256227553485590564,30830520495764038638417111588180009,334986226631124635566015799560618381354,1644360053834124851059899494347431228936236,233962301535226727747133575536386150447,233962301555033768375663631139632320561,281811994919366157507995793282596868147,3644650234838908657026756775990,2439314167801031911181859215795346656301113,281815159004971260743622292214492958779,337644439194149424428049649083057311806,3644650234838908665822849798207,41216362200273177183272971102195778,258732558926366215664046149,29856974738307892383682901658996806,3347527697054309484932488564812,281811264772426257750606996552715341904,223676219365146526047014994,2341300877964058310528334680027441021751380,285803329829589708179498157924395978837,1287211731688800043706501192404475069912759643485245527,15578396065443909484708332898619481,3288099321908733349556975439964,3723878398533872701730916634720,310722420152270789985177698,2991094064391856910206391095396,3268289863133344097525284802661,26854801702185222375792807223038055,232140323415797669238149225,10397551317006367000822953176407099044461141174114772586605,212692057929625910616795628322530791536,329668097554835392535778668967513034865,233962301564951795799709967101868380275,1535413860081115350173971381856648208650356,209004190203027195483829063202642501465242642108880671530757197945,265862476172014914599720371987679809658,43162096766047774152942870219264123,2308641084901010426155525582032168899842173,244597423605431251298635693903765213310,220668398865760987745790957904384790656,180786690857339584946068513693184036993,1807715528375983369304425462182405211590790,144701558919,29858083935000943687662457752916107,244588337056227926256283004403328782477,34400789148326948323602013210513550,281816538773338266188432059822844940431,272509427239327949962364259867162316944,256556743940895265172737682686775922834,29856945013239396743135804331036820,2700651024622331155700554224772946803036310,285803329829594543882776625237187825817,297767842154862020708585894520412967067,29856945013238511299349896722157724,281815159004980933183323050765439996061,281815159004980933183323050731617095838,48615614190648504690431772980521581183079969390951251198087328,138792767649,1644360053834124907879560590187592115753122,265862395022569459364472591800288678051,32454242362093741088905258800255142,10544766670267242479508822560052658959946198951089966420137,2003742094175831478059071972453712238383277,29856974723800044570451421764784303,25962752089563983969351706162401458,321024301736463685008572325110372634803,724429103592760930810884882229825300497623312948269236,4912455596463784758257670164662,2341300878207387803441047987334787848638650,233962301564954213651421275946368667836,25962682735907564155164629111148734,4437082994599965164110731022529,652578758135474120034543130847271994039715641294590147,180786691213871151963536491380830638276,25962603507745050016945417319125190,2341300881777161219535163002771723456516295,244597424051106590845695162835050860745,34887794776707811614253449079099595,25962752089563983807211123655053517,11419293828649534393605371506736860626130866386,102051551864002769401916959132912459337799736122996123102875866,40242806545342526425218438690803931,396613204642978905562411031858895392655160378543786604523512664299,381793820322307546892186173967459486816920626652495548688888500467,281815158995077412869076037362729095412,3961659608259324773984574607607,42594189297145527381072347183255824,88066134695864172222379536594530174921183056367899,47008578060688221176442918469746313474466139066849791228776744,187428449716929395677151671755729080618,4001278522268382470111868227883,1305163353891638711249719562344952014209143889315238193,167495060372394956534324562021480927540,329669314529129430118844100839923421494,757359293377278644350425545781647380288409397036323133,85507837704749248443686511819451360626735768670539,370205737580505572306013186340745384268,246643300694191126361149773,2387034936694494037037598642512,154871207812487934389456438956676354390,160191122265759653997735013575931203930,10495804634269127348596318098328572739365297085112700539228,4219182569978255863180027040093,1393964741398255853015997135834123091054947,1644360053834124851059899494347431228150116,1219710919703175812676237392291210963194215,168166895819336580068585039488288035178,105507819884,171476172314261078546475936693555925357,285803329997958016003047171118635356526,15416493383062681441518940687438192,320364475209329020447520530706291822962,301162690869207959415431686757634263644409718647796842904970596731,66871550712212615023107106616113131618596494774655,996467079758656230223302957909122080313729,220668399459952862018772237913366630787,1807715528375983369304425462184607456072069,38133366589275718217158620500136327,220668399459952862018772224714126823817,65890369823881926331280968153000552614161647616849963492053388,4555904682500627811459051950477,288963231138775131772162446,88065465499296272106124811959261362127118181077418,3249066893980144206004849523532388705260217070917089364029038054347210,4603150716731448603605964063926116568679676533960204675548086618618019188892030233462193265640247194983522853751752695858425453550961774934229331521673429063107748308250037676838096811207191456040575214072992255]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 58970401733026678280215617946473339831158926113985178204127350012846491621208845095406021921499150212850327291105438640588901321815880094151706962935167248169063940402559552242179761146633142377930530242943456007888896618724957285477575628684168381557072937499742588732581251775498073153571157675066791293147383225031251667694174957401079401244326579912381512386348832382079747056983646249218266889759085012701616942169317725929001426855741331554212861020712715052481635508256340197239476683546395831696440623779380544306861333465091094666006079234597055144086543400724931821864293780927502285218931860695539903428958347847430579234284378498697078331148258577746260626892526741058771110736055992072507123495566570753847387087319031505699037457688416757194161235441835184493035654355842311867802421671738760757248323650049360695427638450519123400327317945484818201796183089177297303666108695614977082833583022415429206319363744823074438745242657393480572255517445170881063470079557566985904474187154842669366179151047030142128775199954686758342507924590782679475134065354639575008739524965305871503627654471492978921366553181848306404426508044628639875535333003641147871211937946164664240584750447302670605980601274911688154984113505897345629406808727563775010950993775754828174122588395672706712732600752568624610952620915367421353530849924573971731461410806949083608302576068088372919870476391874215723296664266378571954990826447578871890973303578346098326155324860395680397304571244615052536378742828655663615248597345253017795940183575089787561716171090061496252892909082189972386767230777756958331819676923058992397421065219000786384014040350365420323435589795025422473134054614186447864534305163879740904360189280854482496379356167986140897758818649496217208472350836869342720239253141328368627603788643926184436292598696451671721360867537965211157654819264471652095532762281890291254652201030208874996487463488491439887710707637430333148399141197239974770324035135795027529396500048837730577941400346916005611000866277921590026250174708576283857468938188771019674269901258987757666837467015637165296141530297374799190630615029523979850190202227741438131927071555398379785208611179548129749429588271648345631424667994628992073476751973639099257776111494895432639153322270042041035562041505316127410836440982386660018034313802897536686374926701923503564104227895773475282790341893421236142533913619880835685173235212162825361225414248243729039799513447715953638778325671270213186476356770451914640454407141599066324265824808248570428186826116929450657610320382244764151099764583752470482621307626112912576435179186247843285007605819907327425499143106835293513188213158365832679491663533851741393125509757947404895400950240253226828088927052103817933728745032320179419828795011504746284539984165517211940242432070453775570799364158245035745051467763622391572241218600051108395041347737427635339532799735265411964650558397549650403401940752793002295497861231542385700719042656141876968311565942518966432213410875603744060117016706767585151235602514915228292988460557507336236019586534685618082048467632579262795173678521411685706123696829678310119106386398886049455929466893397342732442220457678523935622682059509690764037770154469510526557144917007399636753733658638521016900390864071107606526566215897606230720639853752738826516244757872798396759860343361683332440686461830)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [568961063418747870729068041217548800400596908015767863780519348409026177487319537000452100130084441133604,156865780468105192064803280796294844968,30830530399281991810323858977591851,9318476884964324851664389384741522083027830441895981945394,30830976061325863755319075577106997,30830976061325863755319076650914360,1312286334401572154756402450942347593912892,180789044280418483373714350468254405184,40242687689799242288995239051301443,88065465521041110617302666452590297928731661701701,232515420433403328633200801481528495270386261802918630600484216836022136738413,769328991831609350581043469217627616908439223831761529,283144549329358857250766290268030571130,34563543619306501129243931917488763,2232397228512789064675859272390969140187773,10750244246116578036902084138262611326829073027,7405593202874837781294181621119616583259804224958174270084,19310914114291507199118939268059783,34400779250852148744550678072136329,625352397960214521322254932853759369260238482009193026693164896907,93912230377369239012818549569459587973738442298008,218040415103745506157639318941113197576312152764601759337644582559240403292839,209896133342933765938862153350692332425432494381840363966302041300073687290545,1535438453395522520073505894669641956266712,171957186141283276780163333597257391203701160286268444208843601647265277872667475262118345505624730868225063250093025374698050287,70712189237789531860513666502719521694941474368719289504305906,312789652361913073326420611576915557808347104268652769424328154738827326592607890581317338315316511194264413361246994,202658685514545863191027071792427137211664365700318321282701672194888115294999,312789652361913073326420611576915557808347104268652769424328154738827326592607890582939980609673582478465521915368216,38182330610585912711810126694818118839812767254754445587497067157598792714575149416590466881213064829662079849256,3464769507796557212352078086880296348269445739598919796483791191282489,101031713531268881230498279541862830906,27720662395606491301628100690412052035974840117790755445890791499075687240,200727545010068633427437175704557556554,209169109764028522096759627,6179728474133059506422748434865051850924387480790463419218,7405826668991008694144653086788194059246616955773423555412,187428449716933024225552009706376336214,2612823410001297158385633533558301172673396530071207118760904604287258805139614357333817433519359256265386112213657916370,50579381095909170399473890393793682158460579815991164943266152224293131232,20991059121182835179816851414009963410205764838647596270048799229585382265368313902893502413366446078970756066055686017094634,1469511333423993551855374125215014766851040020971698392470073374860387124080838424559890145264180904092927531699078773933838903125708558146049021,2003742096122952698693800742034327242281983]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 84468568878360291792154971990148971198856820754096694643137528542413143219347163193853051729704027527827394192516086418632934736209258425339371304702589520344771281494985561364106980315259787813617142355666880202994208541607778936335016306805165855239699360445486832411155679070117320968802554486718427194128231495914680775998305122415511114334761926314631645570439067849317580329928942332973932374510414013920915426048760812087646917117943946388352860972168026270033025916370234693650143342235923866834200858316522500920561491374874335234130878116025062626885278461771463057095628758434381281878638318039690138504022692226554999773614964560975907496362448685367346401385665740409236740142358424553212690566239657577451204328593351222631033370746257678790087152343053730093552675754379742164069358695165751095911063136325634608593896959403527858524304268781373837805227234205359194301558036449196629153745652564258186054540845885820652711493451019158971474275899826027045873881915089299965520709714261741587331626394917714699906172622096336463470666183955741676689828917211331121620249164087032781238407107515923293641534606161782828828431292062394001128954240155403852623848402568073540818850478354355027415135117812644505669251373730150842281063182221897628195590385440333119571042779091881696204652514684143679939556475981611988923572203903659997630920622683720602991465241053342349391322761916801889269726969158503527215415039111327937036871833243098524796397282540121805415683624797160510589566288191679895593405432475259184459503300613499686816034624249945046839715584909920891057641991471038622594700263693744255353845637719568428098713106766696350231313573116045413173736949456834222475014824909362390515647511156265907366797705268526302520999439004805282730056545683740665252801963991657938969209499545095051872790457773894085098983842402899649306748140434212298444350285595165714115611117866294942586867957830735078378350763298303947523732475669238518365625278708783334546919480076193066260626386963990004239836075362449024751410263481908209003771408591709276859374338466494706987832119120650358194167497651917545423240265812220962820516969116056433879293429677358458967220159018434226933031316867067989533207897145898667876886003142403078762059036743393498709873291894916019226439747400939506608614626269380641687375036154254086855966327184304637831373086319045223878235368487530259942405613939710031420187332754422026059246523793513356612706050243561363813544559116043399519604144517501420463633965374012537280719708301882621015188088891211506877594087196795983023725680018982208197907045115591604094627761748291136779181576376909718349090692609972786802321336686671473718576010068306985781504262522710620015548242261578643137442771447404584367873239162377724874531174260441091173761714476740078447814652741766846324680972085317329879673)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [159519692467025821451053476076013229056,364888825597365908814397958099624006658,1860300352120032750848159034136212772822423795229282345845706898020621902296912906,23853371587271864559311278068405261,70711625279430493213566260394263399394469765699013082253431870,6669995342892899045094965632595326704968504725322284143697,37322020676646714446683558369596527,474048603924417054900763800685793217871128859264339494343555294837978987828353,2700778631483808985977159389119935047570564,246643300189752778354857143,159519692467025821451359720850674422996,170155869668251019964563625116552664287,414362745844317472732336955672567365291956711818263580022885065821667763688672,36348583891762914606380712413107425,1376997623410690678515672364753467167166164705389057255,30830530399284353119650679734310121,8921354423558972639495860784577564624485618924,37321971167507623768638601144997101,199392961962968711021930499327618585838,170155463990343548956717679044817851631,170155463990343547774540764865192793328,187428449716935442372303115347059610866,715450367837694721111133198928785451034179580096681224,43292722583682076323749390685777385451028700838682517203065425284433586713560795931437986712637922322012929791260,175343610877793290825687873156037793593154195128917190387215317612108879711587750567720476487276373408662256438270964378997200273,76338237540215795952050464256236463615217267162148214498465173,50825325667943223738603965889151102211404189858900310816986544,125837411308131761711416542092146444062883907777176929925933494908455935896574623417636307,168166895522203164756090957260791748053,216635810912309843739743424981030371746855890127476479478268952152528402394919837313034489275554864894734147931623351722327512575]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 36362512844729529276010687917920156925416209278764989971798099719614849462041165734335556050086067656805068354486652332230264293463961114437274731046574785774852168870218720333273148619029153194778198510702496133057895488413404050747049448432936957053594703302854941708298862153795469951779312920488489620512396982502540272463135705291101460173075420935540072414724475285826351905880380759400296936202284217950984353138532139084350098890975272410884779998968692175264852243670466402850812842816460629383850743968623637168513515906542788379898823820604242123753282076382142841352327761060077381343030182539852035604698941868512805988107064498118950438249411368777878124321708064125353087815074746354175150928742146907984560671448311662323572850742924136234721358609245270751402959736877627324584760101380897020394717715563442781417297960221568060558965627892731168546490049149266318735949965197125316304741137578236889326236989673480866932770173589518436762196447445842181831388355458172414471892933676819762581469965318213163403425681710641292662233634122420916915804944793069493290870256315291636384718258469368180166953258104471033909600595105116655430569814093549457525229752156077571139833466985646207080674516124955212101015458808756207934365705102299382779882054358415595167515694878605991842463592577783056646802227037690152676926664610534466895783370607769809960061968953552448880865491265538703667107750996916451252029689888559239197822411548572790233630690131557161600617891912770434673178692235865703982028672664271926781443189932943117446054808378999622831764940677969493224951001902318231840535434005682699795178360415840320553806342220669655473097807579618365126160537359221610857957905258180171858068107411109362358461351696166093566631464838078166860371937022958041229905842270683700725790948777908372881558139286518360014352081831730016755140838307851413362479224674425367739330723371331967772135244466024309679184489097460673735685826818846704035568478645449816301868684809319365047227550425418448901565113415260461462450974603007592386436416755724036355516502207295464953991012778436865453697009056253201549383407557032940450036444987878742349165679860497141048707848615820896711197160972421717304025878406543580050145643022156864754450551266393089679799521826708352207651955077204594227126480929699259608443696011944254285002028134289705178579547291995009870763574091647251093699588976143094948764191659323131097722835360058492543130758282097762972455608601027724161898148857239778043426399884567037794091504330861686871631413494267259220234017123876834813065573946505266161482268351752911807279333590853343078693707552818197808591657802509694742870964771072554222725847795155563516663539988024518893019216640759207390961258120056666704582010324563534088601919815338060862834980244776187122569279869621487535740)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [20991059121182835179816844851957415884243795917900282883838394380642344053544942149638001379233305912315159286282879099835907,2562385146327930426843606056932311282228849111532411034288198703136331333165483138871829995787574670886581730755276281349,26611551472501694331934218119288370,2612823410001297158385632532179918789761575983895617580221665438176394354667967329267535987543489370193674734280338675264,1410231160152750813608633170766237281293942,1173692143773400580503258655128258415722695245610242836360519019952668309806714692724912266635784898483848,47047830277171908733206081831077501171590876016143857045579378507714926227,9615134679160144296604897422167094073388752924851599771514690207922828458747892278171317073374151567305348771,291381968221724326226564800,21404219101676590247436494394151312857378354327183206602208169745217146932369192740674084983703485337842553159137808832075529,4476666848432088471460024293130,187431451830508120126124356534456883006,239737243141772626007758592695122152552324163901615490611677571601005988877173446683662183,175343610877795753451075147810988561033160454104839298848694707901689445055899064115604529013766617030194689934286018127794903028,766335836522799237521557808730196316637736073142474751]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 477895850864194960657895361504735308170103877467281490136761556597805275220350043616781010739948189591779031517502041589288538835001471193214789926448180605327616074536141001349709814299483700699815191569420054590754633592562061208533542879323294707201455516130737667375155797292989262511747396941379832473112311288250509046525556100059686730213486844943454684222204762579849547029811842601644576016813705293163883981723300550782584157297125122843265392112942832049909603973636904839562503948146928063238096690509839776302463489672722382152909205235191079464380134262836936271053733361215425732855966049198174738517992677419300812591558590591378468483920049670555719275367968740727639071139739332992618378509464764471301195457233657198191598866071152845951114086027758751140228030256221502661342235911624995640714424001142829249960389161353932186096841167567217231156544661263342694400894860227908996021493516602477235334496754230760000031005002011538906798151230374233760489265136135224577946597685833997663635050722602755921788640374661316859934574939666056477559225005858827431578977104927016184212597549490772400072201528044816165196322771460399856484899511696748221296771299959497934635582088693862269873283978048317018867255776886083170865543725001460256611329162302044061958926565303804007834869005588530209940265881213948395928096086877517576275479381075707573193733694935256732026241465894185512413023055811090519082123677310560726062719059917775026608928758284099593818189759534625746460042332317015708919327030756216969658019199515580642953968442056405422508098617352619840383847208532305105272651235497090307792737039228689041965281633195877180166318457650070588074388166174109998080614320106958856558276583767973094714812213117349374685324283713587278578299361142558308557984192279099546931287633281614735378295930906736199270385166548112972586115828862004909455552621215129264998318722316699470917870966813643061948601211838599255285977219768890711614723368260370945049019933507046429949891704178651146804897468472543960514139297241622502831044248525712297609243221457185675691511947322117445746261895282480232507809973875410537007176047063491698763538373765510113913301229381986452793785610322843870704713362900827830601901495987356866078361216454102937053674472350522746823716221610688657932265115031035738178223717583929185890770522980699342355614019796305676082236508516504053898872677140440547138339681194211125241274684357618663824067817013103520092766825463853237787275951474171254262590636473351937338561272016763935742190118621475869682411402417702761277263264583243455966908626662885251307045876615648144699756424004677272256600251370076449974747444357596815613057248790594993965329477466123189057218162384941490141085076099793071549994837)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [29856974723799453788243500499113991,30506011848044368562144912618559574,1927443741467805997395426357226180711618647,12550154334582335204586772685794396782486845548228009706065238980312336759828594171855366441474153,291381969176502840391899242,19554312877441068733743099110234220,421297581519177708021988646421090265463734032317628445678962481342,10750097190959755092590190618226894356217075928,1383005856507937219655295756560047774142849795557300489,5770103295267410638096789278222414853079497216318168869965615583729934,291386395854648575399827727,175343858804044790553130770810338654395594960374298424549964258113277420651565105742960852128160816989716138300110160034562939168,93546854880940181901302543854556735548646977444133,38934102803484752413452465311415864645166906657899046516684056164079338156326295698168037210657969035567442270502,47811899903372088631067592970581910326206108539353174508837164,291386395854648575399827758,31144144284581315612565482717893239197118909613819299304426217214868756785,1904766324190278280509600587437410714530006035430671362743655680632113358715754808,2134978828113223632188955023036631831024625932690642215545118443917753279151280893031906416954,168110797043825534405001459252559490194109838444477340846447731091387588267381473835227481,34400709911701214947622185958873434,117032066319792056822188597989193168031060557250850563217598023113168913473675572704012081649932573028,3801721111659320635742936515358488507826607735235566435025478681696620,42390918927874780071819631564728540071448261676549642895372252285841780365294915508351187689873135139064728000904,631678291168480155763743741421797219873101170876688671925935714213248713720870993417089830883159077099930,5174706321507447258212377625902042004178519190487943186124655775921739848923590113525175732407384898898762191,156866754083247740392089544685880351186,107215930287377600863713572281069721344393159009732330880711759420704674233679853870492016030781119920344866391972032428073744786354792173917959555750399]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1001907611656260149718938833133814937430008440421460028443533473379718197286257063181842404631501819775137583999742833409708805035047657973853274347021457061656808055569862160266062185684064608009406765833425836122372801923176981653589177470938071504339354586418322787890754410746731676884187726985463433620412633678930489748908717538583612834298566490824377971426477824349455200540018819906829539417550173700419511502980850613370500569749186466669634524698860284102725198071507482245540174648487614481156014662492248151521696468635980002243898787968481520518563364004249481172810670242937138124884215877250570150146181119318554460639199255069149680365973602508056395110901214827771242516275744978081223793579205611000250622834062637990740111693692530776020243382632772116146059872315360735727851671070298249768660016740363998513765788515374453017360289169546575469454348540189715339319323408592382217812957231762153179256797165052846344743786428992323136991744304058404413151339855167651782510586254413581779167549674147401943350109505477405931541531134699710100632175764484572899558734197804731490952652167958148738473708046044377911237337699653400103192946332053263230728984220537231911377355582578698177945595464569115874963758134747424200117456081324670728855952656634332504068344681231130394724906080521497547003917017115006767646163131401426013248734914667110252484932319273409835109155757179887345874281207434850173819006809635183622405698869625029674469708403754799463191249562253257776248264421280647612226672741376500012970902646830325328985487457955737198650350404765299536764591222371772348950727317643411738174541234431887487252364037638857622261332760463533619336431124705903815105491644866503417801217827865053317520608083301504748934965880731231654770136998504703675704169251181413403633877628907199275439557094405619041364379466739661445673045530494569810780773024219233798937527478898347019548385770023528461096865153603918402214709259265190577211692370149162417449314168733537188480099106676845354765513511908696724329489527298797210926183676598049013140009459945978806901777888972875434336839541283723119861969023530727104207135580896826172736882265937428923644135378956157578114213988250345480559928914144615677430994769993766079201988034361469405436725960220219670846957362077683661229908340978507570308018048549399472144561195664310837089318810196199880361487504249704152653888798694527732086061736086506651674307840785043025158727416182983426079663387240227357024412783514466061801329554443245857077607208851806481334049636189652184148853796676737073079456876718746430999726818790638873441676542654306721362528494939191896290112450463996786615965158410410674562758241137371436347358629863590651149882466439839433435554223663398749509573272045036137455723781692974509980336876408034975435813472259594054142788316)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [573443287033259052787799030805944097678601172641009579611444824675451912449060766940259946266341371583077,96793888826822276458179657728719366420654058106212069175185127317272610947904358539596988082435922604,2804150425213817126394416826579396235262342297482893113823149714840259,368634805545132195671765639297630480309894363538101186546580855503,996463091831240340105977808857521179073234,464083913959225266852533478510651304066787235424390795143336729324,6686764528053484040491194958734142294413644580511109069730680969370359,168166895621250457747575483105568103213,249905249059177049409469909313231002480,256314707251160942759385969,170156843342766329307516424980729174901,24503042575498092871262468245461878,2588456042737330628247448478589112327096007621477664390178331758959488,29856945022911245589494672979958718,4752698096128509816095271644459944414693145023965244002411614078281496156489825253671739890220212864566795206,177068564722694992092970246775074803527041780128749896142526486051103473956136558177033163,1304889735695677822140249185147875908524129502618937037884334789242567328168217462162442706240176217086309452029757461241531263571370082881313791]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 801386484493991716277973104317340987937865171382219229781363387429954856282922573606140058160539143674193484929106230808300693714699267432118815644495021616858665843815767292714425885609125119934831270568855550466141356848378507187554399844259344797822822761103366936834281478397972793313283597202050821244386811282860933718524365097962397740304226182797119232007937345634881750057259721750298073466728855270391516561571140500100015765682595126377812579286208990519009299215255538354956841418914807413463421663148345708931521640391384109185287469596433852632767001909910836873320837203072312858280915473991368413439546108219370352953400248199193551556704604569625406302177054322442943410820504316114417724186893309264920628594545688268463903627414033527015999127252218435750236736580121531564319790479743134870116254842609719813030905937253972260232971176544101228302558275770310662084836521727045415997717641294313583293199946140399039936237556546906321177042165178207138501590255595728711105660619146031102838506140935682545054671452792777085257368705506185386390158554904230099571741419650862261904047433919308045412336569943599036846363185389958496779318494850801081060723813611642132769570601189062058057593699110350146040207154596827231479469302974915401263674544907630063408463199990877220859881119063445276014305819087684371712525474033778423961934690417505429048253827655871087052160694072111056335000576707762921102404015368460918242050763236383649736333859619564082715959092967935323329419345533155441664898119267698575458340036855381456475848409433743624927216366272956496936765458672196752306435041637352109993508418072530702887876959991173066800976266918368664542782633478699113810698329240540027427484654885918640329977000614255177887656742015730937587374625957363441230399471143269654608262949800328101064432303745652417098657801080083521412872427002606488819374325044694009992374972159968256047332371152697019395154388449069065660217086501121249662386397551461877084679554801835429291283393887766394471950470253259727482386734242870581560749705141906122396792975757149079984223602940086912225052656990333596380640214437435493062781121013289211218206574154390793957624107860111091667999962461659340771193344548486142958975466687558248951406175153672348608295786198765167573790173894021416341379246632392426942300284285307305393944666369689913977061466456737400146041062402664269423790237318648163335717796348107638330211463949136895585985821785186839771903240163317643790147916916466396451723226616524259836999319479638988026882060225210748403773129423217051113218058985643928726995940931364680354305566768150022271356474187530455704981657334708008026650427370769821589938831859060758039994209191311964261600472930612267734167617448834708334703471138852211533322159087541882439385279882595789)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [256314707251108159758801979,49477433819482000225286348767281574937536550544779333565745464296862063988,70820720436103788258064860768019324760036841391999185121232480970553368518496330265676871849958546869,235283659847144285905972078987900427702,1125555034958903081459006427133239911998169583847480761,31813107876519620539307683509826848448578382892516280748175569367517173884559261507012,170161711645957781922535421522920349130,8921354426882854004577712750464061319034969547,2562385146628764071235781242246268766782016215827720763753230799670478759137613021453712776403792821798753222283403304399,1904775371440966615104556148958080939457769213243620427659045587244252505748282856,3208617100952147815997160161076257518488010876649804081429611746696682,171476334573531860769539999293702774252,11539956791536417151562880663109627584761276484325760580842553574207418893717844562919096063917698246565429098721975637925516988813254134,83315049932860162167164350407357806722815250669050,10080170794473300333470124544805163648785050322621371646795769872808434801561984394619229334674943]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 511326523072063430240655257777583364072474137756106173576383694203877135101724520256577119497150617930954739751705668021842025798413125036722382514232625145387999927941132516961249364895541525893749566343592942294895706896951052435587436682579970668643693754275105923064514059906821854198090166611226368659016898352725279283355957229119634814200424231471594893780351657611702263005083412446350619237980519017547234921571292016543637383774088436780870327340225070716093355788997994456432220213370758413675839104162183500406968515588394832111691005863526517273203831093207809707763562572854414858934095589349926276389808395554179067907305690926523089553101904765170778104953470656330258415362218776793420068243496939155272040762568595419941943693171848332432716263765903116306658759529916198326677213895803251065292482781452305668804680386385262041774524495381397418750798125927307273553609005240463992555135166032011357084625874117302409218802369074338254581332653326773471683169831732525044490085465224646018547930906426537806422498722641599352076347775855556072411406303810679944921512996874438650994641755303138557706247799242585718612929200414372526967178983191565423603574521474351613918344946731221281098739092163558938847718288694493011773732253083572873144597709213094101347805890365918693755008778268246048105164731669534732935747247367578152155174499818111376739883967726151023336058798469534882567684409071073380636981903213504122854744084699258236085917681355250931005476770149172731133485776870112617455544087008179650893693388842653467125853602808356779140046274129268373794744761222433229053901085615616351371849043186475808897225207087589578451294846251231523650901400159272957167403267052613209380459581369302862606842653631745112932650331150735095416176387325238883787314826821695952679308454899507523618054952247439601234131955281678303409031324297035741579748605497385066769036407584609084572342566266476058752843366034717223300344351155386196577819243062846039352738143403474910206717290200102741580601937688932748883441820168649785487529220314302631083268708229571820940735883159706641649688746437781891127994212640559359054538847622370470052399038029634841565501156401404382669896096852167941092528795851019073662826054123380735853337735813419281743675824641021590258059600114944204528659233840598422033085187722167157586002253162658230888725837344946092312032845548807827608354715794413740157259486073318002835539909841725202005211884538576446607585636149727715089841133285747659295217406024555616410329218340956366004799437676819873559210105654043660362921985036248199603949231624787937881756709485544544144040616205603371509079489634474844343713833270734055918804491741168134012430955630733694705825578735303467925313623749579411046793533)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [14632474206475647816298437380635857634817924364155361178000146889605555784558500650498,316485544778903794068213074315033565783254169482909134258131578282532208582342889596246457256329526770895396794375798,94273635818458638400149516875534346120722005466756,171958839053597483062291659451112976626967704176226644159532476639937101329256872601392117616995867242622970437722860113946058461,21238985382533364785207724763055548660197071744498687570377975609203757965330441284358566264383942609792910696008091430920097,46824574899580458432181784957446960892412802834562319823621493549668507556,3397321903617174658098750237387949748058567213418874725370752586555324,21321647627057222191667868916407499138042469655171534760038886570393890474350136838819358227190875251261546932033287304093673,3472296074549573037130508655580766127094784079710582278745121155326765810521981421058818955608677267151853333876496717419585259830293094317972431205714340616203174540320767]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 27798559942101194846434919018175107157476089084274771253075292677010227159576853457822174603069036354648333430330029625126297613467176595377188829527354625042063699044485494309473448317991473176766750144819273129235833112461321811833334385065300828802196274596823654521321126599668091790850450484852331807991633212526523504896055412206104354020179282945898862451330060898587127435682218616022476108947192692785818553814079997734482893090076997362472131126324390504036620677723244413034915465156894787715372955395636349266474640520317889753621858644901143086545966671549823754964873899423223998146751366751350339623622274843659821856672599747235006257748104512923391491391166761670168518555537471541319336337945388580386940483352747357818430308882294646338743147779442828757315720395414784815558455047526135304821167973059026923136674570957689169757143858345816521056719354991905268739666895943883467397056174793662319986937401734700387693405237032862383000731566575745904694922848161186862482097217618333385628972182054935676510047101494512168459732362756106440041262773184787507082573090172560174222428914023435004142528166115568396339774633978007113301304393620404720191063229221641362338924155821330936816166455387530953843702161488677088750185774588091233900171053903137134521730852014028641046739500151664908794937323873188646703090188779389328521577390430233373393321292328017751575520881238235446170478882031363417925785386126836649732301609666236826295138625435643068182386883892514660551469794930331949270906930807265881677413435517353665821355040177673121437530599148505495674544978496587689506167816690103681954330602798533518149787529689921658678397855021931430301816705191453544341391109781102089937602068562754219326544156260357334761367600038975122672148058446035707331181011483808133926128910740994179344296024388953436819967483645566136125264887013758626490342013844135061858284533891329285037886615039902745381168358201715917388500352638212967027929728685019406845538373526880378051529109045592501085871994176493114634485563601691695173120476558754353789870763229112064379156481939911202797927049986349990293656229143605081623162607618578116928399087434645929580576449652493804716143384136663710872297425628686533753163648781159683893050763599718687573380479194905528455354398064905760923174383078503917546219318981167532046635855436009183378274218972036569100430065903028478103796762256612054919108153437141775286754917974977439927716448753854609701686562087278206918618351407192171989205447737889898401019946896045677193651267427188374848247860827665147326824311966059497405730227012432138945232580216848542527240972420074049662591686169959781569859717733923949376501402766273390681307982096643602243107170694153760187351484)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [265862475865002157194043504385235361862,38633489352893529549342416298221870817723057985798462100733867933034905599497619936240671632501061586680386003238,70000501373567946318691775234690260893953532140374484079777784000897960475765213576455350163618242872,312791155594304672539732930784947343415469805252736173300163530092867842398816166131210828152394116202711822777819580,2562385146628543877445492168990288637259528644630414731674939638520773363469154353483434693901787854352843539000546402783,8544979003756894278983721446773813382917760718078383379712532516892600475362847372044521404113407]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 248929020826017186030072169049841657501046921338817416464026473251846629271694171229159099045093680519325081108643980370024977901907286771951294036101701816665655160888632846323821447236567538274871361189504150689398723665283029776692855089241549715574495155919347529258433946500183608945435623688244227946058618083466445240764633921660163371454053102472433802919292136059642307795027636503541996536548840206625444075977002730332173256044664582920675069339813872791686033494366356749230721160821578388547091468033525622827304770012498619241323345007007860137664540211006228992982366845999513877110585215885715254258562567748007784559854831241493912827429465394679729832912812975145707609978919705814234660058222461441020445296594317998767016709930894216430673600192842238242541759122107610135936299262009530043277684182204743617716563896707726421605033154235288922075271202416525421840004139706894885641836069277844845176182152867532090701418681203944137087574697710386811378006047343446551735855843883732395794451984695009497483535582687198201750816637468176354953691297278354402938547524074904691078011247514886168953189193378528542176690727669621015079379125672665290971123937108774632465523394360045562588542538861437215864166752755036513027046430117053471035843941074164650388762079418323888913041087360738393374954284409298469257977901544430993842841017641915126129073523203771197406572495697878621079912689401256969305950311564548111171425154885568697823133867564312294270820870337239213450849367374784987487756752963382495877072011769907772009774111851562484024597908483349988040856744420990958516523118513720726615512663103077143698857662674206729958388105353639194233598112161341750390201613466201443434114022925945775134364284936676925672372774902007293546156273090899583535899887326444276213578715172315316921607514255069912418643078257072058649563093647984469835523827775334726186804879480142647445628718697934263247412125964398985423232655702259721651616426571521844234293628416436858491629011004814029904953696118563932472688033082459970899169417628232319730642034655991789060635162252663527851512936114372727351831713832704456688667671273312919392192357720876620340858755511686447860579940342942108121327931066588606754923530345969664254833579528367462600988153615118753852465412575524132876261026637320780774610199419270830407550082106856916786996463472487354050492952157167084045674141099713914290508168312932472913830265008827271650654034626278548852478287904053030903521279618056886930083532449987313407355318641986150980722836539721284811381376144467407552120966850378130867287825992727119464050177433383079995932488566031725961497426394311581559469399630024443792504184753577199596365309260890021)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8478221253777206505101165086333056727981066831432491948157588031140169416534751315632743837180522,4660951429520617016239442413010255533929601962664062915372693662066783612272532714662716116565561998871470740,364226158948487145192726947026506097317,366884614940056976938534561147066786470,45434994447018386152554990564090537,42269195287456958222492404841292458,143086953132,367547281588935740560205572220184699565,372864193572075404051820800461306077870,372866140921089098366601692918328337071,156864157617870763629943435240900666033,40242836246231619887554211526124211,26936753373896771997326899487875764,4912451970867007620265117262517,3644646608061341711345616724662,29857420399139886651724736125903543,3644646609242095408873055232696,26936753373896771997313700248068793,3169281252668908119266956419770,3169281252668872081673844433595,4437086614293784211702045221564,30830500677841897104213320446419646,3763492480381300689683561194178,3644650234838872628229737816771,2674044787859293618926168253124,4912455596463784758257938604741,29856974740725743914825768683086534,4991683760158784831759117460167,3248480404358026903089242710728,3248480404358026903088705839817,5031297842006212819711761982154,4991675297235325671585865278155,4991683760158820886948710458060,4991683760158820886944415490765,3288099321908733349558586057422,4555904681762703998716461064911,4555904683533645479585176232656,4912455596463820795851050590929,4912437462133768681051288773330,4120135273887592216790255018707,4437086614293820240499064185556,4437086614293820249297305215701,4437086614293820249295157207766,3644650234838908665829293302488,4555904683533591429792578020057,3248480404358026903089244676826,41216362206317068411627154429092571,3644649025913053013600563110620,26936159182022499016046890506035933,281816538773338265745710202053815706334,29856974723800339592255804840256223,36348613544294680262278551577207520,12332962937225450169641896680104673,220668399459958907385740074008964408034,34401264525766285732600836907082467,220665883688486002845391156707193168612,40891873368057206489992163032310501,28559851261624356414445016544879334,244588337076039802588127547318951387879,83315719020552326620061374081503311598517362631400,1269232338501753784280145374108639786889889920920593129,70273907754908035276971735211239919418698549034275882012126038318950880446959851941965753141176673195,26936753373896771997313703469294509,154205296027628878716593712164361741230,86968625658332802554623747839752975527575409927090,2341300877963929563555027906908830953808819,265862476172014914599450145013847565236,210375525853475886674191285,1295932843748941259823268897879222360220601,4708344172959608991269256343651826341682349309399778206657,721435216507172637956687362199273830689937930393756620,901822876168295428741726157806339597865905166710561537299820848078,70273907754908035276971735211239919418698549034275882012705868595776489806047547785301031968147874772,2341300881777022569041541946560336660702165,7293363314002512956293765874629661012096283248801137889268614562587609,25513157721147634890832986995585722050992880147189117816742879,5278704486932801663961462547424,5085147091958021717333673785667791050525451233,10526991761581476664217489740557154472365401058,70273907754908035276971735211239919418698549034275882012393658162997061082066047729483954907064148963,4716002118272668671909498631581572227684547127798870566672550207403981132689718578117743423433097726857946090,265862395022569459364706811967606891516,157130338340923956260304210153492876997173915689982,35536035490321988414914140256876655027288627134139827380502416701625299749796503476772606045632146573051097760958759089316863]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 363527093313413279728000446655783540629978789886795357591332126294791514126968277280224958442562936631009117314061382985004239902322388896741079456131016658985588631563585770336610674599655360572655778652504284550903610113452025337085003276791783315749852613156577295196987293155793419601660142169836031401874443833464079871837620211064841378416932304973049098393747609731850658989911577501730034116047634058580282277665918198765525211956584324510964589615666374070996755445193392651952622990901117062061644115249907819256119912051880867529197960590402626720086916313572876505081104636672067123802494486131217193292245559724759335374013092812911807143874995200194495424216720148057383965155274548664572461229514624712631116194375456759450278967868021656511530224608323400472007730105451170491721068354305057955937429590145060162445779819603714147784207673339502065102660174070386882686958043344079046236171268025368831292794528180656924511740204867597237219661857312462200535709476717244908940768269478142888732304270858238021988427387488649911682196455798600935908002562348448039921329748275382820704017827711947040940767631933852373472479713713235405088829275156527704799929063856264786649709761021656968708581749556291723967523953251966526269817410476905646734559304553891535895749722541536080149311781191918463476761606218191911423697651265888277903284825620058443157273657049024270537201898279825546426199251394387135197168165031566303844275927287990645187471618871632418149697428173116268384571817897191769031866096757280415241406891858013433338320492870775870971675366967553725822523054253445508471926467042903239691280594087193711018332128789135936181915999853934103640240363451252728267962739599604261409015939592433568161934572509555952170430544368532669490069633979917340899606883878606437813030127945573294399493384454269841019717784072048959945954237192831042952625045749062595514299523563885366592599734563195166306477790196777362702753605919795910694077974035131220944485286603611682555608525063701984239985251643250759145644580028652502516403704099973645750770696966642229592413275856946192122048537515137576503924408769115846753566620027995810433786145549873642032713200230196559020600400306770283497718415734620309261715723468698522121956743441385426957750161649395021085626557190752256236098561565521163349920746656048754071551450343478103121371394327188304855080722286000461667440241566909219345182099567649392072305990817825030542188286767706134421001807179915170849275622071620606453631972911563534995584268256176492487769277058489139110360448329247607408453537595159809531652802828287306285418325850211411015890717645625904887960434741501679694319437466321686774132510066440589632471008825054888982828369204551840722593270539886375904155243118052998622009725935313553553237843539208325206052645648720840066133923466288568678128918733967297330173687866679662721822058280742263205019208157831949473569767762223858113885571802580924574278050808209739702631523924354742453415590749050530235086449550722747175179787047859627466111513589076992170164557155421540473075665063426027267023129181917223102709682021135875925441732178151807046640999514575725267372012040296727116)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1481023850745307100354381416260042961986567,8578357880237797275020963770903310475915350223910630128433354286981308624131274305260180169925672,372203474579307724337596985681841824810,14328843263741064421268394446619664440327816233486765521047984019082097076671825585210,213516403180900476534093714845086754942662479949568673466824783545265606632525,21371373725824522494975947211683732523646617568887379142769335971997200408784192775253,18291271445109720771350841927893319056412170398250092815931214243071562445365217776002869767185494,168165110917787155334188282055131669594,8478221253777206660734779720158179467026056462185832637261496166100771174842559718751271781508468,5910018256312258811709665652565788998564581472939274937720,10397647096151864567876851001816500979657023530190236034426,10544838503803423418001515750452504342853194481868213593514,766338759793895211803251196469301166398660012749366737,3644650234838800511252675732972,6973060109454255332583995779754720145112117254543066770624314202410977137952949056273939724584163698090255871]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1645877284960594378892219252908276606544322526182834212319562596972187059353118455471249277357598637255792209704879493721029936184028692216263486792343752569551070676503384830798142470325620656281790773310975010512747923135780276477456922510873846751259794007639841155338117641501569027357772715470463762610985320232409448272997734295593417504417896320019633443216198408685379787838793990987090918555114863981086997314793914579172126330292102481079470488702202710531785473996595364444221868823501498343752457931746483859309025118275532793173653120304958030613739845406804864945892785139913624294288667334763941446202047637947841933580502309786879345587219431746512534783855910490026127795447607451946847870756980860162205281715387029075559591210759636161904636925124407470788240791301805235667739728068898008279430153154266763029846585529284726755322366199270716718971800103890313440204935145005278982902376226123243532233106578864536444287036333699901690286465631612154373633528861511511303121904577761049734119867784733931869192269789774255961410299695651511929804593959309036162943785110485365753766295863216922904286507571419063928310300611178635666729846838225830725261192757867536450218954770588709943931323515714193140588489924995878342015281408974019033147744462945883064741721458383806850249606222161272810823179098434305096861275494151434754461333107533922952978234813087673778848230591760561331080694325142439658621620245438185439597299232349996729579188623133055222663888466566881389417814151233807237306099871190835158289927600336742068873851031927871017111047624055825298793961673478593739485034601033919684248367032023495884874202324634160789617749714170742582891868963339419799354191233414114592708908575504157385881375542931967602591881509407075889679323546117063086073335632754565865691596203252828939922335956771692036392611771690057641177623383857682875743996505407397461756613990156610829965305885359441214692894348256919354425388375795395733117358580663225445637216592202050193699427567556754699417007072764025639279534560944007467549842607729817662785658400653043870031834986480640517959504625697154452964166054783379767679244903708426950587639704101391528915458871067658978016294029490019861252040538278207352580771559394584627029203267994602580002709081375185994501187582239089048969791493542334226717940943793382035989478636155417568373917803147480028147740675166321251368645691660309229796973439229916693989558435412451602897342241552329840261425957705213581243693570684153505886647966387288701012550463457987560529166445795709096387140535123724848401585739459760394035754099410275262800039292241959940517144043259364108715084671074422334434654130325809548878918227920617957720804252023608950609481339155421194668863803318711719498030862166051911718277582214903359346200223249642609469641461108889617387420296420156795584648784977970534853117820)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11107034358652821862616867554488803430933210638,5836290831360828421351648651840035126263512031872508765714,26284977745201457947663376339015074006942971390002168351273718488893236761,122967302024486634758480929083760584224,173312764309685863129089947638134790784595502160964675811017777173326036136529469460309257731071796044969620910060383986846017109,85177525011676074852301154323604280412814789127226328093304470,128623251075944566616553338651920114556594297775770,760270917382333491929320111612494361689245725648920183665307952810,168163001309466411317407255848999986911,10397647102363246619095309362089103451854060019668115531526,8378052045183993598253142712212497806888919546056155117255010953719060373637632201412231903651593,223678285706797939954558730,10544838505996790878585371873455051089480949450164382476043,122967302024476962319789049447444948884,69180182223309429042922311548097989783576266045823654146738062007890564677890785552088196657988577208,3054503474310448231024490495854443089373114,31403870910570254532868148765402403233472627944776459458741575889889087948981490333368599997370344948092230835616444630509567]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 21832503048096288070269805613799268580012181596590082440599037788676003854783152283100326154667558343297444499751346473764572824253183935441352213142156392476224959833660498246953868148126054236272921114441183000174926637578233302316186333177117485352385830956550435897701752469058645337386988865760995774182837306161843302406336659364808235672152523201856204716392858624598652479598285410365038608207980988050225732187931157016038838502030442704172835244977808950864838740991855638290595186480061983498822965244946647851966161449661048072959790661042108944055075135413011904986799829084934727900894352511798789944679489122059428018521623185646396385821035731970664515531696943215227416871296163234161056706399422480891201638348938616320038687815191808045804536522052937601718814915682445393698294581113623734705236346632226206674961215767941638785842648819487840281026752610387212268588471903910461030882358799483070444350959261158877449570724746401215219787358965327532129974608752799310142187069212509179467957901111877065635401149604471474496614224435563317420341533680166923666841317003295483586580699336639642563700118902794082048762852508805356717474048401224636713094180254989332714178455811194467683184442334654640270721202059594955095852844545859470398543419092789721656010842835209706332383038295101489239006225474077747563804887901331734753519356223860096450526951133534305924010616490263498742145862478161521327003916936816568636125634848561645257875677687332493610967325221618354172953433443909273885472140146363475504344450217590891123475206833736099853658304875555539599417297939014232676784519252436770656779165589548030653440385580371710748141768067404213263833108036318739260746031335246542622258629816196403273119507070292252711372810507458380188779244529565634083794482822204814081540014645720122112191695742143337529540540496730804186759288921346145868452505803987445327954473911882477706324007757334043021663829038948047386639090496524768364087170552664146134662025807575111106470208988641480146000619341160380496884395653844142054350121012697837422480407492932756466751918370706549997523498934490078230591120225843064725770397286871372566407612296838957877908946605530426454263901455924088313106837634353072230100959928896582375491463293414295476365743376764684144567172679336808080303721958108351693298993752691552194946082315274606872906412251399973675011908784358688558721198565248653136407530920517070904315923781715420416289274904535935661006380826585264679111627973816888682992210776519971519594472385804703181634742514845293705248990415645095189668306813739526112541863529279909276651995507805636328733338552103982813624337763134434723095282229347472832798802940283817096245485262197793083443184081476433412558265386076782281490055709753566128796164264075071125286371039025848637814474300)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1022711431479117998282301656723185632975404242602014629329983422678585515836982526155357235236,265862395022569459364706811967602960421,682522370216364659672110782996707103113529658375415897,124842704075031738615794045637704287185092213792215638041803874553969335739595224594819284,150938591281472932502473979183413791944265983136783714289043110536162585457836941175793804531020343517,27499833460935721007818916633374355696076755882439045070462406147464505575,32453905642403350847595833979316478,265862476172013705378482625205320034559,381798641332629686109639016839165990717564486858709808819674556730,11106990825104865483444385115864851153760823632,139584736499511206563735396939718147117142258756026,5031294214637899650934769101244,1022711431479117979284057682867579829869326406816650157614662815079941347516290837237465688510,265862395022568250143234750440870554070,47489730822237565450709589855320293242477733425583309436134607643176479197,68633002366377447858185800643772609087898977731804643695770239987807637662344698185360916087690570229,136260068968178898077894680827923016183,272547583812632585073637664616746469054911377798897323638918675914539145513767726373153273,166738895233053637383034445724290310703162943273667037586138078783969196731819945749340195210351668680064211838966898734191783702431709800959]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 788446411993890883664300205719349716508463790508784278875797083463956749258655402820280744272381354573296051187256208829412920521916876425844287113265419418171080246634058857867900073790732168190304922840193938624037070289546981810157394985468811547210426922818253908072349710036592746390162228166936921179031942248828104459359547816579860163778504166420059112978419417347436157775218585625492906430399305776102236813351752142956691725272548159499922337417614284564524599099980076152460560020779636176509683316700505215550344926368441009133605890005762948547368889367829041705470934124521123901071680871811817250688986751624634868164692871216304923297452495297111876340995082516161732874546936078178423463999232299098198887041874097539412034324000332754128092292163382708628401004206478273878179797627667197560215524480382591774666094321843588373039019526059959160636227078357291759015238205121741252471087967752059300189016753682731874574804999566352575138302861452296979917937347856472723184388192595924778187578777389634561416562612219787290611938828267190169937126034913030362486826131768485723722816376857476523714291946417914449469646753690603950412662388752417104837986288572955005876654306682641153220942326586300312546633136058895632556709662717548702027295999429031085848452836379162923191696169657213358427048133344993136724740707040590799251777941983487929329433528733110591983296295551252001327377555154700384309128108017629328527023597710554996713985911004925569202839241332383448818635016562314946398193896181416031224986889702389983410687929804615349229376359297219773091435793739936515050878365553056856168979402592525126736906690048708261399558293209859890732752493252565125708114156993539612975515379272196767297332521420355342185695823378179740129734680950357968605742579691119027617602177952467866160757154521316394030996379183266065290308708432239756716831081165977620632304589996172360653830288338251863240374603475010021092970740031068342883327910275952500902267974468967738037812444515775991237290544224864859648375914736568774519722224460061767740129638519905491534735981033402177675033490931903419039743814841938203037697686089343957939861655009167636548350081065331786710970548301607368289475585377773766638086892695340252069694806699830664315878234083513432090878546957869817950644470743546212763613149169275646841211964322240235924377313790199074292773311892317810250100470992305196944451539122929876096612007579110291261861355536146352758475461007633705370249331266467447350765543401218406541224169225626861624620916023188703564121540315774886312779358692568547625762953646974317216625134420920966142738902076495847920135963663513384860422264916753700570944054900260912962045837696330405673234789932009294402787279713126557307249975235227552405087455573353422549218035121322557277018700232067749773788)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1034939118681956910093325983159579777180096789490940111597908643037850157541644069215481735989,8478221258750621298255166527577130790218890379208413923061714850605450271693275241282149464255288,8478221256761328352616019958955601797631607018806589275270833583782348081049200707935292950162235,8478221253777206505101165086333056727981066831432126572748255305410786855171915056595216134941587,69453588547611017722637352021374964056657205904041531271889256545642857714597498101505659733580819420,4227206500788462179889985177499214009481060674076211182311810061163623068718950695869799541269385808801443664234637928728945451802144592478531846410990056481631277252979711]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 500871610163900147524112907408215982341691785685451196402891741970174238716705626086996119073720002344861281963303533272380960057157297320794197742743129475049028360275475932994240955764045839158119229372203481418743482227369561905380951155088246619451073876277362408776534327216997060852304498549685644946544295689055420444663440017762119438107444222446787898890740493651184590472176777202627998984259234651452645802866730451673363545316499367025306174574397564030546478828077647527873037683141100839873736079833825986417959487171901827846352615577865739356112408066293570161078830348376036300001224891114273716935116015026780472635279801478169619035138729567061776499308178517405305066752123156696470564067747299715800903357585880084236871132323258554110771681524065872291493945393506935675405242197532273935761133743826931954285690174531718905583002511018921560428736927280387930355661469822568167628231684146872691823019392009357433240657068462514518016501935180579818607535406562772453882130779665788912058972713742455794577304731946500819967784799144970663068006577117307049443112629618452451565610471618803797895028831448112224012856260289626713107168716582186817599910076885188080589873436318817264666766742741989575542867307579570014546565465372358433927722578112989777360731152388198431485895407472328847445402618573318140261602819690812830683888541767044064484891345525768017069537332650406509175074484717320259000225994150507407227494763227498485250146901636758857550402694621870280152904540819692212753712578780219207397734742735533825895781819132622296777186135555481077634873069507296047946554674506121019643484218753936090070733096580621532520264236062556158346989734278281977274745190660389808544403804690840756286465918263403004669319031765120733800266049281868859786436675089242287483317385143448208399782483273675108546967846783923802568326961235189218844897140096776814548207682801718323429438218226624548305375088832190317923696744705528688186613750499605136617740482299723247753282153809541462149504240323086991701921957225314505724450338919288060666135554335086109361052457324939155003544645728065648899853919866066449214707370858046380485395312230157329760550172333707872077029060308920470689087950640082885659363900196737446741230609022836959288767508587521527281519022948010850368535394119650759126838314234147725268429812346205013178741609207019012039363549387486401346810479486919199582388651988297291202336418358427720110888099749665459652131144622187561376418600580981734294288655461733312517268790128097077843562387282685315610499368123557415558828963966454326967149733762690149689039823802079458969984504845037170002306841965595634956014245498838064372957330608683180765920725754788482650185419146447488619612080159982004)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [126335341539639331476407722925142299055771035424239242074576588065652588108408113732889722]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 123 s14 11264 (Replay.Compact.unpack 123 11264 4296669385074441476933191302959910450520276065808425888330083609994655687048368732225354772374482633155798620585882799767968341064234332164372075401700942886235198110663438941857185753399031912813248453850691693907879316197896802827110277021696237649432784134769125341728209060354691685223279557980194745586722693084209784491081256127736771831899257412689599312601504240205964082472083823790314685082146229219937037827946919202009335315759954260586744640507440804248081394360615849627757163384723292614881025209170990287302380362804380898619439730001698709551369399167617143931979955370055593757435933663003687956160098584920310346274151587705864063510449710382158709180)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967247370370985169225795174570340331373099878556550492848136 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11386
  rw [show get s15 11386 = 32566525340634699967247370370985169225795174570340331373099878556550492848136 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967247370370985169225795174570340331373099878556550492848136)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967247370370985169225795174570340331373099878556550492848136 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967247370370985169225795174570340331373099878556550492848136 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=24 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b36,b39,b48,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have b12 : total t p u 12 = false := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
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
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b36 b39 b48 b49 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127
