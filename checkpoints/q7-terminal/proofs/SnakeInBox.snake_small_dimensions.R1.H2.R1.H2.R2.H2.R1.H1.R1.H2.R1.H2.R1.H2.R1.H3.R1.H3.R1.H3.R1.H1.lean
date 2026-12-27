import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4309253)) (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 12645390409731)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 648721082183211673325238550535) (leaf 13745036271623))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 18143619719177)) (.fork (leaf 44535120011273) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463))))) (.fork (.fork (.fork (leaf 4260111) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4342033) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 29139004465157) (leaf 683387635040142859982180859908)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 31339638366229) (leaf 48933971894293))))) (.fork (.fork (.fork (leaf 64327134912533) (leaf 4227349)) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733882083300511727622) (leaf 31339772583959)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325655) (leaf 48930482233367)) (.fork (leaf 48930482233365) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 35737953378329) (leaf 4260121)) (.fork (leaf 4342041) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 51129505521691) (leaf 51129237069845))) (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 18144022437905))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 18143888220177)) (.fork (leaf 35736342732825) (.fork (leaf 35736342700049) (leaf 54428308889603)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 723006552590849304252500951044)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358437) (leaf 30239724199943)) (.fork (leaf 56628540203047) (leaf 34638307647527))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4292907) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95111849811981)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4292909))) (.fork (.fork (leaf 61026049777679) (leaf 61027123585039)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605713)))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 4358451)) (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4227381)) (.fork (leaf 4243765) (leaf 4276533))) (.fork (.fork (leaf 4325685) (leaf 65425170161715)) (.fork (leaf 65424633258023) (.fork (leaf 65424633258007) (leaf 65425170161687)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100613300346903) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 66528439902263) (leaf 4358455))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 66524279136281) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207)))) (.fork (.fork (leaf 34638576148527) (leaf 34638307647519)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 787387293610801321311109300254) (leaf 4260159)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358463) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 802244386511814693860875452420)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 802244386511778662864833232900)) (.fork (leaf 44535388905541) (leaf 51132995575877))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 807196751205625974773244248070)) (.fork (leaf 44535523123271) (leaf 4260167))) (.fork (.fork (leaf 4342087) (leaf 4391239)) (.fork (leaf 40136939708425) (.fork (leaf 57729259986953) (leaf 57729259970569)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 66527500640329) (leaf 4342089))))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4292939)))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132458688525) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 6] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 4227405) (leaf 4342093))) (.fork (.fork (leaf 4391245) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 62129856716879) (leaf 44535523156041)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 62127843434569)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523123217) (leaf 62127843434513)) (.fork (leaf 62127843418185) (leaf 44535388905489))) (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4342099) (leaf 51132995625029))))) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 118203339137047) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 11, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 51133398212635)) (.fork (leaf 67626206978075) (leaf 67626072694811))) (.fork (.fork (leaf 67626072629275) (leaf 68725718605909)) (.fork (leaf 68725718605901) (.fork (leaf 68725718556749) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 861672761804897222335639683100)) (.fork (leaf 4227421) (leaf 4342109))) (.fork (.fork (leaf 4391261) (leaf 866625127531766708720460480542)) (.fork (leaf 866625127531766708720460546078) (.fork (leaf 4260191) (leaf 4391263)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 124802288148579)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4276581)) (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 61029942616163)))) (.fork (.fork (leaf 57731273482311) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 65427854876743) (leaf 886434585716887172541300916262)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260199) (leaf 66528037642343)) (.fork (leaf 66527500755017) (leaf 66528037642341))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 70926621089897) (.fork (leaf 67627415068771) (leaf 61030076801099))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 59930564993069) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 62129856897103)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 62129856700463)) (.fork (leaf 61029808201775) (leaf 906244044492244896076461097006))) (.fork (.fork (leaf 906244044492249402425136169006) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4358511) (leaf 62129856913457))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159669)) (.fork (leaf 68727329415221) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (.fork (leaf 70926889590901) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 66528440279127) (leaf 66528440279095)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)) (.fork (leaf 4211063) (leaf 4358519))) (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4301323)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 137997233135739)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (leaf 68727732002907))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70926889607261))))) (.fork (.fork (.fork (leaf 68727731888189) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 4235779) (leaf 70926889590897)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 46, 30] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926621089857) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 960700713901814876047806603268) (leaf 4473221)))) (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 91818818592899)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4538767) (.fork (leaf 4571535) (leaf 114908697059469)))) (.fork (.fork (leaf 88520417992841) (leaf 114908697059465)) (.fork (leaf 114909770817679) (.fork (leaf 114909770817673) (leaf 88520417943569)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 4571537) (.fork (leaf 117108525670533) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4522389) (leaf 1005262323854377006304043515926)))) (.fork (.fork (leaf 4473239) (leaf 4522391)) (.fork (leaf 102814874558491) (.fork (leaf 102815008776219) (leaf 120407194820635)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 102814740209691) (leaf 120409073868827)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547))))) (.fork (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)))) (.fork (.fork (leaf 88521357615255) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 122606352326811) (leaf 105014032031887)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033818471898054197563752480) (leaf 4424097))) (.fork (.fork (leaf 4456865) (leaf 4489633)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (leaf 4407719))) (.fork (.fork (leaf 4456871) (leaf 4555175)) (.fork (leaf 101716168335497) (.fork (leaf 128105521160359) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4571561)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (leaf 4506027))) (.fork (.fork (leaf 4555179) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (leaf 4489645))) (.fork (.fork (leaf 4555181) (leaf 96218744414351)) (.fork (leaf 131403384938639) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4555187)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 105015777091639) (leaf 101717107859511)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107728439) (leaf 105015642841255)) (.fork (leaf 135801968418983) (leaf 100617327796279))) (.fork (.fork (leaf 105015642742839) (leaf 100616522358839)) (.fork (leaf 135801968320567) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 106115288719529) (.fork (leaf 106115288703145) (leaf 138001260044443)))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 103915996946589) (leaf 140200686117051)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 75, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 140200686117047)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 140200551866543) (leaf 140200551833775)) (.fork (leaf 141304358510783) (.fork (leaf 141300197744801) (leaf 106115557171361))))) (.fork (.fork (.fork (leaf 141300197728417) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4596271) (leaf 124807791796355)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 119311307448517) (.fork (leaf 121510330736837) (leaf 4587973)))) (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 1124119076506712518494186946630) (leaf 119311441666247)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587975) (leaf 128106595147973)) (.fork (leaf 119310502109321) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4538827) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 4587983) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132505178595473)))) (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 133605092925651)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563)) (.fork (leaf 4587987) (leaf 134704470319253))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)) (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737994057491022556762914902) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 1168690358751333830316596068440) (leaf 4587993)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 138003407790235)))) (.fork (.fork (leaf 121510733455565) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (.fork (leaf 140202699612367) (leaf 140202699579599)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 4563499)) (.fork (leaf 127008962797667) (leaf 129207986053219))) (.fork (.fork (leaf 133606166782051) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 128108474425541) (.fork (leaf 134706081079523) (leaf 134705544192197)))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4555237)) (.fork (leaf 4588005) (.fork (leaf 131407277777123) (leaf 131407143526567)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (.fork (leaf 128108608430249) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 132507057873069))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 141304358904047) (leaf 141303419363561)) (.fork (leaf 132507192074449) (.fork (leaf 141303419347177) (leaf 141303419314385)))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4530727)) (.fork (leaf 134706483716275) (leaf 134706483601589))) (.fork (.fork (leaf 134705544077493) (leaf 1238016210762704572061983604852)) (.fork (leaf 4424181) (.fork (leaf 4588021) (leaf 140204310421687))))) (.fork (.fork (.fork (leaf 4497955) (leaf 140204578857083)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))) (.fork (.fork (leaf 141304224768245) (leaf 4465183)) (.fork (leaf 141304358985951) (.fork (leaf 141304358985919) (leaf 1262776220732490710621275799678)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304359002305)) (.fork (leaf 141304358969537) (leaf 141304358904001))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (.fork (leaf 1515577) (leaf 1564735)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1957999) (leaf 1974385)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (.fork (leaf 98418035154991) (leaf 100617058443311))))) (.fork (.fork (.fork (leaf 138000454344751) (leaf 117110135758901)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (leaf 12885426187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 92368640737296)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 22 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 0 47 0 (by decide)),⟨(jointC h 4 1 47 0 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9664225296) (leaf 123154966773776)) (.fork (leaf 15033589856) (leaf 123155503644696))) (.fork (.fork (leaf 12080021539) (leaf 12885426211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 105564391079976))))) (.fork (.fork (.fork (leaf 11274838056) (leaf 123156577386536)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 123156980039726)))) (.fork (.fork (leaf 105565196386356) (leaf 123157382692916)) (.fork (leaf 105565330604086) (.fork (leaf 123157516910646) (leaf 12885450816)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 47 0 (by decide))⟩,⟨(jointC h 8 1 47 0 (by decide)),(jointC h 11 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 0 47 0 (by decide)),⟨(jointC h 16 1 47 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 47 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 47 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 47 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 123158187999296)) (.fork (leaf 131954281152576) (leaf 13422362691))) (.fork (.fork (leaf 13825065027) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 123158724870216) (leaf 123158993305676))))) (.fork (.fork (.fork (leaf 123159127523406) (leaf 123159530176596)) (.fork (leaf 123159664394326) (.fork (leaf 131956428636256) (leaf 2236427)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2727947) (.fork (leaf 3022859) (leaf 3088395)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 47 0 (by decide))⟩,⟨(jointC h 32 1 47 0 (by decide)),⟨(jointC h 35 0 47 0 (by decide)),(jointC h 37 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 47 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩,⟨(jointC h 42 0 47 0 (by decide)),⟨(jointC h 47 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121163) (leaf 3285131)) (.fork (leaf 3481739) (leaf 3530891))) (.fork (.fork (leaf 3793035) (leaf 2465827)) (.fork (leaf 2531363) (.fork (leaf 2727971) (leaf 3022883))))) (.fork (.fork (.fork (leaf 3088419) (leaf 3121187)) (.fork (leaf 3481763) (leaf 3514531))) (.fork (.fork (leaf 3530915) (leaf 3793059)) (.fork (leaf 21543321640) (.fork (leaf 24764547112) (leaf 31072780328)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 38 1 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522692654) (leaf 25301516340)) (.fork (leaf 18859163712) (leaf 20738211904))) (.fork (.fork (leaf 22348824640) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 28522840128))))) (.fork (.fork (.fork (leaf 28925493312) (leaf 2531395)) (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2728003)))) (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3121219) (.fork (leaf 3285059) (leaf 3481795)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 61 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530947) (leaf 3743939)) (.fork (leaf 3776707) (leaf 3793091))) (.fork (.fork (leaf 25301680200) (leaf 17517248608)) (.fork (leaf 17651466336) (.fork (leaf 18322554976) (leaf 18859425888))))) (.fork (.fork (.fork (leaf 20335820896) (leaf 20738474080)) (.fork (leaf 20872691808) (.fork (leaf 21543780448) (leaf 22080651360)))) (.fork (.fork (leaf 22349086816) (leaf 22483304544)) (.fork (leaf 22885957728) (.fork (leaf 24093917280) (leaf 24765005920)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 47 0 1 0 (by decide))⟩,⟨(endpointC h 47 0 2 0 (by decide)),⟨(endpointC h 47 0 7 0 (by decide)),(endpointC h 47 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 22 0 (by decide)),(endpointC h 47 0 25 0 (by decide))⟩,⟨(endpointC h 47 0 26 0 (by decide)),⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 37 0 (by decide)),(endpointC h 47 0 38 0 (by decide))⟩,⟨(endpointC h 47 0 41 0 (by decide)),⟨(endpointC h 47 0 50 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301876832) (leaf 25570312288)) (.fork (leaf 26107183200) (leaf 26912489568))) (.fork (.fork (leaf 27717795936) (leaf 28523102304)) (.fork (leaf 28925755488) (.fork (leaf 29328408672) (leaf 29462626400))))) (.fork (.fork (.fork (leaf 30133715040) (leaf 30670585952)) (.fork (leaf 30939021408) (.fork (leaf 31073239136) (leaf 31475892320)))) (.fork (.fork (leaf 31610110048) (leaf 33354940512)) (.fork (leaf 34294464608) (.fork (leaf 46440415236) (leaf 7291573)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 59 0 (by decide)),(endpointC h 47 0 61 0 (by decide))⟩,⟨(endpointC h 47 0 1 1 (by decide)),(endpointC h 47 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 13 1 (by decide)),(endpointC h 47 0 19 1 (by decide))⟩,⟨(endpointC h 47 0 22 1 (by decide)),⟨(endpointC h 47 0 25 1 (by decide)),(endpointC h 47 0 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 31 1 (by decide)),(endpointC h 47 0 35 1 (by decide))⟩,⟨(endpointC h 47 0 37 1 (by decide)),⟨(endpointC h 47 0 38 1 (by decide)),(endpointC h 47 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 42 1 (by decide)),(endpointC h 47 0 55 1 (by decide))⟩,⟨(endpointC h 47 0 62 1 (by decide)),⟨(missingC h 1 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46574649350) (leaf 7586683)) (.fork (leaf 7586487) (leaf 7881631))) (.fork (.fork (leaf 46843117578) (leaf 8176315)) (.fork (leaf 67116753595) (.fork (leaf 46977351692) (leaf 8471527))))) (.fork (.fork (.fork (leaf 8487913) (leaf 69532967613)) (.fork (leaf 69667201725) (leaf 8766475))) (.fork (.fork (leaf 8782861) (leaf 8799247)) (.fork (leaf 9061423) (.fork (leaf 9077809) (leaf 9094195)))))) :=
  ⟨⟨⟨⟨(missingC h 2 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 2 1 (by decide) (by decide))⟩,⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 3 1 (by decide) (by decide))⟩⟩,⟨⟨(missingC h 4 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide)),⟨(missingC h 5 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 1 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 1 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 1 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47380054034) (leaf 76781609667)) (.fork (leaf 76915843779) (leaf 77050077891))) (.fork (.fork (leaf 9667705) (leaf 9684091)) (.fork (leaf 9700477) (.fork (leaf 47648522262) (leaf 9979039))))) (.fork (.fork (.fork (leaf 81748271815) (leaf 81882505927)) (.fork (leaf 82016740039) (.fork (leaf 10273987) (leaf 10290373)))) (.fork (.fork (leaf 10306759) (leaf 10568935)) (.fork (leaf 10585321) (.fork (leaf 10601707) (leaf 48051224604)))))) :=
  ⟨⟨⟨⟨(missingC h 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 2 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 3 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 3 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide) (by decide)),⟨(missingC h 10 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 3 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 3 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 3 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide)),(missingC h 13 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10863883) (leaf 89131147981)) (.fork (leaf 10896655) (leaf 89265382093))) (.fork (.fork (leaf 11158831) (leaf 11175217)) (.fork (leaf 11191603) (.fork (leaf 48319692832) (leaf 11453779))))) (.fork (.fork (.fork (leaf 11470165) (leaf 11486551)) (.fork (leaf 94232044241) (.fork (leaf 48453926946) (leaf 96379790035)))) (.fork (.fork (leaf 96514024147) (leaf 96648258259)) (.fork (leaf 96782492371) (.fork (leaf 12060061) (leaf 12076447)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 3 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 4 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 4 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 5 (by decide) (by decide)),⟨(missingC h 15 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 3 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide)),⟨(missingC h 16 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 4 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 5 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 6 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12092833) (leaf 12109219)) (.fork (leaf 48722395174) (leaf 12355009))) (.fork (.fork (leaf 12371395) (leaf 101346452183)) (.fork (leaf 12387781) (.fork (leaf 12404167) (leaf 12649957))))) (.fork (.fork (.fork (leaf 12666343) (leaf 12682729)) (.fork (leaf 12699115) (.fork (leaf 48990863402) (leaf 12961291)))) (.fork (.fork (leaf 106178880219) (leaf 106447348443)) (.fork (leaf 106581582555) (.fork (leaf 13256239) (leaf 13289011)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 7 (by decide) (by decide))⟩,⟨(missingC h 18 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 4 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 6 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 4 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 6 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 7 (by decide) (by decide)),⟨(missingC h 20 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 5 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 5 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 7 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 8 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 7 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13305397) (leaf 13551187)) (.fork (leaf 13583959) (leaf 13600345))) (.fork (.fork (leaf 49393565744) (leaf 113561756385)) (.fork (leaf 113830224609) (.fork (leaf 113964458721) (leaf 14157469))))) (.fork (.fork (.fork (leaf 14190241) (leaf 14206627)) (.fork (leaf 14452417) (leaf 14485189))) (.fork (.fork (leaf 14501575) (leaf 14747365)) (.fork (leaf 14780137) (.fork (leaf 14796523) (leaf 15042313)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 8 (by decide) (by decide))⟩⟩,⟨⟨(missingC h 23 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 6 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 8 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 6 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 8 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 6 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 8 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 6 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 15075085) (leaf 15091471)) (.fork (leaf 50064736314) (leaf 125777060587))) (.fork (.fork (leaf 126045528811) (leaf 126179762923)) (.fork (leaf 50198970428) (.fork (leaf 128327508717) (leaf 15681367))))) (.fork (.fork (.fork (leaf 15697753) (leaf 128730211053)) (.fork (leaf 50333204542) (.fork (leaf 15959929) (leaf 130877956847)))) (.fork (.fork (leaf 15992701) (leaf 131012190959)) (.fork (leaf 16009087) (.fork (leaf 16254877) (leaf 16271263)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide))⟩,⟨(missingC h 28 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 7 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 9 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide))⟩,⟨(missingC h 29 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 9 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 10 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide))⟩,⟨(missingC h 30 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 8 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 10 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 10 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 9 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16287649) (leaf 16304035)) (.fork (leaf 50601672770) (leaf 135710384883))) (.fork (.fork (leaf 135844618995) (leaf 135978853107)) (.fork (leaf 136113087219) (.fork (leaf 50735906884) (leaf 16877545))))) (.fork (.fork (.fork (leaf 138260833013) (leaf 138395067125)) (.fork (leaf 138529301237) (.fork (leaf 138663535349) (leaf 50870140998)))) (.fork (.fork (leaf 17172493) (leaf 17188879)) (.fork (leaf 140811281143) (.fork (leaf 17205265) (leaf 17221651)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide) (by decide))⟩,⟨(missingC h 32 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 9 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 10 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 11 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide)),⟨(missingC h 33 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 10 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 10 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 11 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 12 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide)),(missingC h 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 11 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 11 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17467441) (leaf 17483827)) (.fork (leaf 17500213) (leaf 17516599))) (.fork (.fork (leaf 17762389) (leaf 17778775)) (.fork (leaf 17795161) (.fork (leaf 17811547) (leaf 18057337))))) (.fork (.fork (.fork (leaf 18073723) (leaf 18090109)) (.fork (leaf 18106495) (.fork (leaf 18352285) (leaf 18368671)))) (.fork (.fork (leaf 18385057) (leaf 18401443)) (.fork (leaf 18647233) (.fork (leaf 18663619) (leaf 18680005)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 11 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 11 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 10 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 11 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 12 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18696391) (leaf 51675545682)) (.fork (leaf 18958567) (leaf 155308565251))) (.fork (.fork (leaf 18974953) (leaf 155442799363)) (.fork (leaf 18991339) (.fork (leaf 155577033475) (leaf 19253515))))) (.fork (.fork (.fork (leaf 19269901) (leaf 19286287)) (.fork (leaf 19548463) (.fork (leaf 19564849) (leaf 19581235)))) (.fork (.fork (leaf 52078248024) (leaf 19843411)) (.fork (leaf 19859797) (.fork (leaf 162691441417) (leaf 19876183)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide) (by decide)),(missingC h 40 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 11 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 11 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 11 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 11 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 43 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 11 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 12 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 12 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 162825675529) (leaf 52212482138)) (.fork (leaf 165107655435) (leaf 165241889547))) (.fork (.fork (leaf 165376123659) (leaf 20449693)) (.fork (leaf 20466079) (.fork (leaf 20482465) (leaf 52480950366))))) (.fork (.fork (.fork (leaf 20744641) (leaf 20777413)) (.fork (leaf 170208551695) (.fork (leaf 52615184480) (leaf 172490531601)))) (.fork (.fork (leaf 172758999825) (leaf 21350923)) (.fork (leaf 21383695) (.fork (leaf 21645871) (leaf 21678643)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide)),(missingC h 44 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 12 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide)),(missingC h 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide)),⟨(missingC h 47 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 13 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 15 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 15 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53017886822) (leaf 179873407767)) (.fork (leaf 180141875991) (leaf 22252153))) (.fork (.fork (leaf 22284925) (leaf 53286355050)) (.fork (leaf 184840069915) (.fork (leaf 185108538139) (leaf 53420589164))))) (.fork (.fork (.fork (leaf 187390518045) (leaf 22891207)) (.fork (leaf 187658986269) (.fork (leaf 23169769) (leaf 23186155)))) (.fork (.fork (leaf 23202541) (leaf 23464717)) (.fork (leaf 23481103) (.fork (leaf 23497489) (leaf 53823291506)))))) :=
  ⟨⟨⟨⟨(missingC h 50 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 16 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 16 (by decide) (by decide)),(missingC h 52 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 17 (by decide)),(missingC h 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 18 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 18 (by decide) (by decide)),(missingC h 56 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 194773394211) (leaf 23792437)) (.fork (leaf 194907628323) (leaf 24070999))) (.fork (.fork (leaf 24087385) (leaf 24365947)) (.fork (leaf 24382333) (.fork (leaf 24660895) (leaf 24677281))))) (.fork (.fork (.fork (leaf 24955843) (leaf 24972229)) (.fork (leaf 25250791) (.fork (leaf 25267177) (leaf 25545739)))) (.fork (.fork (leaf 25562125) (leaf 54762930304)) (.fork (leaf 25857073) (.fork (leaf 211821126449) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 17 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 17 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),(missingC h 63 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4309253)) (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 12645390409731)))))) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 648721082183211673325238550535) (leaf 13745036271623))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 18143619719177)) (.fork (leaf 44535120011273) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463))))) (.fork (.fork (.fork (leaf 4260111) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4342033) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 29139004465157) (leaf 683387635040142859982180859908)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 31339638366229) (leaf 48933971894293))))) (.fork (.fork (.fork (leaf 64327134912533) (leaf 4227349)) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733882083300511727622) (leaf 31339772583959)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325655) (leaf 48930482233367)) (.fork (leaf 48930482233365) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 35737953378329) (leaf 4260121)) (.fork (leaf 4342041) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 51129505521691) (leaf 51129237069845))) (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 18144022437905))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 18143888220177)) (.fork (leaf 35736342732825) (.fork (leaf 35736342700049) (leaf 54428308889603)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 723006552590849304252500951044))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358437) (leaf 30239724199943)) (.fork (leaf 56628540203047) (leaf 34638307647527))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4292907) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95111849811981)))))) (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4292909))) (.fork (.fork (leaf 61026049777679) (leaf 61027123585039)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605713)))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 4358451)) (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4227381)) (.fork (leaf 4243765) (leaf 4276533))) (.fork (.fork (leaf 4325685) (leaf 65425170161715)) (.fork (leaf 65424633258023) (.fork (leaf 65424633258007) (leaf 65425170161687)))))) (.fork (.fork (.fork (.fork (leaf 100613300346903) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 66528439902263) (leaf 4358455))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 66524279136281) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207)))) (.fork (.fork (leaf 34638576148527) (leaf 34638307647519)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 787387293610801321311109300254) (leaf 4260159)))))) (.fork (.fork (.fork (.fork (leaf 4358463) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 802244386511814693860875452420)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 802244386511778662864833232900)) (.fork (leaf 44535388905541) (leaf 51132995575877))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 807196751205625974773244248070)) (.fork (leaf 44535523123271) (leaf 4260167))) (.fork (.fork (leaf 4342087) (leaf 4391239)) (.fork (leaf 40136939708425) (.fork (leaf 57729259986953) (leaf 57729259970569)))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 66527500640329) (leaf 4342089))))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4292939)))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132458688525) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))))))) (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 4227405) (leaf 4342093))) (.fork (.fork (leaf 4391245) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 62129856716879) (leaf 44535523156041)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 62127843434569)))))) (.fork (.fork (.fork (.fork (leaf 44535523123217) (leaf 62127843434513)) (.fork (leaf 62127843418185) (leaf 44535388905489))) (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4342099) (leaf 51132995625029))))) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 118203339137047) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 51133398212635)) (.fork (leaf 67626206978075) (leaf 67626072694811))) (.fork (.fork (leaf 67626072629275) (leaf 68725718605909)) (.fork (leaf 68725718605901) (.fork (leaf 68725718556749) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 861672761804897222335639683100)) (.fork (leaf 4227421) (leaf 4342109))) (.fork (.fork (leaf 4391261) (leaf 866625127531766708720460480542)) (.fork (leaf 866625127531766708720460546078) (.fork (leaf 4260191) (leaf 4391263)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 124802288148579)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4276581)) (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 61029942616163)))) (.fork (.fork (leaf 57731273482311) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 65427854876743) (leaf 886434585716887172541300916262))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260199) (leaf 66528037642343)) (.fork (leaf 66527500755017) (leaf 66528037642341))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 70926621089897) (.fork (leaf 67627415068771) (leaf 61030076801099))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 59930564993069) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 62129856897103)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 62129856700463)) (.fork (leaf 61029808201775) (leaf 906244044492244896076461097006))) (.fork (.fork (leaf 906244044492249402425136169006) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4358511) (leaf 62129856913457))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159669)) (.fork (leaf 68727329415221) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (.fork (leaf 70926889590901) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 66528440279127) (leaf 66528440279095)))))) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)) (.fork (leaf 4211063) (leaf 4358519))) (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4301323)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 137997233135739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (leaf 68727732002907))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70926889607261))))) (.fork (.fork (.fork (leaf 68727731888189) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 4235779) (leaf 70926889590897)))))) (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926621089857) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 960700713901814876047806603268) (leaf 4473221)))) (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 91818818592899))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4538767) (.fork (leaf 4571535) (leaf 114908697059469)))) (.fork (.fork (leaf 88520417992841) (leaf 114908697059465)) (.fork (leaf 114909770817679) (.fork (leaf 114909770817673) (leaf 88520417943569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 4571537) (.fork (leaf 117108525670533) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4522389) (leaf 1005262323854377006304043515926)))) (.fork (.fork (leaf 4473239) (leaf 4522391)) (.fork (leaf 102814874558491) (.fork (leaf 102815008776219) (leaf 120407194820635)))))) (.fork (.fork (.fork (.fork (leaf 102814740209691) (leaf 120409073868827)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547))))) (.fork (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)))) (.fork (.fork (leaf 88521357615255) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 122606352326811) (leaf 105014032031887)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033818471898054197563752480) (leaf 4424097))) (.fork (.fork (leaf 4456865) (leaf 4489633)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (leaf 4407719))) (.fork (.fork (leaf 4456871) (leaf 4555175)) (.fork (leaf 101716168335497) (.fork (leaf 128105521160359) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4571561))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (leaf 4506027))) (.fork (.fork (leaf 4555179) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))))) (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (leaf 4489645))) (.fork (.fork (leaf 4555181) (leaf 96218744414351)) (.fork (leaf 131403384938639) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4555187)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 105015777091639) (leaf 101717107859511)))))) (.fork (.fork (.fork (.fork (leaf 101717107728439) (leaf 105015642841255)) (.fork (leaf 135801968418983) (leaf 100617327796279))) (.fork (.fork (leaf 105015642742839) (leaf 100616522358839)) (.fork (leaf 135801968320567) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 106115288719529) (.fork (leaf 106115288703145) (leaf 138001260044443)))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 103915996946589) (leaf 140200686117051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 140200686117047)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 140200551866543) (leaf 140200551833775)) (.fork (leaf 141304358510783) (.fork (leaf 141300197744801) (leaf 106115557171361))))) (.fork (.fork (.fork (leaf 141300197728417) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4596271) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 119311307448517) (.fork (leaf 121510330736837) (leaf 4587973)))) (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 1124119076506712518494186946630) (leaf 119311441666247)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587975) (leaf 128106595147973)) (.fork (leaf 119310502109321) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4538827) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))))) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 4587983) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132505178595473)))) (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 133605092925651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563)) (.fork (leaf 4587987) (leaf 134704470319253))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)) (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737994057491022556762914902) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 1168690358751333830316596068440) (leaf 4587993)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 138003407790235)))) (.fork (.fork (leaf 121510733455565) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (.fork (leaf 140202699612367) (leaf 140202699579599)))))) (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 4563499)) (.fork (leaf 127008962797667) (leaf 129207986053219))) (.fork (.fork (leaf 133606166782051) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 128108474425541) (.fork (leaf 134706081079523) (leaf 134705544192197)))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4555237)) (.fork (leaf 4588005) (.fork (leaf 131407277777123) (leaf 131407143526567))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (.fork (leaf 128108608430249) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 132507057873069))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 141304358904047) (leaf 141303419363561)) (.fork (leaf 132507192074449) (.fork (leaf 141303419347177) (leaf 141303419314385)))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4530727)) (.fork (leaf 134706483716275) (leaf 134706483601589))) (.fork (.fork (leaf 134705544077493) (leaf 1238016210762704572061983604852)) (.fork (leaf 4424181) (.fork (leaf 4588021) (leaf 140204310421687))))) (.fork (.fork (.fork (leaf 4497955) (leaf 140204578857083)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))) (.fork (.fork (leaf 141304224768245) (leaf 4465183)) (.fork (leaf 141304358985951) (.fork (leaf 141304358985919) (leaf 1262776220732490710621275799678)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304359002305)) (.fork (leaf 141304358969537) (leaf 141304358904001))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (.fork (leaf 1515577) (leaf 1564735)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1957999) (leaf 1974385)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (.fork (leaf 98418035154991) (leaf 100617058443311))))) (.fork (.fork (.fork (leaf 138000454344751) (leaf 117110135758901)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (leaf 12885426187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 92368640737296))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664225296) (leaf 123154966773776)) (.fork (leaf 15033589856) (leaf 123155503644696))) (.fork (.fork (leaf 12080021539) (leaf 12885426211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 105564391079976))))) (.fork (.fork (.fork (leaf 11274838056) (leaf 123156577386536)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 123156980039726)))) (.fork (.fork (leaf 105565196386356) (leaf 123157382692916)) (.fork (leaf 105565330604086) (.fork (leaf 123157516910646) (leaf 12885450816)))))) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 123158187999296)) (.fork (leaf 131954281152576) (leaf 13422362691))) (.fork (.fork (leaf 13825065027) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 123158724870216) (leaf 123158993305676))))) (.fork (.fork (.fork (leaf 123159127523406) (leaf 123159530176596)) (.fork (leaf 123159664394326) (.fork (leaf 131956428636256) (leaf 2236427)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2727947) (.fork (leaf 3022859) (leaf 3088395)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3121163) (leaf 3285131)) (.fork (leaf 3481739) (leaf 3530891))) (.fork (.fork (leaf 3793035) (leaf 2465827)) (.fork (leaf 2531363) (.fork (leaf 2727971) (leaf 3022883))))) (.fork (.fork (.fork (leaf 3088419) (leaf 3121187)) (.fork (leaf 3481763) (leaf 3514531))) (.fork (.fork (leaf 3530915) (leaf 3793059)) (.fork (leaf 21543321640) (.fork (leaf 24764547112) (leaf 31072780328)))))) (.fork (.fork (.fork (.fork (leaf 28522692654) (leaf 25301516340)) (.fork (leaf 18859163712) (leaf 20738211904))) (.fork (.fork (leaf 22348824640) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 28522840128))))) (.fork (.fork (.fork (leaf 28925493312) (leaf 2531395)) (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2728003)))) (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3121219) (.fork (leaf 3285059) (leaf 3481795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3530947) (leaf 3743939)) (.fork (leaf 3776707) (leaf 3793091))) (.fork (.fork (leaf 25301680200) (leaf 17517248608)) (.fork (leaf 17651466336) (.fork (leaf 18322554976) (leaf 18859425888))))) (.fork (.fork (.fork (leaf 20335820896) (leaf 20738474080)) (.fork (leaf 20872691808) (.fork (leaf 21543780448) (leaf 22080651360)))) (.fork (.fork (leaf 22349086816) (leaf 22483304544)) (.fork (leaf 22885957728) (.fork (leaf 24093917280) (leaf 24765005920)))))) (.fork (.fork (.fork (.fork (leaf 25301876832) (leaf 25570312288)) (.fork (leaf 26107183200) (leaf 26912489568))) (.fork (.fork (leaf 27717795936) (leaf 28523102304)) (.fork (leaf 28925755488) (.fork (leaf 29328408672) (leaf 29462626400))))) (.fork (.fork (.fork (leaf 30133715040) (leaf 30670585952)) (.fork (leaf 30939021408) (.fork (leaf 31073239136) (leaf 31475892320)))) (.fork (.fork (leaf 31610110048) (leaf 33354940512)) (.fork (leaf 34294464608) (.fork (leaf 46440415236) (leaf 7291573)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46574649350) (leaf 7586683)) (.fork (leaf 7586487) (leaf 7881631))) (.fork (.fork (leaf 46843117578) (leaf 8176315)) (.fork (leaf 67116753595) (.fork (leaf 46977351692) (leaf 8471527))))) (.fork (.fork (.fork (leaf 8487913) (leaf 69532967613)) (.fork (leaf 69667201725) (leaf 8766475))) (.fork (.fork (leaf 8782861) (leaf 8799247)) (.fork (leaf 9061423) (.fork (leaf 9077809) (leaf 9094195)))))) (.fork (.fork (.fork (.fork (leaf 47380054034) (leaf 76781609667)) (.fork (leaf 76915843779) (leaf 77050077891))) (.fork (.fork (leaf 9667705) (leaf 9684091)) (.fork (leaf 9700477) (.fork (leaf 47648522262) (leaf 9979039))))) (.fork (.fork (.fork (leaf 81748271815) (leaf 81882505927)) (.fork (leaf 82016740039) (.fork (leaf 10273987) (leaf 10290373)))) (.fork (.fork (leaf 10306759) (leaf 10568935)) (.fork (leaf 10585321) (.fork (leaf 10601707) (leaf 48051224604))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10863883) (leaf 89131147981)) (.fork (leaf 10896655) (leaf 89265382093))) (.fork (.fork (leaf 11158831) (leaf 11175217)) (.fork (leaf 11191603) (.fork (leaf 48319692832) (leaf 11453779))))) (.fork (.fork (.fork (leaf 11470165) (leaf 11486551)) (.fork (leaf 94232044241) (.fork (leaf 48453926946) (leaf 96379790035)))) (.fork (.fork (leaf 96514024147) (leaf 96648258259)) (.fork (leaf 96782492371) (.fork (leaf 12060061) (leaf 12076447)))))) (.fork (.fork (.fork (.fork (leaf 12092833) (leaf 12109219)) (.fork (leaf 48722395174) (leaf 12355009))) (.fork (.fork (leaf 12371395) (leaf 101346452183)) (.fork (leaf 12387781) (.fork (leaf 12404167) (leaf 12649957))))) (.fork (.fork (.fork (leaf 12666343) (leaf 12682729)) (.fork (leaf 12699115) (.fork (leaf 48990863402) (leaf 12961291)))) (.fork (.fork (leaf 106178880219) (leaf 106447348443)) (.fork (leaf 106581582555) (.fork (leaf 13256239) (leaf 13289011))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13305397) (leaf 13551187)) (.fork (leaf 13583959) (leaf 13600345))) (.fork (.fork (leaf 49393565744) (leaf 113561756385)) (.fork (leaf 113830224609) (.fork (leaf 113964458721) (leaf 14157469))))) (.fork (.fork (.fork (leaf 14190241) (leaf 14206627)) (.fork (leaf 14452417) (leaf 14485189))) (.fork (.fork (leaf 14501575) (leaf 14747365)) (.fork (leaf 14780137) (.fork (leaf 14796523) (leaf 15042313)))))) (.fork (.fork (.fork (.fork (leaf 15075085) (leaf 15091471)) (.fork (leaf 50064736314) (leaf 125777060587))) (.fork (.fork (leaf 126045528811) (leaf 126179762923)) (.fork (leaf 50198970428) (.fork (leaf 128327508717) (leaf 15681367))))) (.fork (.fork (.fork (leaf 15697753) (leaf 128730211053)) (.fork (leaf 50333204542) (.fork (leaf 15959929) (leaf 130877956847)))) (.fork (.fork (leaf 15992701) (leaf 131012190959)) (.fork (leaf 16009087) (.fork (leaf 16254877) (leaf 16271263))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16287649) (leaf 16304035)) (.fork (leaf 50601672770) (leaf 135710384883))) (.fork (.fork (leaf 135844618995) (leaf 135978853107)) (.fork (leaf 136113087219) (.fork (leaf 50735906884) (leaf 16877545))))) (.fork (.fork (.fork (leaf 138260833013) (leaf 138395067125)) (.fork (leaf 138529301237) (.fork (leaf 138663535349) (leaf 50870140998)))) (.fork (.fork (leaf 17172493) (leaf 17188879)) (.fork (leaf 140811281143) (.fork (leaf 17205265) (leaf 17221651)))))) (.fork (.fork (.fork (.fork (leaf 17467441) (leaf 17483827)) (.fork (leaf 17500213) (leaf 17516599))) (.fork (.fork (leaf 17762389) (leaf 17778775)) (.fork (leaf 17795161) (.fork (leaf 17811547) (leaf 18057337))))) (.fork (.fork (.fork (leaf 18073723) (leaf 18090109)) (.fork (leaf 18106495) (.fork (leaf 18352285) (leaf 18368671)))) (.fork (.fork (leaf 18385057) (leaf 18401443)) (.fork (leaf 18647233) (.fork (leaf 18663619) (leaf 18680005)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18696391) (leaf 51675545682)) (.fork (leaf 18958567) (leaf 155308565251))) (.fork (.fork (leaf 18974953) (leaf 155442799363)) (.fork (leaf 18991339) (.fork (leaf 155577033475) (leaf 19253515))))) (.fork (.fork (.fork (leaf 19269901) (leaf 19286287)) (.fork (leaf 19548463) (.fork (leaf 19564849) (leaf 19581235)))) (.fork (.fork (leaf 52078248024) (leaf 19843411)) (.fork (leaf 19859797) (.fork (leaf 162691441417) (leaf 19876183)))))) (.fork (.fork (.fork (.fork (leaf 162825675529) (leaf 52212482138)) (.fork (leaf 165107655435) (leaf 165241889547))) (.fork (.fork (leaf 165376123659) (leaf 20449693)) (.fork (leaf 20466079) (.fork (leaf 20482465) (leaf 52480950366))))) (.fork (.fork (.fork (leaf 20744641) (leaf 20777413)) (.fork (leaf 170208551695) (.fork (leaf 52615184480) (leaf 172490531601)))) (.fork (.fork (leaf 172758999825) (leaf 21350923)) (.fork (leaf 21383695) (.fork (leaf 21645871) (leaf 21678643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53017886822) (leaf 179873407767)) (.fork (leaf 180141875991) (leaf 22252153))) (.fork (.fork (leaf 22284925) (leaf 53286355050)) (.fork (leaf 184840069915) (.fork (leaf 185108538139) (leaf 53420589164))))) (.fork (.fork (.fork (leaf 187390518045) (leaf 22891207)) (.fork (leaf 187658986269) (.fork (leaf 23169769) (leaf 23186155)))) (.fork (.fork (leaf 23202541) (leaf 23464717)) (.fork (leaf 23481103) (.fork (leaf 23497489) (leaf 53823291506)))))) (.fork (.fork (.fork (.fork (leaf 194773394211) (leaf 23792437)) (.fork (leaf 194907628323) (leaf 24070999))) (.fork (.fork (leaf 24087385) (leaf 24365947)) (.fork (leaf 24382333) (.fork (leaf 24660895) (leaf 24677281))))) (.fork (.fork (.fork (leaf 24955843) (leaf 24972229)) (.fork (leaf 25250791) (.fork (leaf 25267177) (leaf 25545739)))) (.fork (.fork (leaf 25562125) (leaf 54762930304)) (.fork (leaf 25857073) (.fork (leaf 211821126449) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348555,29856974738307892275596510602104845,186104251986542214890497141950568992786,186104251986539797038821883895200616467,204715715923834479875035254791665913881,26611551468874179003327384360587290,22717804197570936019325552790081565,2795589178279578608743152335584827031729545696354209435681,43567507215594198805125342282715171,42512821916204311943080085215842341,180786690887057399296261375476134842409,4536095224758256227553485590570,32886730854116157514563312765433374896712696565806,4496476306026850073976747790383,29856974738307891843248747082846259,25151990491887668129870123727786037,2177945403340812686520137377560824216293430,22068687851214777970012097658523706,2308629783299049774904388932634775343337533,36348613619248819020206102291976257,204715716399240931661029344854877540419,13738239170499473369203402596375472641592135748,43567269502090665129625028923592774,252573765581478272060221599536183152712,3169205089899514502266808701001,281811994949073091083036218040371122250,34400878286054996355003299541553229,145237708878,3644650234838908657026756776017,281815159004971260743622292214492958803,3644650234838908665822849798228,24989711405599679413259709092335702,29856974738307892383682901658996823,139865002075,140938743901,281811264772426257750606996552715341922,3644632100508856551023087980645,307072357253233727294579514814862135399,285803329829589708031888176537700601961,3288099320137791868688260272234,3288099321908733349556975439979,3723878398533872701730916634734,3268289863133344097525284802671,28337441763843861024881,2341300881777161219535163002824500014649468,212692057929625910616795628322530791550,2206991148294064896001969964121238533673771585601999573120,3169281252668872079474821173379,25962752021863400093065534578921606,25962752094399687139706233443356807,3624840776063483376198047174792,265862476112590165051119559366939250826,265862232723678548598829126245079847052,25962722379003041012121119165550735,34401264525765547754731697400451218,26936109646286007343011323707789460,43162096766047774152942870219264149,2896553964591018391556215411051490582794390,186104251986539797038821883895201075351,2341300877964058310528334680080217579884696,220668398865760987745790957904384790682,43242750948432238402841872903016604,180786690857339584946068513693184037021,285803329997958015855437189731939979423,3208861485626584720714412200098,3149471794041146863022618120355,12718657954673922213,288462110676436516700630591587648868518,309729758609033860721114281497066016938,18956929362893216476696925889365427341841862827,265862476172014914599720371986606067885,285803329829594543882776625237187825838,297767842154862020708585894520412967089,48615614190648504690464456039131215491203322889913208616784051,312389269503778111859021455581239775413,265862395022569459364472591800288678071,329669314667782341886507307093751009466,2341300877963929563555027474510490168103099,22717804197572706780649241734025404,724429103592760930813319088307002816201993649027813568,2341300878207387803441047987334787848638660,297767761025218770251015761027040022729,670546459621762834774945103569035456607885044357271755,180786691213871151963536491380830638284,2341300881777161219535163002771723456516301,149533593806,36348603640774365979220955191316688,34887794776707811614253449079099602,244597423605431251003163465779297947860,25962752089563983807211123655053526,1481023850744702943302068360190755915174103,41657524977320113908159717963498964063937754140892,122047429718497046194311240301905140033911867412705,42594189297145527381072347183255779,281815565128544398711162796566763540709,35374632025900666463176820036079847,32778592564366796839973015209906408,4912455596463820795857493037289,244587769029903480873579303445681705196,329669314529129430118844100839923421422,29856974723800339286011030179057903,212692057454238801643915383324452229361,370208171786582749821717556676824928498,329669314529127012267078770800868200691,44542568424457712653901311507501301,200727545010123037155373195676716568822,2753282619418823563321563877623,40242836263157024156124961383420153,40242836246231324181125711494942971,212692057454248473050364196373801210109,41945152189828673927506035142103294,38133366589275718217158620500136192,10544766670265815057580245487241964792448763014180277588226,32940851804928530762835295915217155,220668399459952862018772224714126823685,2733473160643470340087429075206,204715715923870748239973569215937515784,4555904682500627811459051950345,30830976061325863755319075577106700,2693952182760441666778899550479,40242687689799242288995239051301138,4912454387537965143628763894037,34400779250852148744550678072135959,364891259803443086330102328435703550234,30830530399284353119650679734309148,3941850149484205748954369036573,291121621541477460303176515840265359647,3704068939758483449699226030368,29856974723799453788243500499112225,1383005856507937219655295756560047774142849795557298468,24502874146735860711267074377716005,688507583993719196092824549114836814794138591949951273,220668398984582678007402633110841856300,297767842768886324675532517439380132142,29856945022911245589494672979956015,1481023850745307100354381416260042962178352,1101580559825538042718301262144090851154053824177017139,40242836263157024156072184019194166,26936099741556029352577140663914810,265862475865002157194043504385235358012,180786690877146625427060612515202601278,25962752089563983933327306921513280,670542075116785507851741543563235924889360527438319940,180786690887057403723516010550748516677,289791419692923541869961864077247123783,30506011845625926320801136804270408,362232804049586759298633897336118448458,281815158995077412869076046160164294987,34401264537855543892709526683783502,434379264343,3571630134366554,6779657420542301,2115496342393182,2115495805456735,2515960458219876,297460470117,297997406566,2599543206154599,2603941789536616,355985363308,2920630129693037,366725271918,3004212877627759,375316255088,375853191537,25979768909565825394,3237337797071219,3241736380453236,406458569077,415049552246,3400085382336887,415586488696,3558424720544121,3646396388184442,3721181969551739,3809153637192060,473575625085,484314354046,484851290495,492905337216,4134648807788929,34447569756932641154,524047651203,4297396392989060,532638634373,4367773727166854,4460143978320263,4530521312432521,572371931533,572908867982,583647596944,591701643665,592238580114,592775516563,611031355796,611568292245,612105228694,612642165143,630898004376,631434940826,631971877276,650227716510,650764652960,651301589410,5731324913029542,5740122079793575,759762751918,798422176177,827416744370,42837340469862738669863241236419001,42999599746691952033254819246707130,43162591934802553608735312398389691,5189572799381311270169442849212,43486615319706200879726026239840702,370872785784475207758169460206965100993,365555873801335544266554231965843722690,364226646043264133107989607926538965443,366885102034833964853797222047099654596,370872786022188712472508643227940688325,368214330030618880726701029107379999174,45110396607160740651623352146137543,44623618776673100561448618115273160,45110475893359959425771834543509961,45434994447018386152554990564086218,6225499801588171,52284005576271794636,6067168516379085,50950777357238407630,38447258659316765135,42338843729609691600,42374876924675166673,42410910119740641746,49617549139278893523,49689615529409843668,138793423317,41944676733798531495709248820711894,41944914447302065171209562179834327,139867361752,42269195287456958222492404841288153,42269433000960491897992718200410586,145237447131,359574347820303422838487100194582172124,359574348058016927552826283215557759453,362232803811873254584294714315142861278,2273827090665951,18665034552262857185,152889137202164522095075,1255007116998648201488962020,21944055306442707429,23277204359028085222,23313237554093560295,37834694342666752488,37870727537732227561,304038102576089905893866,304333286510066277683691,43672071948643078636,43708105143708553709,44969266971537117678,45005300166602592751,45041333361668067824,385213035967223484584433,48284320920782442994,48356387310913393139,140940317172,42593713841115384949275560861864437,142010913270,142014452215,42918232394773811676058716882440696,42918707850803954107855503203832313,143085310458,143086883323,143085048316,143084655101,143085179390,143086752255]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 168924505853926613327879648050130558427997848082376966609958466487296306508811700517719364683108507717916697646763917275822506098665813556787942941298305160417868059508536847365547761257892341026855785695415439946336657605731800502689755499347834909447344717427345458969523147397388684328727198189654255558564052343579268920052598818957704881585881532931858125380734347958870398166869029302312774834440844420783386574081887797878679308725145483616385804648597504184683835201602655187612150036563127651189810950043396732258272719975442518971927086780365443652870614346531466716260476490180415332174636033660098262419536445255606385831176877482357127311965538178743987451208935260462866848112007708443077587846018725808207012200602971897148173827395328337560881732470995313653643776209578339320880096792487103090549151566445902612184080952922684808484445402458168362345396492274856662743690841583249238748783578973906719404132483900221379299736923657457013187221004337431797441361163725565219936886856886583668823202615635437628739925734448095415442585584461397979733040529756751905347548769922129859406150728485968232131649213982637699893296654168266583031618850898449429172109580274298222336911468358355767783887067713882742470466355173610806092685867498876849648888021863519278440297458316140811483362934972002958185997362251797781759615990058945648626703843348023219474204853452670214404719663782869971475805994480412179923043438694915555600498611977191516403715372878221067934074410875095545153579851397486400562019809135077510266975892671467817885298201493877349106184523707517131576892060883906905014601513327167133475696068659956003446201890958616732617210576366970425777471738507904845581357390821734398640505646545500409844250192843439018451836200799006029383681140577518449669098294341202756577687856999797256929874886927856637408106836321719991688476444987414190086832581794780459844377218724037744451613758070287915016026915645881164063128232295363192995243618370717593586127438058385617127127808671589356439130899424434804523909770189998649386622262144756300398367141706048474469137155354196682479456859618112928416953721236057945493234963142133602023524684530170800875845964475885467496796621821401000825393432582358010410645987196598737921110396154836952679249493728999204494659633107035585792607183889014713109245481740996685705129667859621089585718605452216937534831840682709435197051177002872591319666470535712902244734262797592469855411630432099134925937712680278130346884877731445484430059633905237341887125500968384659000726507083429023087839727217733825625595411929662528076744588967661385545659121293378586811803524151199861746690739859434146946460731455917793942403176130483174891608056204050053404731411807922842516490301743600598385940913456372978308478652574979217491677263444088014738858529502249850244905671130230851490334055118637627839920885646085238917908179211774574592025382104107574039953531370647412921554930639836195029118507100948793558694393814573690371098137726539383223873469920423565794489914540401952650946239910512536274544593022418688042122115030228726662799908777251440732141488487615010029910274404353445630895076815001491528504225882540704614119444954528102825935918085607455416090285439784270090701908012104239733162358867224830183402239268201419246490905934412323087374896647549987732072702250421198956216161978849208081573404524137729093554291850030208618081029709980474317930223915289533340212759089487020385556164153844202955375509602322531339831448208651350247304075642893908196184489071712626433949253081050571138162601103922558339802615712019244434148361594839452232752657901849218652374730959680435926483237605678913298981677789668902952749497499792920632331898992507311158337070703222325443936943472267629365054472239395929337603317697193309164441368555627165652270212600318866143930528089279516351919168261270329709225404633831395125232439241706171380210862254010625244849805093491541904092374256679983628765193581255635879316268279411943118537876721549292988463781700140140811617839188036840999058710831453388897478697841347537492994954912848621663414097765212462720030750558015518547662328867055824429652410508685416294971467923177593595516811954397778165058089124215369135687678)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [143086817792,143086948865,143087014402,143087211011,143087538692,43242988661935772078342186262139397,144160363014,147384996359,147384406537,367549715795012918075909942556264239626,370208172024296254536056739697800516110,150605435407,150606221840,150605369874,372866627778152581567525170797385617939,372866628015866086281864353818361205268,168843247157654109884949,174452390421551515243030,174747574355527887032855,23925801871817445912,24610511742898672153,27853499301476110874,36501545289544438299,36537499319772713500,37114030440820314653,2490680126233275344200208926,2493098273020409781902447135,46951013536911856160,47023079927042806305,3155665180537417222398612002,42918886068220688735045050043634211,43243404621879115461828206064210468,148884245591001468287138688395452256805,148884407850280715647325247606230323750,42513000181990477314493308056506919,8762595218031459531729811590746664,43163225779453746131677400647471657,43487744333112172858460556668047914,42595318310551499359806877611463211,42189689927937241304551167257416236,152879393723018591555741020881230697005,44542112777886345611356556604084782,45515668438861625791706024665813552,148889438561396113901364264429764612657,44461220852975272587126889360790066,148891385910417061623326733896392774195,43812342201985809133755960339599924,45110416416619516040888584421904951,45110495702818734796936891365200441,25943819126769259067,26520271082979660348,26556304278045135421,1743472768396169768967606846,29258793910103511615,29150615160069886528,29871279061379387969,30592101293974098498,30483922543940473411,31204586445249974852,33835088852551537221,33871042882779812422,35204271100739326536,2311737263841194171824935497,35168317071047987786,35780802222323864139,25963197756440607443559670334100044,40242836246231619887554211526120013,2363081610905133198663474913614994398057038,26286993318058866233089087030530639,2537306182768653730646776735326635909780049,30830976061325863755319075576123986,3644646609242095408873055228499,26936753373896771997313700248064596,3169281252668908119266956415574,3169281252668872081673844429399,4437010451524426632295009489497,4437086614293820249297304687194,3723878398533908730527935631963,3723878398533872701730916667996,3723878398533908756916214698589,4952064843050818288247934423646,3723869935610413541557664485983,3763492480381300689683561189984,3466384448821147227396076671585,3466384448821147227393929187938,3644650234838872628229737812579,3624840776211147409582806471268,4516285764802221305012859179622,4516285765982939033117443494503,4516285765982939033116906623592,4912455596463784758257938600553,3941811461496542637806823084650,3941850147122770305940413682283,3307908780684068547398021354092,3307889435804919377075756274285,3307908778618033211142551573102,4674761435005335321266384278127,2733473164185317259833700913776,3723878398533908756920509665905,3248480404358026903089242706546,3248480404358026903088705835635,216680227991626146631373964474400739956,3347527697054273456135469601397,3446541139975180761164048896631,4516285765982812925730270483065,4516285765982939033117445460602,4575714142308998702820923478651,3288099321908733349558586053246,3288099321908679299764377227903,4555904681762703998716461060737,4555904683533645479585176228482,215350837716757361802056450171237143171,4575714142308998702820921643652,4575714142308998702819847901829,4912455596463820795851050586759,4912437462133768681051288769160,4120135273887592216790255014538,4437086614293820240499064181387,4437086614293820249295157203597,3169281252668908119269104423566,3644650234838908665829293298319,3644650234838908665829292249744,3307908780684086572791647113873,4555904683533591429792578015891,4555904683533645479586786841236,3248480404358026903089244672662,3248461060364195340917863092887,3248480403177309174984658391704,3248480404357900795702069695129,40242836263157023597555461481075357,36348603640773628055414814773613214,4437085405367964597072870511263,25962722379003041012127721604518560,25962722369331634563314672255537825,40242836246231324739633639013782178,34401264525766285732600836907078307,26936278003712760627722096963097252,40242836263157024156124960578114213,37484418610013882726389100929553062,244597423605431251003163463579737821863,36348613619248818930118715507741352,670542075116785507851741662411524325383940063627776681,1287202962678927056298359362745851655836206944544625322,168823957093254055133703095283208956804547094123179,265862475865004575045682733644121641645,111692885465375303766727925126100767132178077462998491875381934,26611551472501989533895802172478127,999812544253998590460794385441513639343217746919920310,26936753373896771997313703469290170,1484762177390098038750675224282599693199971829325140667,12163153856342387330883731875086823016473211476660699271869,2896563935180329289225474785376220488995518,181245115373247317113187939999496747845973966066370,2341300877963929563555027906908830953804483,10544838505996790911257131476999841078901215098407174279877,281815158995077412869040008558193939144,30506011845625926320801142173078217,6253333172773007740477246332549391412392475647319926117069,6253333172773007740477246332549391412392475647319926117071,2373932095302306522208932002361829561602769,383588022315160233320788166719694150510939317313006466506337471548607748641494,372202987712335879953086845153663128280,285803330275256584802972368094839116505,163707095676245912167820605346989001079831575925472,252563705030931376126233574522846286562,2945633057912150058926022740840524278665956,157130338340923956260304210153492876997173915685606,37321812696675042520708286523020010,36997244631460116396829827500610283,2983765290098008846070644128708255267427053,30830530399283615249872336041448175,37321812696675042628810070742700785,372203474579307724337596985681841820403,244591987919657472651178308204752179956,29856974733472188510733840984478458,36348613544293942248382821322199804,163707095806914341065460975316924850280854010991360,1341079759840499971006083916684386130050996685400183553,36348613544294680244246560344675074,19983809010724697684683687476414479662195315461,2874788520043643710325391624171279861748486,36348613544294975356125141701792520,30506011845625926573037897893188361,157122042436485520159703673733862617460938336801546,25962752094399687247816819930993421,297767842768886324380384625457659941646,25962752094407951443202838046872335,329669314667782341296265610299314705168,3054523415326850358769313120722261384368917,1677031144686099795064038543006562897466135,2177945402286097666897901109471936172790553,25962752094399687139712835882324762,2341280274929994897358997897899396608463643,3644650234838800511252675728158,82950209735965688486403332673114287395184848147234,84046335936733300304299871718119728368425121092387,83315585216083793892631019438254736819134812656421,13634720672396285235902949762227739489604444759074491667241,24443005238538229879584701428998630005852345131,8141604095638547892120304075643675190909192072249525736241,3054523414758695301859209272796758523515699,26286993318060046824709804441834293,204715715834672574343773432228915319606,265862475865002155865607695309296112439,204715715923870747649659740058528387896,174443973988401363246565036099699655027577094983116954663274222393,3288099320875715681430851162938,43486476661956663344217073532375867,32453885830526723783090145503744829,34238985495089327422093531833013055,3010967271792815178535897323045492192449345,369546073282943220349425811689477051204,25962752021863400093087530986476360,32453905642403350847595833979310921,265862476172013705378482625205320029002,751327671079381300143742187551609514912241527158018891,281815159173344405303593612030386639692,36997412994933269703086823031706445,36348613619248819020208301852234574,36348613619248819020188510105637711,269408099156990343750078204944663368059641247310123856,5268825141150053860269454463825,1664363191222860677536315822541486235847066231515845458,4575714142308980684023291908948,41378651200962255605622576806564693,37321971167507623768772758745551702,168821191800840131848027118312841203506587338117977,268522230287298844784932952103011226458,2918332036073958453217871385927123748328284,16414829489969283978913743081716961676645405534,5051104882929818692104062997343,45191318289781158529746954191278947,5934523216631852927391449112236980532571990112793424565093,19179936804909312769443233098106911814829118311,4516285765835455165716335203177,36997412993724048717539406822773610,30506011840789484884347094132560747,30830530399284353209722672281719660,10544766676478624438165159962418319496776630366195948196717,25962752021863252519134941309997935,134470283546630348015702813886870229444198434116467,29856974723799896564157659196330869,40242836246231619437187652528804727,107672989922924603427946649144337168615704443799778809363174266,180786690877146625427060645501893612411,3049099504547007381474554782094345973371772,329669314529129430118501833881687593853,4912455596463820727671933408128,22068687851214777970012093631697793,34319877384939780754012693474677635,40242836263157024156074383580238724,19358364556534851163451186493126744621425595269,40242836246231324307301269463536518,3248480404358008888690196353928,88431287059663199562113333663126607758584455467913,200727545039799746109219751006428500875,5493116601971718406396048616201727003842744303270954537870,44866938387828230500183356050051983,19148842992262549350840910433325969,446096283949101959950209941,353583896776798888393265819896591225751,8438462950027488275032746026439577,11683460271360928952060639893885852,11240795298959860601965833106436535297797788573,138253991962742876746046859520825103263,2337505251030925999026462626722,44999611164438374099007414796159526145790207688803851952984995,2814898825899734948486219871193763530478500,26449272401930184010181749831209893,289791500535351403996074101564446774183,180786690877151461277913056608269046697,3644641772358171363418626855853,285803329829580036330057194135986017199,158196306419287889152658631197619295153,36347989618887069809970807240135603,30505982130228099601562316544185271,29856945013239396436858044321010618,903467175374981831570101040739771287947108300339138152281222157244,204715715923878005484186006542571312061,3644650234838908665820970750911,36348613619255902660002401454822336,993845963730354090201080174089524756296421469681980353,265862394982954168886535065768265520066,19960109706956611872146776495166404,51227305387275074444470381417167050890393332684871873168675782,30506011845625926572996116450415560,281815159094115033863545688613008446410,180786690857339584946068513695331816395,29856945013238510993142506262533068,30506011845625926320801133582128078,29856974738307892383735677410907088,329669314667782341296247521126498341842,22068687852419423748623281525494740,34400957516636542958292661924271061,904032306555553959085484315401121974477038676600951767,186110093954374476067059418622939370457,877110177376670898285247358559454381036661677212651087379134780382,186110093954344251740454968437212713951,91719219157009589476279920526799323927938349994978,36348613544293647100473243922863076,506871651979483375287031698385612400192832294471422217160996688870,329669314529129430118826156826532680679,186110093954344251740617076033028625384,350223293471761720132748217600978828229702639801177067,148890818171323721788039230280485049326,30830530399283615249872344632398831,181245382982185712364823453995543567656016969896947,3723869935610413561348873786357,5068976845076299764772685868068965216164729130832751268091694597280763,1287202962679106736687261877917840783126101621098419196,1524613889674235707941645959358078140027902,2896563934774671193632864981704993882051583]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3036272442885001813114132013629583052092636158686553648298313473386180165920489110001988396547013356415501831728236906668687999668356392756541133667364189921366736710312176574668622017651032245410258632215511798939230668593380604418150609665677234977296593156854485802767690204275436238759452905517521722296959327813580068727164681003665472215287078186786198398389135475303220316562178444702928057817179327849995057466757735649209373594095584643038937517979383793463786956522272012099991932767115542836739714526985025179341169958770036558891905263519608613964100422235928126669412451159435496245558327125540558576358983220900398934048773762840782887563848690675056620915554723554802182190607533527643108457949870932408602995504408187875779660287656944047786733078407758277486784145365947677226429545218099904361043447808650673805253049392355687024499269800766048892409747259772640220360707000046200605726758498500841794667089813153506444717971761552518466766892492292238683716576749059884851404908936928071047260147533601784912810203824711929911591962344361362465076564072670416495532111972102200219126557503017568910947364027352734655420093481648374528731946407608012525234115948068312633581427743187800345820170635321255208137038564065126265649851888853414323330210530536557715128638342530444788678667901919471253697784729457910813473656041114956704751953073171689478850588128653842386427374406286263431147258028190335050308398434017970672931167016925953355014094189562524254616695944301574521829402806337938086739975759426150735085020253935006730897447810812617110772433694822691674218022289764575166799025051168884232780108018963189821855148557336776997218071081487961164347099197203329229399130860900492055052606056361032154439235239111206689001741143241917103359507561605388615085075023381069712364843522285844605323793564720509093762141665169634298269821173282773282630248107820164895720891545876229820683265205712134503238016297874326172944469891709879108431527773771392469523684209985806430722690764777474030554389775632253163552663248066705403255783983198723265359516277641330289044577321482082361910833344452622307153959149922210213618771722724223072000816982507837767492320547814917169823959282489670228994864851097787104460060534982326291483141728877317317340479721528702198775871866183987036272885751288403189877343566061298653870685499475782032977982494821844464922611541381317120600348785656196051918969195046410067362775216110443375088785516709539380172414091441014858321375674520401649120324712332768587586265744097752451677382287558795860064717653746649923562041030946656492457790049911485952781146775546257939484661843031059220888604387842004506430049118821070190085848417775525644450749835296677749605825297973025227365379807861086053926462166601706685069023432474242455506017245320729652722564876502867013454092297189455624024458873995568720332102929320762005881637310024781129060925877714827201783132337137405359345900100832375374608703008298277746049059530984472350353474000836786774300192428119079769251864068309465763491660357488089176260038497471528048124544453246625069809732038200789367453508605579948842166200600023562393388675878286611367512129399150155704227587351823832745376813752912760114379479671494807815453146315812039074326330275034363741631653596289781177398453531200619062004410204881356554675180308306984150682855222109560755391745224150289668653376181769544790596705009565866124154914952793165870444618152917302183816944933326032282595442075572386028497133665825181395895545615417138590176476551047476829830529573544836475801169636941777689255562062804834882779337349611073437305153326157045155175101064728299591592240467345812255366760411041757581605171963816738402517131948549160715494812956911591485371634495148817651578486252938443799905476563936302666805813861037091621831712493558938798747450892747420092662595134328383088454104591626070417234726294948112743317196032480687442199811874327174576396588663100667284330229274969266817858279358407918070285476078509114166379139330483957921233907361518266136505179793052718292008053741980995703928720347261493394422360048507244766392140578228411540540249748142526121887547498974375302014252565269671564667916850717186590261111867373153929540357708402373288876311346)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [353584464694173729691511836379152716800,13437591449503556565483319656229026247838472075310411944964,3763488853013491957046961411077,11240925983341441521007394059237973753093755911,353584464743682867896637870471059149832,30506011845625926320798934558872585,3644650234838872628229469377550,4437085412451604391172205089811,40242836263157024156127160138372117,206045106139284562441307294615890334743,4152127990820226573958276153550868164364326363594021326639509989856281,252563705030939839788697532302248219674,25962752089563983933305310782460955,1287211732447319390403899406894977692659990164380324897,25962682755250377395114879172908068,269408099157033899893044085076450046244453651451057190,186110093954344251740436954038166361129,46824574939076183663740485800015439483499382264242672931436060921012950069,186110093954344251740022600882215719990,265199160119574395862316798914677707831,309729758638751676104342863199052239930,289786957275600183955413381805773591612,26936099727048771907200412662764608,4437086614293820233901189403714,354245183993957794326849152608494523460,180789044280397931634582743388680098886,180789044448835153395172324861439906887,158197361441327522497527573615180420173,249905248999747460172139049569671025742,200727545099191854217987136265122157648,22717804256813466701143979221193817,22124680539817591831485038769703506774580434010,25962752079892577412450068075025499,36997412994933269685059215350305890,348267877318712142683245419468543038564,20852535692034681337991861233947754,2308629782568744379888528384419723834823789,29856974723800044570455812831876207,30505942510100884899502292956058737,6253333172773007740477246332549391412392475647319926117498,354245183993957793293813470082250151039,521080087233504968323372166,1524613889673988110262087160462089009173642,180789044280474099126541025832138445963,1524613889674235707941794055723826545366157,3723874771756449886640411513999,204715715834672573900997489475398571153,36347989616469661018706706166715538,29857420400348812579478538015904915,29858074087093430806254038289912981,9220415131473279904743260844288931987710562971142018700439,163139021555349899654324294575313336589479386895879809798498284977178342506707772288111776,22068687851210498055109441380160674,30506011845625926320768148233295011,3723874771756359746468746925227,5877966123618708124673483716254079953046857996860332274122132233688236,281815159173355286373839906644562285741,26449272401929003310474641363014830,36348603698803543262561294213354671,2700778631646068291820592621434194481288368,2700778631646068291820592459300206359778483,36348613544294975410161736666748087,81853280653904480938933308399844278000969246053560,4152292573015927810351363673174936782379969359608226122896638178759865,2559076943497597164603430332321970980066494,180786690877146625427060645504041391295,2901971893439053865579837921443282954589377,87588030190709730441036470410892123674275260757351861969360070,329669314529129429971270148265547830473,281812643986184034713948628240204829898,4912455596463658604682418623696,2177923469780758495919401224712934495098067,2896650335486922270927977336381814061733076,3644646608061341673967591003349,4282249478101933452294198662470003727112934614,265865153450081387399248813215248291034,48615614190648504690464440086691375309288132347248421555410139,281815158995077412426246040418568639708,265862475835275876673440246468148991198,372204529363633854591404245344308794591,3723874771756197643273661879522,2341300881452504015382672551962631566988515,5620277838513471104152997434859958932336874724,281815159173344404860799685675424421094,285803573386873259675482277098955412711,351586728002387962581041538487933834473,10397647096151864660438307345725550454873405282600262046955,30505982130228837633523022038734060,30505942510100884917547477791118573,3005522755869429198575167643293204398216431,22068687892318255800852101250422001,305741587843836534728106678668784702708,265862476172035466043487901105787507959,54455112777958980424952,1426203646406363384273394832634,32291636405231357677767748917236987,203386325559850936588295129537867519228,36835133924360283479665662222243069,3169277632975053047279622984959,3644646608061449760358647895298,4437010451524300507314308257027,3169277634155644652601455580420,3644650234838854558846250685704,186110093954344251740454968436675843337,186110093954344251740454946446443287818,186110093954344247017656118012570506507,186110093954344251740400925241684268300,29856974723800044120025480812860686,3723874771756197649870732563727,36348613619248818930112118437975312,32453915507237153225034192329905425,5199488416333533050810229986578,5308427139790646515001352918292,5149973232908904978650550703382,5506652307472990087516710376727,36348613544293942230364024766207259,5437269626206829298261298418972,36348613619248818894087720539559199,281815159094115033715935707226313069856,2693952182761000181303219721505,34400957528725801118401359754040612,3723869935315211555790528484645,18174980293139174060225129935279398,265862475855098636879760462186579236135,18173989825034336628310232526918952,19983776343617473274591194992452153018038883625,22124647872710854139793449264175849685822739754,18174207753266171803208948991071531,18175218006642707717691251696342316,19983776327666737325172204517606521071232881966,84046469904548003627170330893769131603056846181679,180786690887050145741343654714395563312,30505982130228099313362727255840051,265862476172011286936547585587996529972,204715715923878000761675388690687989045,22124647882680307497095562130999490004940756278,180786690877146625427060645501893743927,16414829489969284127477428128339126327112668472,724429103592755484300714002958611064868642031043351865,670546460201625782030767653344937378398759303548769594,16414992826172372935346372078371774988754130235,1484759992229295328476936901707767183290829680346142013,163706025371154781616953599482190788302644208735550,110281812581261150078302673478691377250719528080663440887387456,32886730854124797821054468377034102546341315056961,32887310717063413337113088666322112093838343509314,1287202963437332084736957993318950218541094544068842819,593311274310,513826532315817193275135303,55635704398676391728456,27422946905149825990960749471700297,26773830569670458164952863059580234,8762981469831269181649889574098251,42512980422099431470921939364713804,44866938387828230500183354170774861,3644641772358171295239509677390,45110396607160740651623356712457551,43161958108293513674419926818985296,1236054446338977105458410921030451597415761,3169281252668782003083959244115,82950209708729805635667359383420450167846698227028,11374599749544358819664389464107718462175352149,1604372926958157698836743419768482128931013011853153622,75533641056363281082699982346131849601021746179743911618024792,32359653933026875158228102464853364191388323321077787468685331554806018691322968380762,8141592122286250270573137435448665654352448260348659733852,40242836246231619833440647257560414,26611551472500956498200064340235622,30506011840789337598651277476894056,1524613889674235707941793479216888310568299,26611551490636024402067829469484396,43242770778445114142980012639425901,1524613889674235707939580086100829036352880,22554891214652225171886366141912433,180786690887057399443330880924664698226,3723878398533908756912188167540,30506011845625926572969730588185974,25962682755250377395092883033855351,270830230279067553111610746,289786876145961771415217476801295684987,270830820466905869969659260,270824916499872821079840125,82955769214,1524613889674235707941793839555442477602179,270830230279190698413921668,291384182857970230688617861,270832001382820944923727238,291386101589495107333526919,305893211424870657430001032,291384182857833891246773641,270830230170981162054718859,2504627111924215629338986356504317352383884,305741587843851042723385769756939654541,270831706018720993224562062,284130627904244862528394639,270824916427797634855867792,286549217719415873223398801,286550103163131411281876370,270829049507276462326420883,276877072878457502283732372,276877073094630284397516181,2515536751024247826002906874826300089308566,2700651025758472930222730769668385024644503,305741587843842580242756553743773603225,1383005856507937222979258181950836295823292587688990106,2504627111924215622084398421148414569256347,2177956038138304911425754660693707634251164,303082807333721508659821354806889813405,2177956038625102553789726595411356749927838,329669314529129428937621914597735142815,2700651025758472930227453190256022849459616,156867322149180224468718531580864632225,83315719085894516436856251636156852621605954033058,372202663164065615954142628666107368867,20518019641741527532937165034170133555009951140,148890817854400189037205927419797968293,22123733203013410323672015362567655752212059558,2504634423002829849533663681995719112529319,305741587843851042575811817167263241640,307070978098915205513754278258968761769,2504635087616827741990714690168318031435178,329669233399474085975264757214284748203,877098927044758602652360096384347518313577540215329467707533923756,2482849040035676900461047124018121180321197,42918341380648032265797240302507438,24989711416489013764852949767591345,2052702877929124645903210152585007542146484,281815159004974887521045105129060308406,1481004571746467187767210688394810408146359,2700641054682354479420796176989162899379640,3288119873500074831258585699770,1484768762577245729468855177945892156120859510794786236,3054523416300277276397621354951847396644286,4516285765540217175348414256576,1595471651057511637145781069908116348316134054427727297,112696927473948617383690435793263758400947315014889089289950658,30506011840789780320482649636115907,66696020751470984332238641286424865389959195665997090630243780,329668097554835392978500526735466337733,30830530399284353119635293014463942,2700650360008570968277619800596605751924168,1287202231928277182200142455520274339261030427176408523,2700651024622568860735556252500135892096461,4516285765835365080527230211535,30343732754501496582094242084230608,30343732759337937730315707165119953,29856974723799896546138862640338386,4437085405367838472092169278932,29856974723800044570458016686970325,353584464634741726735062828236680893913,40242826342711010006213884897695194,329669233399483758415451884721966323163,29856905399157844138796057965860316,25962752021863252519119547878774238,2069001871613459173593639282693170227156447,33752148195119669453769498103223776,25962722369331634455210688206869985,2700651024622608484495303995781598515959266,138253991913213185178547718289151759844,36348603698803543136440712900679142,148881324755664744537275540893635679722,93180721300727184573834513605215371800935943640557,26611551472500808888218682208196079,137756521141291145023864305472297025341199946454517,4679299417081672771572735477105481552795713286362552009395137949667588828168909804551648891952680712468174335]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 938945155794510043027923733442980896731329791036838843784543700725251186617810950147264256057506714426072692568072098523108371638900491152901356607968764099982055728487260329893931354752635401239981948046372751969340650619584895240788488617216649382349418418209318109283559215520498692987433886231138930694216792494722788923216010062338500426019074608218314712949204537159116690528453130195650517106434632067102253747881803161137183511519884148682430360721394638711813126411320593391387477905791413235779766155053230005084194229655092027030996523080939796936649565839194564279103355603391404155002549502971530492584993178788705612722207163291824818488257260581871594584647104390511616702062262775405749495795221783849854048388499636717343485640155392514903666673681567942391943175923095652239223802236567713082352502853270822496791955920205448256333910887597233113330725316635297646641839036041960835333155619373725497233801027465034467909187030197741440160022339412011978360000522075727390786777773276633713077376422928423221218139142253764121258923655900070537627221286207650034746130404979723044155355073185798607968801219104103824085836683680732189577549277519766466780421178928709603040774946109490434693586844167001302284568176230146951207464116668699228919173443341657033765356794469513234729871092048129913288517245060470688920552251457679284058206225389561734426364634824990986681730483438657463787563311468540278480042028043924970402471978945825063647781522467107078262603212052155190952479464065745949725833994865747934983655378762037756789374869567069678135692677981520225350461981454669341255939506377343134836209906339671763797673790002178084116739918352487611581785956519975767328443867750288366868772182657848913352275722162659228347063878249431431255175168252951176678836922485608163246840835774979777335083011957686260719907274442949148162832149968037455611136386702362007180430698319393488260539155641601122614156593204488918019016531837099031935199848586314699528357201962338999200923506903342610031245449819364575893647038703423045896130173335911603401240447243062512039541332388381201743998500905996117692896771159303708706598471409812267652719948200715574405656346263610686685228944729080360690641334446964595343374419104446324593331919231268191018543346151326801869237614033742103467931044483371280336302496154447653824248405166131496124996223277649536579293487241801056708789509991851005107151420158544162461954900724362831440981513248296508804099997127267388211268170755665583052161615376035098866985291090128377404686441363888840273791386689934944935923148872153865825904726362207706432274520147742851509690582199522783456594447865508394981878597423101343088248916334917720570810173369706686851016610952941033270212873542870453178816383798792668657751368877244857000771876155117898655853601881977437751743977334521813737797189021695639323900173279522339899135883363780433462399620214451165842866813977298946800740427927874827191185324411034179323873703787903004691610790514374802227494120172615626020942093887107128463544389212956435777090234276821373937463175867412136331512407120550856216842898121063025960100960173754192970855195152708794578613985082554269109208422217131340010765031204475218941454935085239864374578767151623794877998584378866569041953708201988452459823225019747567937381871298114371882890910949254592938225277163601563580542911914799358564699164713662639928143008401475443176161784332113685336423382990786771999830153199851965240459062758663803348039093830411038186129745636928102707064097852592509750801879045621530335192829164522487461904970955524031960279229347464383753454813905767602954218693694085810865808485925472686284099820616131319957838708836923742765190623395228211018822518350538507029562841831784008633641451453925149408998992686036218451682874166843411827312379105091243747682284828667714327207970830614742566975122929946547612024159462944547105112162552664867762806137735241601750051616864182417572366285986825569699986624125322504169906112492091272295396850375738295766831307622305026328886909057047154613628205634471602397908040)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [148891386108538248549245806503316067847,19148813305883960231054804305450504,19148813320391955510145892460402185,19148813311929474880929879294350858,148891386108530993961310450600532940300,1334059093354242724304223333640969507968525,156202464722758443226571297905076213262,19148813320391807936193302783989263,156867078720650900277579470503995119120,33752148236223147374716684792763921,24799713715872336089708253605927190480959182355,269415041646639487052476478322663701749358368716330518,2754226250093198481194817049,9318614553301164793293493489486415025405642279822629377565,2373971310124390039708249346681830655825441,1219717570792855066153983905526932722587170,30506011845625926320794541882054180,1137485272824870849272222034401873831250934867679417897,1285061091135908147625021780649221359539754,2700651025758472930227453496500797510653483,29856945022911246256150563133101613,30506011845625926320794537049233105,30506011840787713978833449515783890,670542806447570533165108679861530763854347549266450138,8511596054197592572662488429978326590521456972039400059894424916890754639516381209924916922652530,2357306247030429951114795390837,2357312293725581489278889858936,29856945022911246148009197032609658,618771587533727998629478255379512355399726853650041933939283597183,81852120786451837362833292759770090425633390991234,3423971200848486235842645469862148049149215090106247733538923483414272441193994121,13069553010992042246355860416995210182237063697913593567117,85174582620243458441429075155166274538586016615959746625673103,13756374469804382995368191662066570677414319737653953828759,1524613889674235707941645941293100216620952,112692219656637505498056220113717717765187482864195575429207966,27199261838648171492754694773036363309932275347462115431480821655757918824463888291801,81852700785527994260055773107671950584579651704810,4697656369089490277635246938534429632343191231195502150827899685911323888954699522270537365417218594029279218,1057284199977320860801974238943355203985079638159425517905654126127485586663142191200938748783588524234751]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 67862810765324482306019117082906414347977981230975977685996336093436620575815505968178054308082383903356680244179702132925433039222146435585300999941314374873084792411490277537333348821209855084932454701696219728876470341845912281843461508521269136575008634898298578975395085909600356524490797675079219436444396945705592084815156600288015984018507900775433570508385310431949976438183199280894462882556050491181581634052962659452228099519713652640750350619727638928565738594282715423026082435882974813636057623691165102993246967509701974511470888208358294593928236135377692991464698603154912691730983199945592796032055475915738794564369828566385196037434714451881808672401586886931175208330056260682600044656745814622900702911484892159123688313354814407523427362447425404404088025463477719023881836935313938950413834497254716580700874060175177413794289671491766126722646571661200422435226862541699623398683534210871476092607260734846621236628090235814144692566526360179079192374289901285709207712853325789957435605027208456612623267216553782211958023776687408231462762239262889331214059992215186287165309164191705837254411021892872525929566272090231411912151812289363517628845467850258485176551466143242058276447074917432068760570947567147438204932548024490422754745704888751741682337412600267217427263354273089104772186763343013689493427785162600661788468815700572836858878559248672519554387658579237536034769769471098292070325944826573221800159598682428912713328499913876793813107660811757463242576794137274449171274909911457071888908012052410691373006931653164190518553608465249139839863919052637726708203735735714476439853630421051783886897603290875144843856916392676799428881098732358893304294933024124274580728454396384710526843121146283444607134763041543550772689854652894400822152920137198198184844056547428310899617543954972315345722930531565058545346417210816620320078368950131700307841195369407122260000196346073632358481757002115476135501615673225932831165438652705314433619915304694013300758208878038846072443104377016722741677860976377017601701569719606271327672782813008536212691951921389935020985368051640327337104065664308957749897488443278019615491299830789089207714167014123217257039404868187613779193150539194770647518960057844027087906251481163560832107477559633691939093559713761862528172112848242605450560066583985808459229146304363284339529971543416959168749263117933893423216911616854111161236051482331945261606183585795297906996149318718805283723350919659860365457123884369148268358086221258861230342857060401664638282627570485656000352040297724557806350220765747414140025137707270079537078894161617615012105758063051433087491621268755610964778971885315208250639832388447164961978755315885933570426756235898596346919850177146853884201198409970778272127067560960832559597566749683648674764383968731750256015022794073037475757985716735502404086781275351161235671489690605103968483198984898355166543698482300)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [571198347103350497129747866776219241881494095612683273831989196255855598781355546227039025024841126353299,8511596051213470799245523528950788664276372111128342355533899701600165151191141546012978689710563,3733735970368301969457898133989,281812644075325389539402783025867790823,353589089083546430226425327349546457576,9318614553301164793296816965124058506607927759888647559662,20690276417624500421783597714774511,287046040176290734725050904487615363290453633237907394983745486266898071203273994664470545241477824695539790321735067799028013567]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10135564189605168516036258024443943788959646344118923995986331016055496728438494979543959616838609987733370092650375273389848380700371044513758196145803393664026714106164510983122010943444722107404640562260560651792263698002315548850109874303867801795534288868535770558981324039461271002132772541315434146937428997985871781886874500033234935915116870178517986942416714975809023919954304861060008577222153416169675159120393551558972610894965111667183058239004375435083547152018008906512024338908213528410050830659295566982883461397768806748283001643781762715302201880515278575954446540830767954782612455769002032364947438671618842449953944237129748214540947590632269529278947222091421400026165122413770687332252762287926076077445463934156727763108921610934505803681837765322857672902114100890126496473952883159963951170825258118867779083147073777595728586336196366513070793642766513477936318096063760804500497405627323920474001716923579015509839471380134028767900739477816451869082505169739789911707508472768679965365965382939916857621130260452550807466136078131613520204156998798682862406012328385591964527654966524786893134970212872132866840721002785551227240899425162016304198816198974558835348752055426666154497184870002445846914510691080433569871076845146172277392925629602343803365052095068919713217906198406443280754917624219501278808379855914608406029787685719563325876519543256758172943192700096767309052812967995209253893711190763700038891422561547184982806608239341110247186080132674132720596779979745936489167140618493192518666102138753303112371299764583416933873588087091970684951801777272179009011528057120491430880018711251502711676726954734722597175054658898064626474005104426906611883807899093720483222608346628478281868788567892636070976422245996672785510338712808139180772511052632152358705603066773321642105689036552499589485259790221981554305089600115435908573611328250941385043651538586942155118544337214613277689040081299017888241518164187312523816232107688479710449950655370542599295304803789240865697220482987073803331664683945736649080395740117497305739966278001257821315199457825257460786586422205214142856435545161396244558269190389355720046352578110274186512552087061250927163783016627343573277063378701427842904011021949533729027097008135705561143973060492145649988704148530033522563522656080709655352500660206323448691059819369275905188384359466140741940815927043754795368823978147978333096792506286128858494338836316332960472723355313887711761628715028888790693690206349154913701932400373278933422704658493973266628992063102133181438215875371001679239331519526343626194020679373684759599832582404424649391408259625211987730070362974487581147296753531076391065877249437712606256389230210148294485549196350628261669737719032171090715085556)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [618771587533727998629478255379512111931570144852072122957185981066,5713813919154481234515015087826665279197426611544361048785,36348603698803543172465110799096555,1039013189845394384673525740520347446988970036690871222277123556164118312771422191964194446147,45600675622578395650890,2308629783948037367038113050142697527188299,281815159173334733749390673818695244621,3723878398533656491556548156238,37970849813664483375029323817425744,30506011845625926482924128467393361,163707095507465858256234090525961858784857899146069,36347989616469513300632329734069079,5493041764317940516301483431773613490670390305855201909618,40242826342711010456573848172534721,8511596051213470940066797880686796316784250739866852198157831246420773886195643885345842237905885,8511596051213470940066797880605911538661870035573571347933830463425303758264488698504828596362229,49477514900067129918212838967856001123692355706002107874583267911028743167]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 29328964720780985313303197930121726238660874893453222591269528787153812065201294838968342305208321910936059963745705509162238556379519418509937618048014525523495928188084147761277580979475293372958884376498964335555871578103103592890696632766277799407043109291537599932723316729787286808166002896287714930604900496472676018191855187656672530940462046467878352119479491313572193171491107212022792760864127548150429493913744938256853859856314759128980377007585413372442698953243062702488953110393156524469765143330050424266118454878510031398779275451676703781909008152449589973769255658172334225553384800629214204735504592368270618682168017561889840504378719049388175864174491668314032462229105883689158420284958687220293126370641728529270793992512054173175805207656369510068327605593563495236693875975511963140237358199286227106924193119927891006723224887995574545461560105199173586375741112349321646464043344784638492127563295383931918722618289619462019661463274894198712808423048285140070279625741743090301964370542629912742530935965970831716109909421198660147711753396273342709287035367086166114454643493579813044564321785486553145187347659095705048883832946188390521778431079069268030751943459344581161173750214694112714462043437256485159453061176157194531798340814961087045298110669042791284330583233488181916765791847509372580911334871585677755597280369135962001419882300548221872672403161219852556638156684783980791316509651072352702395709472019724116777578744508668257229490502355037773615985159148324079347901513097134593215315639782407652890879889214592154301006561058496651448819817035859076816341365476115079074843420063770898467922368865704364474070387783742693369244302490358451344965046807484223551230682897612031597816701528433341754496724080573517211703068359371946327892080330614212603923874540684080465315619360812130642385265828341777286416022735078276876438009204301684419672709522504486363496484282648876340472357862925089650300966050616201799893210532883555777627802876161211472387226510650178903012705023979271821207659085302397414024095689525911641666089101435632702441949751389987919698096330826178227680509491951140392444118786264618360146572732766054001339026892183193477229033401954302132791569066555500722104722965034285033417259415568168298977044308961457726972624789982920688419916533566394141625808606205730241400836680150811867877552608979311175826751298224390048819828059894796790234538858103850634714582898998341120766033838162145268920549003973863862955599169977421809941634538007392865581358238354271168248966176782420370715141126271356222120159951380424249347075614475058891013748560044453237646696907886197561036840300126161627239615558761337620141459195940521592520199323484991520414774797850163040739753650535719562503032086062750823042276253125245)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [22068687843956943137421666868927531,126832664776049119222842497622112725462520756431991116000625434099646633983781069209574723,350923493178663382704348382329758358853,3773350051625434138254670110025,29856945022911246148011396324302154,281815158995067740428888890052562918738,25962722379003040868005932969008469,329669314667782341296679943664056048982,285804709538530755002259443099572313431,2308629781919687463113195265973909365988696,115709615449,329669233399474086861068769518625889627,249904843351555391124128105038241078620,25962722379003040958084526076075357,148889113616948763062030858734615403871,20690276427294726314896958157102433,25111423198109535113332885581654124277511383157483258131881321,156867078601794142607333275491098828139,126832664776049117014121906969129409644630878412820853432228740138587692896886695932304749,460617562613519507898080624,138253748573827632040485981406441774449,4912455596463820780448492330354,250574081778457597195904783995239505267,3169277632975053034082530237812,3169281252668854067275066940790,329669314529122175382704226822686907767,329669233399483760776022531033681763704,329668097495404599538653389506646252921,3723874771756449818464516480379,30830530399284352705286530546441596,2069001871613459173593639282677774916885885,3723874771756359772862395686270,281815159173333524528423154010167713151,18173989838337981510897889685249408,19983776307063703390506008487597511636887543169,3950102401005944562113540713388077229694555707294619847758002292650320268844178819,270821817014423909278981508,2060145019191591904061881326981,2060145019929749903983484870022,19914431342205798297647008615150553782895432970688452533028983666012388735985180056967,2896565264570584359434665211514711220231560,13044985212682235194463332020877268883933858756115729292683,204715715834671364975213941032007900556,270827720116706471119429005,350926333013140101358080030046031256974,26611719850481367213785215750380943,285804709508811731431063030512051756432,2439292895284697101690518865515776998579602,1388512247185871606754916307906942121450902,21294430418506025786934206514259845263562551551954648928951703,341258444614200913996833975057638725687079334980984217,2874788522477691342063081152862347763981722,8762912169371864912962428359253404,3763488853012987520906568310174,18175138702312110334446562901925280,19473014850163799940082901797346722,2218620691017965287422908210597,30830500683885788242392149883526566,36997403091412955420031421109247400,18824324424095979590810715439766955,30830500683886525986080696978283948,43243335325048703648575686997056941,30505942510100884899464909291298222,1069699889406013868998261841330,156202464653433801026590002510725258678,84046469904548003627170330894507073423599266176439,14604573000963122890918333606108606,20690444824624295878380084156308927,289788985546274739647263435732494720449,30506011845625926320794541882088898,289791501119667565757524818067067641284,107067740117768384112836925828167421669137883327051190103023045,137394892148245466316869732586806952464659808132551,1287202963437326636231403270948787185835954454936427976,285804709479109633116561196507926568393,204710522983212065327464236343005191626,532823310091858198616235805439673579205259035723013579,3831672420585703273945420019742591548696688969573855614466540440085778290398535121,10750178875345519557570272006581873516374924760,11196291815866810011968004041531986138970037721,212694653870077632917961017862528736731,1252389994361083297980709390106840874982877,25962722369331634527283676212895198,2482854357677856487952837096413209169370592,546329209269126762632302446688593689638892361587204096438724304356,7185372117009398029274453119819309335642628121213823821926423788101094,27098339224645602340964829340573162,180786690857339587454879779502661606892,3307908780684068553995091123693,2177945404801116462586411520497713007828463,204715715923878002532706965746575613426,269851458015685084951995870735004048883,27423036036831769076487460338376181,285804709439495551859429021114890132983,389015334651550712100548041345311041233418116653183153793800367658477548936698,27098388747080072859314760584732155,22068687851214777970012095779479037,2983765287907498764597741837626058719895038,5493116597221481213257741063984317156468531207613872872959]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1506113439459513692784596609892495480077096141334302223774396074779537956002162574634542292340262909659066688860373849733319836204414570932649811631346220547282580224621814385533127467531922842723114203358851840434443389996365420741094202681052301293759623118320931653316441412447196964985272559769385915190726065237975958472468815552103550652518628135979656390454377252540100771175326833474137882511478654316484919498836018182586310455035013589128109141815166621408095354279662939122732931050547318101286861793489114573725867880473004064479174363630459165742627688793963778762516661660200748916500914370339239099313674749297918032251434845097563523416920331265104116753296301604646456638527636842664643180858753985872500925850025785984881582692575826286433556276088943005432478195792901508386578117018989333884086202287483616939449081274264498681890380354530742305496873982178222380354082544975382570929231284916184923837507182964898922382886996584284183023866550602355704298542411881992584169720609174904266679646317136146550779789966242639512853686609959508471918880895891150568423723058254589128100616319809971728781595650464754731313939555891187550213221855213547967211471823709729603017222114633823861733767470362468359304258367435843234759951820806713786599076835005337230115490581603195454355981335661377694880298524007622591328563218427389373409837771577270647826717632446701470815236985972387274396128055738754073573885172618589885946324378891200831234180331873039337843365222976515995936164125566185900274098653577377322736793184603755936300461715611573553214616852837064644311400475148343008832461622967803277547590910334977212897771789306212754872691853480519329457798374871689076593982969871363064030765850509299107802721179151848303865507361423583320234393775858951980242121768886875822423491255215719496830256409451604348202277334404778880080453713136744125504558944772718790922333446397158589448998885190385971499347375620975887704611249450672995543745418325970906416136044029771677168524629386127412601075809638440597994273489051413268364457803579852556920556788846105660746607786262818030426311703280818686241303662550816905997805368628083593669933308616192739491450603398447545468730625449180232242946216466133959738533000357328864244988226896497069587173893401852247851110643915214566646758339840888761054630256504174355161438007520431407677675935276376209635022364296079285670437405107286342807652390864981283453969075498092203236849914004595780581247329152669193498673796957039716766655572812992580388048792374652863178654006430979637195575368963711033828212374375605956069546480500008987234224954839816632038531825675240939495448776754771224380086707397407670940462672631865405230248845609924385788498906025573020905347763125399037730635525174209909942081139465500168785919000028383542396307498071458701766198443876350972249061323386491757691589630275448257713774797941163632557712505672971680596669751096081341996273586730806271696411304743869693241844775685670520797936171562317706550255039538513243676925242851244582971436141282209964255704235034359580639395400795925320862861532941376810669763661277332970755402185692298231680463328636279745334182992923856757)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [281811183622982011441178835392545431052,4912455596463658589289255050768,329669314667782341148691644515498761745,289786876145964189709578563828674338325,329669233399483758267769845741233020443,221991055301402316488551232119270481436,26611551471292030678585439728967197,157122042458276219389644197618868129074273234361886,5268819102129108300886286179879,285804709508816567281951479211538980392,329669233399453534236691605304192179754,3383868272820135988065275623358393003592021742469236526584432152387300,26936258217225494326579274665303782,12775265998220678804257770508992953493184820728499219537640,343615579333458902830439810956124036841,282480259840117746647797676485285158635,3268310416200443119517873315566,2177973983284185192088931761632634967269103,5516518345920857878089835912947,204715715834672573900997509266607873782,3248500954916242623680628399864,30506011840787566422932642013617914,289791501119667565757524826864502841083,2700650360008491702638257554252918115671804,353595011656118440685056017081438379773,204715716399240931513455381263373737731,354246563187936337726579473214343552773,29856945022911245697644836249050890,3644641772357612848886253526796,42410514295554645775,194748527886597060954438363504550474099199276326673,30505962323187766345569868097265426,348932166708926524136348511668171513620,29856974723795764439373782738968342,40242826342709977006577748664557336,329669314667782341148691582941773864729,3169277632975053031883506982683,21696115886713367581569410883856090192613504910596813965336352,877076629774086410166747934271788569830662515753605264844727099169,15482503024420058498882140823011807307436615775389540527420096935992020749973274599204,126832664776049119222842497622112725462520756431991125305464991623229917626458412819783461,15482503024420058229262928096817554888260605275002545584988859880198692980576988798758,1069691426925276478632840240935,2177956038706212369445012562756359015636776,1481057748412305772291269619311868649938729,265863774256129440958007960985282289450,265863774246228339085659877033915195179,180793181891996978654478802974614495020,180793181891976424406788164655682428717,265863774186804798758026584221702168366,180793181891976424406788164655682199343,180793181891976424111568241464710045488,180793181891976424553839666694375874353,265863774256133066406940950192598818610,265863774256133063750609803578423385907,265863774256133066406976987785710804788,180793181891976424553839627111957274421,180793181891976424553839666694912876342,265863773939201070880438619137452285751,1481057746059070866321966727834131845357368,2177956038706232192205661712982197760696121,2177956038706549107274160345086417825177402,2177956038625360047737668487607766995181371,1481057746059070868740408662873748900618044,1481057746059070869948744168663615491252029,2177956038706549104855718410044601746857790,2177956038706549129034825440432110743068479,2177967338442587493692787294867024480051008,17841815847149029909011381156286656732480413505,180793181891976423520821998567177985858,3723869935315049426203943149379,17841815869084050266978048166564429311506915140,1366734840804053956537292051786639048023877,1481057746059070866321966727834131845914438,1481057746059070869945054549560326828957511,180793181891976424553839651301750087496,148889195410195585049679444862458863433,285804709439495551711819039728194756426,724429103592755484299172262496315257763888614679256907,2341300879505531342716954443364465496203084,12163153856342387456124258251939489019405481894277940780877,670546459621762843415251594724648090389211806520319823,10544766670267955929119304427063548593739314121518889836368,10544766670267956108799693329578720582866604016195443629905,41657524977319447509379147341180510025884494831442,10544766676479338062018824832150603480226983644394286489427,181245382982189701995932034214036922864512615751508,1287211732447286754534100805216910468709013154256133974,1592403594503722544380508974947903811350509427505569624,66690577303360200516638482261790904947753847081882024176361305,50358269073571876745240038560446392756565089444004913371024656412115902298,389015334651550712100548038351424937161063488712934773974494601893299734650715,2430960857202856237505738356341620334826102657554742740848264607541409539583745884,6621327746146141,5308433183386240469683058155358,22124517204281469781004442167215627727972867935,903428608665691341441054071387653575028109516748567625155520765792,21294430418506025786934206514259845258726553107556761010806625,2177956038706242080005660246040358236462947,139213606577682076026877718164925830325994923630437,25962752094399687247799226938990440,1481057746059070868740408662873742457937771,4475533819449107346142040647921916456190194405046912484775686104522604,923173056023200655427134735497316088756760461919106210632439439213,26936109645076491173536542960787313,13070103765463135331502226938910752933639117512372444569458,169496123924056594097261347916739518323,30506011840787271275027462660726644,3723878398533854619153827798901,26936109630568790988305232090537846,18174950614016206271903980550365048,170161873736886857265306908224937533305,170159358411083247347465203752570888058,169494744413182326487608211849190842235,20690276417625533637625502216757116,157122845214313999780638438336357463279334315171709,146161582934342197915524125909484908116046456037246,154930592758317645403332911087282930663459090866047,20771406056040435413176680392433536,170159358411080829348288079308463808385,170159358411074783538562347849651068802,154929522322548115933422117372806275887671031373699,22123727749190213372150814769274922787572981637,20690276417624500421783597714775942,169496123924056593802149480332914597767,154929165385401028416546498246792057978996233871240,20771406056040435269026301502037897,156867078710753425626024674520895725450,281815159004974888111431009471082798988,694493894209561176092096900379684556313754745974300557,27098388713229707026021020586581903,148883921320069671920802450047618555794,29856905399157844589162622336016276,402582038136814802204467095,28162144926549354449994018175968815442644724035908022448445540439462879190,281811183622982011441178789212788629463,230704290968684617460131558693658987269429912955717221164356098301713423900637,5492919024850668468861438447790352078149284312282808033269,111412062095682287868876354415936398070028978497697402864146223682168663710746075052744703]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6812497869613201899330018243504314706039813811995037947123074838425687612278089810314300913951452053300010748130287277579205787823997349869200649600183874760231326698724278192474583076636827713437969563156660241833042422923976454221260820850639302684112452070355059408079319478692348360605070481913972989720342371032180980413379644733163108546382414999201182298837561367676704964562934635745660867818591473624933237765214428458737492113005546257045061057040320480327637902710000600250625443737313230470585287561081746070232933686738337192746792927757001518465202517949067514484169505384568285431438884600853456362325189460755551428680918353869817553461798409132343487753727447547931153201368454004581399590328087463544128117250630487304038420003447847311210715452565410073843917207431672745444927715900047556976803298382058614546017499440351508068573446939111829733257549997534689395646774506394467339936637621819949012333771328326478778710860193197632263423530031923860798380529440596201671914069831429531227579810257849851606670442223086883501357505371157128297903211868681323215951959740929178940170106257944581857062302522958249181433185265287143030873252420217417048158450043131222324183693679868405852116170384479798452536581926216129191097426620340197637859553592489892772916747865643034445570300317268188058372019577432906084026072684689873887052832369790919586382642294329764089655076146448574824787598785923859865413598558291150191206645297918213444207211878049443733516512274703072476557961358286209715135016370064653372831375370384949208088514853179875444621990878691958126101836792873333847069516755795224542114901705609289771317162305655411912643188419043942505711246128575452361346632752702210416363712917710326371865049673264486844643341736770597881234995483312604533528721299884953471353123941832957089237874956714527904086279813769374497821695906868593273301237215015751432690815140205102171557278810376688224965894564972671668584265254298413082202904694551079939033152064889322324372720085427789802347703136863924885570553100268689471230826900741496765340713349024919292970139914269466092900065061949718979300560995150660900232123203388266155542650701046827690899214748713688950547329694735667542878906671563334446594911483028747986856234160027699381150843716560911609289997571697246827827449043771843690158569969798160509774498918633072992785254360379756796881978867551437984833252265098700605631821375852072438974569927699886567380621401909852901567832488429225724276985387981583677133976588595184191025926451948532147514545170574951480226196160470602681383147024261012800910453159617843343243366009509209970380545584656497217117959616495289261974395681774192401222419238648978212720075152040030724986352164934758974701102876317669724026316381364993076864215721068223721532196414243807974433525469111568355098106233183538949652922812557769607868567588637586535506362298354986494526223771527910701427289244828296699318566507625307876563871242817571221445772190716524730941570604573608547577104941510066421410501047236533629877479721108397937426664997630652940362808637953094375700451919342976690454788725916384633110168765442376472725168549808400155020335332470132034891455550766786885620383517138149223750075550364110409493400020353708962448615694569617362790929703411914478883432036500454861696825261817860504348402011393527724191502473535351838435379536029323679591601485153745308909605805616996836658433420781702893931909074405942)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [28162508936840002260588633487476534866936683791822537547707242394423500915,285804709201802601688288722337874255993,148883921320069671920676347063324123259,148883353333382283141476040995933429888,1595433651658069216142918912833172806837770328853291137,18173989821411396812906384730366083,148887572223122971421496102340701200516,148883921072444186625376514422814056583,353592821046921971108603317899259617417,351598979053244597299247607308839100554,348940523061674765553439993188278411403,20403651598235098598081017553036,356915890858033840076922304731375837325,351598978874894176585307076490254459022,354257434866464008331114690610815148176,299315194493583091572881,20423461056715303911737752952978,299020659077953061134483,6155172604593951186859500412563789020770404927746397773972,9991937232294204471960346802266921243480432790,18174277091205374524007237364916375,2902076906426459412885775523438455957856409,5492751394263632048376685185493117978119249117592164606106,2896632390584421006823714110108369599668379,2896632390584371497685508984008315048632476,148883921320069671920802443449474785438,18174306771538596910089442466111647,482190234497795967054875575364755521202948693926806461330403052207887926534304,253319933114663174136239039243773170259139453616020531971004047297122182209697,670501879182686608399484507308361848286431449117204642,2902076906426459412884742487755929713483939,2880298834943519351224119548562822792323236,18174277081533967967092402453225637,18174306771538596982153633573806246,148881973961150044163150415102910570663,148883677931154428100541183302224879784,13045272555596147548624274210944859568086775207185758625961,23729212544996967222205491397243947607890403498,670501879182572257573138604011989252719745914837770411,368614315270368659468767770710172038079459959010150480288164192428,7185194402517207339028477185176962298559338020128549145094348051947693,18174544491093253351888217673605294,148883677931154428100631261895331946671,368618132263148262977826593113964289290872807704890939896961802416,148883353234337407411497085653387321521,13069792494844773451274037986077428378434252635184740540594,31389060556282479458935914809263525772076484503214601589888673324947037789900671099059,148881973961148835384940781860431339700,2896650343518776301566406323798027980054709,2814964622847953938496484784818182396387511,2858520765489226389777611027975957008949432,18174277081533967967090203429970105,148883921359683753177970647645704462522,13069792483518492617443513990034091186626706805935963218108,106866872790410879209243275130592206947211328594724983005061316,148881973961150044310760396489606013127,2482854357677846598940370086144153018048713,368617730160829287494570685703187024416317542450430478977052287182,106067228877151385419309278831504256482633162117932760737063119,204710522983212065327464256134214492373,148883921359683753177844540253699350742,11374746778115891612224520960360804148020355288,18175099149891826179538136529903834,148890412206203279415075193042462318811,18175099149889169848391522354471132,18175099149891826215575729641890013,18174465227865838921866913830412510,148887572381579298663327768813393682655,18174465227865838921906496786014432,18174782217896299677207081383370977,148885219146673329360436291076589101282,148890412226026040064225418881207378148,18175099146266377246548929213374693,18175089245164504898464977846280425,148890331353881572071000044450441863402,148885219146675747802371330693644361963,18174465248419939561042776487633132,148885219146676956137877120560234995949,1287143771238373969560217180715487998406516067701104878,148890412542938690120922481285193539823,148890412542962869227952868794189750512,1219688324531395782806538167967527696081138,18174465227865691870404457555566835,18175029821624177265172165633253620,18174465227864805904238369051123957,1287149982620327188691719752598385358786144266543964406,1219710259551753749473548445740106722582775,18174465227865691870404457555337464,148885219146673329360436291076589658361,18174465227865396650481266583183611,148885219146676952448258017271572701436,18174465227865838921891103623225598,148885219146675747802371330687201681663,148890412235913840062758477041683144960,148890412483517568235584527055341494529,148890412235913839471759986380161589506,3100767441256201455308649923622851214426275663624662614073866631782659,148887572381636120538663430359393509636,707652133053758309630478027391387882463770738555668262374469804299,1219710257036734929603865329287340025717004,18174069087054448714346978238275856,2520960663426594445953665937903925866012946,993809429088670137944618262497770417686519246446666004,9991675846245561259246497161838475059986145558,281815889340080464324028177186423054615,308311358212009493178818840,307070978098915205661400288442683171097,148890412226026035784148362449625030938,18175079304156125517717032405868827,18174237467452710834917008611483935,270830229162067088552370464,18174772330094676587540592502251809,30506011845625926320829730280677666,148883677931154428100523168903715397924,18174237467452711087171364839661861,4413934391851900094143008211803223433388373935844711571752,1393956766030469294693794038368628877336876,993809426769283746939045189905252580502704625048265007,86383317097998951235527954462161175635308213525478500482687282,18174762391506068496461425946927418,1263073716782192938222016633168970493442349384439836047626252130738218973756773951776852386112,18173989835920129835635436270297413,15482503024420058229253054466675662712443554389961448186834003250763469160351497560390,1287143771238194289171558054451488988670068393438093641,20690444824624295878380084156309834,30506011845625926032568558944952651,170160738060645490591803381676871426380,20771574467875787349027991195754829,19554600181095744274464558539612494,20771574470294229428217980698763599,20690444829461180667332202190610768,170160738040828775161848957951760408913,170161873905298692764780606360705311058,154929923735967005747564885484712182070228910874963,154929923812205544169276266652995369278146558042452,170161873905298691731474712255938961749,20771574470292457477763648209690966,1393966071032167268582836100588895787721047,1388512247835215747382242807748173640409432,157122176235534791809018858957867838003926414041433,154930592850895053700175558970785529885716611604826,20771574459412125731797525716803931,20771574470293196266322512822935900,20690444814949495120606264759296349,169496124042936318111201066725961376094,1388512247835215765519524627136346989175135,20771574463038902560075873161453920,20690444824624295878380084156309857,19554540745463058509238557120799075,169496124042945992026515182189420749156,20771574459412125605696729707979109,1287144867989153524324714296623079799319233606916153702,1388512247835215764309713363806179755991400,1388512247186010289892781228917222691742057,1393966071032157365062669391552062829273450,1393966071032157365062669895964017187791211,169496123973611676058937845713948647788,169496123924056592916669674405589557613,170160738040828776195479128830473412974,270825211647782398479245679,43635563762943598962,126832664776049117014121906969129409644630878412820862737068297618648908929467466354106740,218945261953392403207261968102610569378913005832006879368992615751259552883064,5689293990500627012790589782632285446590445224566437978489,69726994851540752787419323321079286052729999692362692012698899062187603681633731033095464867170722170,18174277081533967967105596592529788,18175089245164504466119413618712959,3231265115659859023478721413296778412969950173119432064139091029311353452432826757,1287211731689061390534317797345018406139053604269728134,20690444814948314528825013818499463,270831705946428098866454920,3019719739499710570314355450903932991612256942738305670219152234750346,707618387575550148972716684466814381412056412369726519962372579723,3723874771756197647669024039309,148885219146676952448492241840423313808,19148813320390183613811737957376401,69726994851540752787419323321079286052729999692362692012698899062187603681639775957341443192397078930,270829785863748568025047443,112692023440332111258195158141762217857352710098753089224319384,368634806280786926336211724659338132462530429306555025372989628827,285804709538534381779718286987096433052,93546498156150560451526961289986775502674924675486,270824326204053666281038239,408834147108397294999006944116140794961338276753069691160439755896757756762901191343464396153693314302394678185664936,270830229162067088552239530,24737395801592391279149328972552552502499734062409134249156152400841646507,27686174075437849255916877693370738881487662775678899035783581947961572880777521406391,23773814017442391404944502298872459596459516344,285803329780072106608082949104100385210,291385511293675952534725059,148883921320069671920586270668435005892,14693219689063164192658595782092483679220283953899360678301792243288031023991043400141,10750249685316319913554071244289294578658582990,18824324462786328815595410224685520,961593886804840418375556969725218304368869636744250309347086579891128334518643867627425243605,10544290756739911720112486308789684700210295090386206990810,91719977921409442056854819604372702956405296210397,592236224990,976646286467932843887289997168206727157849840286650296188391036758205375640445771732803217922186800275943,18174772330091134812678440268341736,20690276417624500421763789323772393,1219686991651823381884453330502856628543979,119766529632560330672361117923436255649539355148478187252088190792711948296326218618289943479128171007]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2068098160408079985031492473752426838519952016795956138097262902210846144122466665117360823057301877697153972693035107899323706974492180455412834250840662005290416610249017573466261789055892143248682166146720188955033456661181390226359748729235170002072320658656775361822658537297802638378964804647958682811888768708957139422631155458660457509424475937127478407562563883755265690606872960332174516781687048493012632402865083546455411310126280318895947808345420358906815769214964271930934802686805871355179739820480176516922144921772934005741679869870208274550451240273300933950634367946173625728874467437163394320363083990487114792244169907989368817533369116922364377691206692041591826219759998373961281447889054044584695495358813577294974492961464709729308054714941829994008810198337236176688903852391721567919887293562023813567071623911049139222502530551314380801161803406891146591115381384730482144622423901744986320920512024856713697726124770417480444892430657245610720217884510243103284833241308798615055963362463390110366885340124879015974039740330614259888598635198303548893493994241443616224754732031398699047045935623386089804177516043017434010278296139583178431410592697684060566851185952584492362442743744346716977463948810460153650639224424250439357716697572046069691901523657845841000632918473715013595976293451354210010234020043130079594854705735824298880568106518311360151588751039290931109990691085428828609795273982588162938744934244471924902535975418980298390330817125437103788784710206027315074781184694581791816638465138587787913619535112035180693238987369145768154822550347777955137372500699863607676510072588216131686544939920468713510716816280531358361179793914549565353181449298898875008978544730968945056339202261113104877426177686896290624028457683991614277141879044315299959629447019162619341676223032581401767114916182698431135982977415393378504135302421577462223994284450121203165143687336947192159189025512332879942231932758834522790543472382775895752051119903247018230048466062292182873742641479331151828019638803220362257944708134365783467830589363696609945935681667544375046989355831620123509585083760573869247765236420439158570630562875151566688856576009436908610796211983612289661422447742589879395836164053144793165517703803708118629561320127845451864062135931276834311152674596127665568046600419498822089913964506994225537282946106697070828288905918032210583785337629140043709163769182332429225736170093553759284636604863149466549537492413773306060902159436806592738566057760903321793086994276620184871941972959561548706202327035293656095758932970198337766549427813917782814889383394285281125575154637832549415489244995524763867236206902549039629466783688841897503381381091650513577413133098141785890023126852924514821249288712796723410522255543912296683153196435666307806358932954225036337492843367765677841218749291903503191810579063490502595748542033624340008518481732412779017517119494931025158937651305421635104568917535230541871628242337453495016596278643779885358230067407387231392555392465555460921812755658537261297436272804214146869958868098394680313564539911659419404313004489657845618405062612769867259583654549097325029006493036184426023750021079258364670876066049451273049451723287585712269309633612805600295817091218613339073113982415323838809506739048448627388352781950420295543733256240941527518728458102348110457787344906974332788575939510932704234543604059956345192006136683882369352044677030952086430148447187031118469901180627311609586404341403738675337690906182201843183231248411773146640926772542598689804352349972255578601028167090935021006108017095498346277246972157003197091563005064619581005937657492775604013456305178275394058783191492740903750246696874976728057736)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [18174762412064891285883607682818560,148885219146676952448258050257995276802,2373958682458459794777620577196360282546719,43635405433269199410,10750178891296417974293216786181986700061320053,44999611164438374009804435331265029362145355862788207859999606,137756520618580210400304540277285442190431465087864,3100767441256201455308649923622852544222396797308138451719449249063801,148890818131698757837203173198242259834,36665096313890572667730236523469096512547793327568543239415126714797368194,18175079313834615966697913186689923,148888384044489215224978448753901183876,148883353244249391387091023376734987144,1889953984019183344838552122236518379537358993533549554062437036737993717479220190,290175256984068310377604064,1889953982473151639313117000287705771518614491533318688947785616095749591886046177,1039013189845394384673525740520347647856225569064655665022385342495472944514174040480810116084,55317554208903940931822319539540856776382689777886991206612928593069845539461853163653068776371044202117251310591]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1430669514967916600666562783560741450005731816158597402608678751864969664655442692139368854712807365404256589873780209421207883288466309046327853928749273110515525174475412558223390917337001616789891021180205955263685180654605147217738150527689401891256953346889861301848144586013529971839250804332222847879571843783131077477806422074845325842702639202378896756013798053431543825446582331956381233150602474133498417299377508203109600714963489426041749590071645427633116089824428757607487769846539902817035562594903426641717369947451195520997263235376843466960965123265642608159717177985751560264244393857571782883361098701410008890624195796168275012609433362913701923796717388388736534969879539457136625543279614380248921071961008086960423914542775941118398070937199377656513228317497703927105078966798048813897999815090254439950187246147489201690420599716983701479431533973420970255498677315235863271021876177399152847069224356483512857950601842394822332120609236320605875148060385871584084097486365838569060019713986970980984356431018347282605216421351083721021841625861303033896921890836225629122559267460399986001359695943278086145312960272514863945141113678321616410815662379591550055681671104489662392548639772012113112963350773155327902707917436074995459259977897446486678854868691268891341782812298395682734759336840829694270093078642315728818454855093454523963975695197616186041501186116538642747552932683365401066108017483552482692782099821463559321331907492801930953585045848214525880771049413120044833771424245519689943234090168595284689311531254303853680139849610622957094755846965791808859345958897365206743602887643824660943746892755323131934172217601122353448644276590760624818602778184787439244992447683946739171341493217746140980431398885361374629111930880229516158086742313761780245141131156764051905904055636093669575713494644943981675137200662903236487072145143430320117168454330659494435864465031733352819641162388538861966228646637782994159568420574607391013071903255437978825412168156671602810128572046497979070586034750130595871360624376027023872375671790980538502384830324086764756674485553396092246415525222588166720146328217070765627859246497466854813889500562957025622287781184973408502884636611023327994384620197829943600039431392924732675310530344848612823319600397934707730849098683679790432254056178959538192815581659733720137589131860327354876131007505561485204153573431971080690773614902472963664310107979795776514654922020185982619558981228600959317069968409775203849814381592393923812494741146284120961534594510152108385621464544634442864314245534504303334341691320822947599185194847558970070266727440903915271956052653385481125530761374604789401757514719810136870936813113666641012321030886050592428614198983442148569097790525833052997173278990482403529400299013486271052796988045839163174143665501142418666)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [15482503024420058674121794159490927059560279873177039658357680002798088478937252471833,1496454774608204464511978438566686694120560096914635101026192076153882,1889953982473151639313117000287705771518614491533318688947785616095749591886046235,18174237467454777428752394432848924,22554891214652225171886366141817885,2297891169773721772634578986014,10750255129834839685674385069369194617708487711,1677060392326961022418412128993459097216032,204719286172666706480463313092416283681,34401264526974030852446775298761762,34400779250851853524535127854818339,1219686992949897614654113423075985724777509,3644650234838350151290476471334,289791500931500679933414677899674002471,1677060392326485629263186855211230703690792,204719286172655822458089472533801346089,204719286172655822458089470334778090538,1677060392326485652234400741389664112485420,1677060392326485659487956181473003286864941,1677060392326485659487955460877268745331758,1677060392326396497576521385086099028845615,1677060392326396497576668959016693102978097,2373971311017103270403109053669382490301491,285804709538534381632108305600401056820,112692023440332111258195158141762217877904449032201785194325046,9220415168013095835290525188736798046999724875454872560696,10691898216639371391728084766786241467701660927671406306364,44998679173650521926523147026422612668815498266639338326565950,26726716547044971094636470715650704269886841512399808866133465992354210881,148890412235929556393579309827633980483,592774341700,612638630981,37565241149827904544442227906323526,157122176191967349025822155578165553576151265846344,1592440497598498333855818633393334207113594367451931721,1580432800146198529830725433074623290863464470886556746,48149602348504349939208048837264984891573519378398142897233001269821285452,14328865510297423874967647922666166563979157043160933580302537352879723150020492797005,153189156356196237974087454181288992196695945060203535976788406222568672770214064583451726,1956259355721468808791270482,112545617788456671517192553972342095362770021950575,230707273251117143470962086204591315522887056141920808141376611213695717221492,44998679209578984015072447643173560770011732212102909409731703,5437303472292603521373941277895,81849712148072066320223570449819848116181029430514,1039013190695334285146812453324454224486086522001112963252883672119069383099180926274564629975,5492826227168287880598179517216433083183503483599201609177,69726994908579253976454656963657146425262250297205697699574767960061490716375759215239202913084614143]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 188695725823311967149112806175524913777068318911741469305570746717482017862511789159559440232512158604864388390333269655941433835110539829989585340998996414801041525269167192367090321314565910369701813804885523527299086168256856748243330463942208844638541777195285813243592084126414577682453121758994115923595394851865486028121575304375987220339251240698957671299444401411652781360735283352160198470301847394244406193391020556722446975255778293942913429492199440068542473660749483982242423705075647191701818034297450153466367035304532488089531737627856452230542722055801545311308677076711229796061667568243750520720607131432680798993434378408669235991156030236690118375753224613641851274602427238870659085786841264699523355438981998460429167037966787076821835520959700057528163835086695454221821704935969177533694132805943819522448143287765789529562036367127812966744973422094114336524140071881085614527127833484742169493413654033722503798895662813177135293909315373502492782553244387513264471277345512611538940662545940187728575782052436101521136388379571610890528056196843122606603691675607502856712631565784028604566018909701376574161474226961073804786239528144267622694429465717705479826434299877329647526195176812502628828535082044312511752958509305906095426507786291092932828097976787247028413905100817491447380299866295809290778579732655965010774853715085924438347119822540904864591978947850835064857295261639647264033803851925568846932189843669760837959124206337244250848882993027585145728721758416759152252043035413452459375657739079239467388236386248818935456280568634165356868256147283220592667299356183814725378380587841346826136634301298819436722842958848307003871925837577007301780697003831256492118517178560943991930429330701446118621265124841738156587959321940526111961388889778899558327613168709257011993552675006293660692793000158087400509711575449978889881296639896163138242470993825476959028600688735358880824238589424877696924777474629618692452344065919302101198667057265730521352189844464898387926205552744925148846085142453749968976692248506767577690486283251468444548947098926885278121147751957427893628638716569085482601400209660324605703868210814178722927436228090300000511766596872181361725461902484055441411347085808052066815295529226618605459254764353796873312608613571342016180279399858496592210481073932649048792028357718444074951215703998285201260567684591147752717349303786480681659895520381629811945137203363286931722640367629046930288217759451290246382035109753375898464731239757035388211274026174631840815147562478922595692543571967438973754608127402041770723208737286388511406759872991314309875242575893931345245924841996556025928488373703202295501030810852708214463987400769644792065729348454824562393955097678255422193722207649909679282612122676443737287367563963441911567330149721722801759884166703004978707312753303171491132494079750871391915845346760393334295457912717808762554277089050164856972977680527991151996007921931852289571079316142070751057894931195866092441552)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [13738625765163933966415267946411787230024181250,30506011845625926014483791153505801,26106503181505242114284730258152322358441235465129972382202161713024646539777081288204,2308624465575691025350758315177902075029401,1889953982473151639313117000287705771518614491533318688978008761586115321253701530,2482854357677826784646186602371979584153499,12282964469735806891250757735892439397455380985698809480493457883605581965679372759521736299489183,8511596051213470717727892043272086353044226415661372079161310191478442046457153965325934521329618,24738797883388020765518516018649813551221770874516808191010294053856618456,2247996857517395422349386911223442880413399682648834787224270350300,293584442023142474323117941227539826233348014939832654377690153561698905477674725260370098640246232527946448990654958603130896982680847407089749407498972716321155071]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 14913027384656626126147120485086655917873529491302366387279058615483599306535048459576305236289962132467183601447601002451013687544385571505892902592032987474536032927047162782772467426109275586626444692649406741350840706563048047762561780915645970382911655587922231057686665317480363087849536484851793256358761623104535974098139855852645417370452127605131789995682459945907717596783652767752735778028630468178383445883358145275043790871931345531515723965425272536992885037135638245007339139912767781257837276783297653202884273642064501024431257907878515149031307991304722171047686578080187610637223284011752921313190035066324090140305602999234734543844572400753953321758108790676430032881380273973963911671789111325362968252929188814109704986874173462355077531519228703168540369880519128859191150531076441056681270251494954179260628809206171371285521697727051922059935621706509391843583968114944728249391292792733369300436359040895392575170112995822284317975805715987114943508782801347467523845988106898056854171530478666706015942322128517363172209343167311048612425257111217355863024122346097810461271158540466000677040203771711502392319603682540624788859320964190683403388670282824916091778985299136620482747584332359970794760606662117945744707151647987231568407316351999584270269167696105842389384453620240919478964162572256930341236237215915366147752713656451732568447875134186976131034881944376321754300454022065410936468596270768811208636788400955369561921116423570030895087906005848351777695733190137832311015522067459241568976415804344455900597102226035820505868866524678343081161917315520202166917536292863915684547215016021175994741836316522154699377436995126791373392477848528153696366177956505912278839039652188476270677437120522029497133231379010634974647326226855648625732639253308563670238040898115103481206898920161828872773913689613606711483520539508326175802682802023880545661586883604558145486671523569484185917264040467683038444990112183046940268839368133061740640091817179364492446284944604780065404615431592779490661252676749290087169534933298916672430139103373914218960093779297143485956520010774874338532736067691250962722409061530907864762152228304745008949188160851990432597154167403684701991166324831722286015226913603963173616059643761812999240512712007599155965605411953693675095001605940123086613384512549862884892753377365764025460260180115648721895163220238630806686661641247130647453099212917864978821598220992775916519385647398874343161800289625123549323410859966486195321573348779544536469889797639703402913781823103764434967250927146698048769680879351297456141985109677292904971740827668720323872458952752095442364718268441583529355967517446254582071302805973318869246249679439016276939179516891227885399077005670348384204088331910106627541473117)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8511596051213470717727892595452245537634245321588335214842168519395487064424556653830759208036743,4679299414620748569268545129710684686288842250917056184573086292042179646955719010167350689390293060109314550,31072737616548725585447048918891921143423492424674267505983223691442069754105498311294905143907036880327078085968632083491327]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1235123982616077577633404288674423967319494354813199046268519021612647540692234988923952027352339840685390288113608383175830283037187220245706863730325450861341770697622594317173668856706324828862187884884392046725226720559708703634219251965878191329957879895100046716758664718560518084961724536039500927302565787923302115605491996408191066371877821121520652620878276280107817132344523510529016123213339120247445261702091858410802916718913948101306309528263950427473735441663764272926099903751694357466390778506131122470648284828623049194249781532152360162277343045157821756763117211330863951836111370867372104122669920983981773748248665503793309924723691137081038612731582297019181760303908882819179497144304032220550147084413582431639960556839677356025515354399822414422730477766568358138465359977057382404462512714974100180803327328248802525801325229935666683480074492363469848436668997067464336331179431921486653166683322317959057561618286122045726025544386315866694796861969151388149456230491671910626357740620846229663087522072807730309205610946533755703352492671308051132728975319642782053829912010986969744135039276410823857012703110800566893053345661365741565599768329612823528783531846888787641574823718815698949235095475090677824601114048653179285597796895776271128993809663682413038125002971742680700223505562496955666104440205242395184844226460609953111561510351561355652535115724270629215214854620955993658200363872377004290618608311346675565857551123814824367368771349631535711885589754923760083258407242235809420809493738346774096691340783857579471818706894354309375038583487997369357551785930366880169181614017965317704009631521575519250153631618221517703016225084095490480218645512191090286484032639614972753665508972441288148101829138998279196556465710988981015260595240355688209374743539761798739141997871012458572808128248204014076909940368376794203729926281304213512522351926466605191151873864070448371789225250393317685691165858547909887636469726865472624090264598139544549537286509747503154793174594233028162512844903142998103382849137340980181047298762908636532065778230264276265090232688079147505389604712700268153775331856290354048101006891690446277271182791033024043141472045887755940478551377901337609304579521225343046924267590376050063489394116574216412068510117120239692851381884061770130951856132398939530589881947711303463614666534614416482929204005624204016251522088725624531477867224546381800877944509052105071281997587500470772618774150354859465445567952202980810840585459451283610985890534612577633913693925551117427362844161981712412812350044869353661834986428806426030530487449293820637154790507738180030151164577760725190745)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [270822850464540963656641048,281713809588853739784251929,281713514440948560431426074,148890412206214159452285805136030738973,148890412404289404245220278832988695070,18174752518218344742993278297188896,270830229162067088015370785,154929165341838238661630531149600972535613122423333,154929522322542133758384166053174243284342480841254,20690276393444212043021077778278951,1219710256793306418411641707966955004635689,2983765287907498739205872389089362578975275,1219717570792855052852404301708181594614316,148890412206214162403854928920495794733,5689293990499556424565254281108855148507282506449370491440,156202464653433796008481042549059234353,154208866157610392722838859866265889331,14328865510297423821023071618147943209488400588728705858608819248529229214170002893364,81852745327124706491292356028770660706410855639659,3423971200848378394409869659142382373796942328167497203812807832132384027360832154,26284910411162806432059217522205804130201311959010495558569761244525636379,18418250380649432011517205115317022,1889953982473151654126273700400792410879319586239105017524695133975584025369226015,126832664776049117124711618071411475974530791350660419552886461443075662573685692992432928,1889953982473151654126273700400787295355969095330824194367873846686727913624152868,156867078651326249074199870487853804469,1889953982473151654126273700400787295355969095329769479328908797304804958785350655]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7602740244624264705052237141945241064976028146628892762835509971930396815130819323917719218792156522455256217275254319439826574293706570473396693044875879026273774167787105186232791990621166980159958905986502063955582221170316446697981605833396039869383035811430636503115152823750329291886045248879558333235774329273556199016705721444270237700723146709506869043625246575857852645867015083292707135606523190328411522458653388873049278530977013551047286767956650532590043668041389404081544991080025592836141657878169807610172420461775849579827211203851295209654102514795663285488411066022459171134955491605751829380646073747370553408485131318558345407221483637677452697276646798813867528282653427529074671670112125767089813964952545023106215238568127696205404503020147961969204491261635323411283802656195790171901882505666450579152719922194323605876142037037606843287278011725197977411147066367241919165696651892240042231383195620750927569410298905059358923729317135947630689565071528252995382291703823486527236466483247767969470628069335682345112294000733541764012224517484683336569124516224681720223171463861359883478836680684008896710016392205382510545161899140984484163958995566217402480458985282157569405821962513547205622431443084727968709646691472197488487311841979253169611780330130442145614547754109923858980546972973894125836513009345956763081067449020468938339927641297961332064822218997306589685066576056222975521372907631600499443194257774892226649670202794856793357258317599750650067588712463302769382213356528922395355516547685979449654227172777050091371580599128452145575915453275424703939531095681309637557627254954085931262620102062070006982061578123516996851069830682261538134161346142956118568850125062612586108977778039435153651855857343894008402684659505772558704843549017801926106454781746253037983903315851296123445992153564883501930277628759320239533861371182174425330867192108965628442533169386894557381895040222940695894784611527136602662630421157092037792908323341116072505022758824888077381069674524328476615513455565627535166296018120297657669094765192755102289083579939880036305851669605434194193891706558364039790782593446727613709748998392510494680358289521019810638729311858450554012798450685553457441297374967607522637651501221407653419159523535966431498856862400408412342343506289315016474253775279290546907635106898924009905232341593044339005272121517959543218767126726813241022559348871227621896528150719286269008281464030649181268667433390286314884113844438439947786302627917654385162660124266548954229622302863458187720867109275501860271739811292729559868802777354843175673528022047720119077496472257713360100151955604576000261845623817472300256990313044874414685126738559767030094236052109110260669586903093190391875074052946508107723401942017051884018859369416550500500620101239722251099744899743035980299328856920556684010288170268930919026778225785779103756981920332544590768592051608739017943639175285431928303252365099405842853404346700)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [230707273251117145279086145068455480390132946207247250890657600350493169789979,230707273251117143470839477574182833437330869493785778764789816262777517485325,1889953982473151639315929215487803420823475471267444353150383169872129883761651152,230707273251117147287758700392193324817585561633700504043411342578984213917137,1889953982473151639315929215487803420823475471268499068221989954487617747069021653,1889953982473151639315929215487803420823475471267444353191487385842997196453162483,126832664776049119222842497622112406685488593367521243340323009526976000324106017187147255,1841225312573712602492409403099813605634620242575943418399066658824962925720446420686034632526196043847694548826278669794683209756159]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 153992627915100880736905234725429641296021766604424400522330915455522777775875685598480891402018256918943509308952666469031955740152727187510455718276799095543063976134986207269583884374393005769047177488604743745987454975291111501034439574316788445607147425682147858170354235917562659417672825444600320821963221055134611258493360720365572438280467140538975613663837732959030170621500963834288206740633618968878222627620551860154442543590806820796392456361197524456099678024554073908810385113521793171804105521111637224053415597945583674294021244191239293490574262214948447404264869206932043432169624811598494902833873246269305978777299948667368065238274903903230073253543997178333348970008831777397039655410195003435270870276273710379703221960846974163313646303799652582790845307987425321924761425148972547173368424134061511044578646146210268985039694360055867229496905368381289679565636796147476222708791580410046480804894118830181053110681845369815266316046766851197670444158542937386759768517759692980653277561159655825271173654341097263339842851921054256073687383654912775103603242623926707151263724646174774100249367970983698585899411457221959730308878129349583465845938914206968526932287168650517874934731971251738411158927043205127004824366485861526487706723113991332455349911617485777328110443717692373259711815656929796127691370800828625893532061972545996583530269662771635559003682096835075393935915062524819683077333251710311175842345572692939204672626437332211121244185734481496643688913120241465490257099910543400325863964412829659627727485065170720177849927120393344666840472885028636093055708288443786126884154600611936085034104658475054767443263073132557184074897031103829070354675809532873235786226045312352418446665135165347199963042714019775745432907159101540925617248570579559617275755893070782080116656393474201540483234346842284011760542888191891170758727829253326731067636920483630281796813271048494655841558149864742142536019388253346652842549295678423227229460938686182583648090254163370934086507857651095239462076343396163979965561666650436311948585344374556799912333519038186813960762648113129673216551699050733430689282250290653472109441490504824108283375224705810653888215248537496751222516522702807268961593911487147467942540941862885632257735129615153506462710918253335281975849133084997609359388038685592795918195756345106029591530727785906374062324491896783611726846440719618548509472457182200047500116166679656848367328252538047309500963543543776328620173134540311179933872617324311902051757122960777840080241226893997055200036599234205408289985338165626741189681905255543155343965533639301968325999877987444214549635824969885561879170470324618319177987977240767026160567675910542328260248315385943732381581090104350023488231810487455463278948763059823391792915182049763117862587028685475139690194000063634)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28162508941786760677592709664817240409830428405003142689712983774809140783]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 48 s15 11776 (Replay.Compact.unpack 48 11776 264530322410249703365406008544501634213250576140202429377780170958731474455016455323433978632807072152723575096676458338558431847128450444081924450590952206629090532064352765518701282668869628309512520221319187321119463383679072358816734869686062048)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547649963748823127855910541380764698562408563624992515008511057347215368 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 11823
  rw [show get s16 11823 = 61514547649963748823127855910541380764698562408563624992515008511057347215368 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547649963748823127855910541380764698562408563624992515008511057347215368)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547649963748823127855910541380764698562408563624992515008511057347215368 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547649963748823127855910541380764698562408563624992515008511057347215368 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=96 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b48,b49,b60,b61,b62,b65,b76,b77,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7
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
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b48 b49 b60 b61 b62 b65 b76 b77 b86 b112 b113 b125 b127
