import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 20341569134595))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (leaf 4276485))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 13745036271623))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 653673446877058981934644903940)) (.fork (leaf 18143619719177) (leaf 48933166587913))) (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (leaf 4210959)))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4309263) (leaf 4342031))) (.fork (.fork (leaf 79715733987337) (leaf 79716807745551)) (.fork (leaf 79720028971023) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 53331750035473) (leaf 4227345)))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933971894293) (leaf 4342037)) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 31339772583959) (leaf 4325655)))) (.fork (.fork (.fork (leaf 48932092846089) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (leaf 85218258313243)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243741)) (.fork (leaf 4325661) (.fork (leaf 4374813) (leaf 34636696870927)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 708149458509379421723259224078) (leaf 4260127))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 53328528777233) (leaf 53330676293661))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 70925010083873)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 30239724199943)) (.fork (leaf 56628540203047) (leaf 727958917284696616160911966214)))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 34638307647527)) (.fork (leaf 4210983) (leaf 4358439))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95111849812011))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 4210991)) (.fork (leaf 4358447) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 31339772813363) (leaf 64324987412501))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)) (.fork (leaf 4227381) (leaf 4243765))) (.fork (.fork (leaf 30239992635415) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)) (.fork (leaf 4210999) (leaf 4358455))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 66524279119897))) (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 69823350956087)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705591) (leaf 69823216705583))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 70927023349823)))) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4374849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 46734412128261) (leaf 55530505150469))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 4260167) (leaf 57729259986953)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))) (.fork (.fork (leaf 66527500640329) (leaf 4276553)) (.fork (leaf 4342089) (.fork (leaf 50033081294923) (leaf 58829174317131)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 44535523156043) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4391243) (leaf 51132458688581)))) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4227405) (leaf 4243789))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 61029271330891)) (.fork (leaf 61028197556239) (leaf 61029271330831))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)))) (.fork (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 4260175) (leaf 4309327))) (.fork (.fork (leaf 4391247) (leaf 44535523156041)) (.fork (leaf 53331750412365) (.fork (leaf 62127843434573) (leaf 44535523155985)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 62128917192783) (leaf 53331750412305))) (.fork (.fork (leaf 62127843434513) (leaf 53331750395977)) (.fork (leaf 62127843418185) (leaf 44535388905489)))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 51132995510293) (leaf 64327672045589)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661))) (.fork (.fork (leaf 66528305946709) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 53332287348809)))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 48933972287513) (leaf 66526426865689)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (leaf 53332555767885))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 861672762837914890463374573596)) (.fork (leaf 70926889394269) (leaf 4391261))) (.fork (.fork (leaf 53332690034767) (leaf 69825498701915)) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (leaf 70927023611999))) (.fork (.fork (leaf 53332689952801) (leaf 53332555735073)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801482793059) (leaf 124801751228515))) (.fork (.fork (leaf 124802288099427) (leaf 124802288115811)) (.fork (leaf 124801482776611) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708)) (.fork (leaf 4358501) (leaf 61029942616163)))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65427854876711)) (.fork (leaf 886434585716887172541300916262) (leaf 4391271))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 66527500755017) (.fork (leaf 66528037642341) (leaf 62129454227529)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 891386950410702958152473182248) (leaf 891386950115555052973120356392))) (.fork (.fork (leaf 70926621089897) (leaf 4227433)) (.fork (leaf 4260201) (leaf 67627415068771)))) (.fork (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 59930162339885))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438324303) (leaf 69826438324271)))) (.fork (.fork (.fork (leaf 69826438291535) (leaf 61029808201775)) (.fork (leaf 69826438094895) (leaf 70927023743087))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4276597)) (.fork (leaf 69827109511283) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279095) (leaf 69826975162423)))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 70927023808631)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4301323)) (.fork (leaf 4358521) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (leaf 69827243630683))) (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 70927023825015)) (.fork (leaf 70927023824959) (leaf 69827243729007))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (leaf 69827243532351)))) (.fork (.fork (.fork (leaf 69826975227967) (leaf 69826975096895)) (.fork (leaf 69826438225983) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023841345)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590881) (leaf 70926889525345)))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 89619258433539) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268)) (.fork (leaf 4571525) (leaf 78624276406403))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 110510650499207) (leaf 110510650499205)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 970605443289509498214958530568) (leaf 970595771292620742025836265480)) (.fork (leaf 4424073) (leaf 4456841))) (.fork (.fork (leaf 4473225) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (leaf 113809185431687))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 114912857825423) (leaf 4489615)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 1000309959160538700495509815316) (.fork (leaf 134704470073493) (leaf 4424085)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 118209782145159) (leaf 135804115935383))) (.fork (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 1020129090227928585098253926428) (leaf 4424093)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 88521357615247)) (.fork (leaf 105014166282395) (leaf 122606352326811))) (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 106113677910161) (leaf 106113677893777)))) (.fork (.fork (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936)) (.fork (leaf 1030033819615609698666218192928) (leaf 1030033818471898054197563752480))) (.fork (.fork (leaf 4424097) (leaf 4489633)) (.fork (leaf 4522401) (.fork (leaf 4538785) (leaf 4571553)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 100617059360903)) (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902)))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 4456871)) (.fork (leaf 4555175) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4506027) (.fork (leaf 97318390292525) (leaf 95119232770093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4424109) (leaf 4506029)) (.fork (leaf 4555181) (.fork (leaf 131404458746027) (leaf 131403384938639)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 4489647)) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 4473269) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))) (.fork (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 106115288719541) (leaf 136901614297269))) (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 141303955857593) (.fork (leaf 105015911211163) (leaf 138001528610971)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (leaf 106115691405487)))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (leaf 105015911309487))) (.fork (.fork (leaf 105015642808479) (leaf 1104319288879598739917588643902)) (.fork (leaf 4456895) (leaf 4489663))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141300197744825) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4571585)))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 114912724066501)) (.fork (leaf 119311307448517) (leaf 121510330736837))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 127008023109831)))) (.fork (.fork (.fork (leaf 122609976598727) (leaf 110514274869385)) (.fork (leaf 128107668906181) (leaf 119310502109321))) (.fork (.fork (leaf 128106595131529) (leaf 128107132035209)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (leaf 136904835801289))) (.fork (.fork (leaf 4473289) (leaf 4587977)) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690)) (.fork (leaf 114912858317003) (leaf 4407755))) (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 131406606491851)))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 131405532717199)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 114912858317001)) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (leaf 132505178579145)))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 133605092925651))) (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4522451)) (.fork (leaf 4587987) (.fork (leaf 121510330785989) (leaf 121510330671189)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399)) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 122610245001371)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 1178586625400023222798062420060)) (.fork (leaf 4424157) (leaf 4563499)))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 131407143526567)) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296)) (.fork (leaf 141303956250857) (leaf 4424169))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 131407411962027) (leaf 138004481728715))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 130307900154029) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 132507192058063))) (.fork (.fork (leaf 132507191861423) (leaf 131407411798191)) (.fork (leaf 131407143362735) (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 138005152948451))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 136905641320661)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 141304224751861) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 136904835801273)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4497955) (leaf 139105067229403)))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163771))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 1257824460501553204927940493436)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4522493))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751809) (leaf 141304224686273)))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 1267728283084220669928156954752)) (.fork (leaf 1267728283084220674327277469824) (leaf 4588033))) (.fork (.fork (leaf 1089541) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1515577) (leaf 1531963)))) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1728595) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 137998441078801) (.fork (leaf 138000991215671) (leaf 138003004481621)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11677319179))) (.fork (.fork (leaf 12214255627) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 11275493416) (leaf 92369177608216)) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (.fork (leaf 11677319203) (leaf 12080021539)) (.fork (leaf 12214255651) (.fork (leaf 12885426211) (leaf 12886237248)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 19 0 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 19 0 (by decide)),(jointC h 11 0 19 0 (by decide))⟩,⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912769148) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (.fork (leaf 105564391079976) (leaf 11274838056)) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 100067235512366) (leaf 105564793733166)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩,⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 19 0 37 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩,⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 55 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩,⟨(jointC h 19 0 61 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 136355548954736) (leaf 2301963)))) (.fork (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2629643) (leaf 2727947))) (.fork (.fork (leaf 2744331) (leaf 2891787)) (.fork (leaf 2891915) (.fork (leaf 3022859) (leaf 3088395)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 38 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 1 47 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3530891)) (.fork (leaf 4071563) (leaf 24764350480))) (.fork (.fork (leaf 2301987) (leaf 2482211)) (.fork (leaf 2531363) (leaf 2629667)))) (.fork (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3088419))) (.fork (.fork (leaf 3514531) (leaf 3530915)) (.fork (leaf 4071587) (.fork (leaf 4169763) (leaf 4169891)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 0 61 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17516789800) (leaf 18322096168)) (.fork (leaf 18858967080) (leaf 19127402536))) (.fork (.fork (leaf 19261620264) (leaf 20335362088)) (.fork (leaf 20738015272) (leaf 20872233000)))) (.fork (.fork (.fork (leaf 21543321640) (leaf 22080192552)) (.fork (leaf 22348628008) (leaf 22482845736))) (.fork (.fork (leaf 22885498920) (leaf 23690805288)) (.fork (leaf 24764547112) (.fork (leaf 25301418024) (leaf 25569853480)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 1 0 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩,⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 13 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 14 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩,⟨(endpointC h 19 0 25 0 (by decide)),(endpointC h 19 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩,⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 41 0 (by decide)),(endpointC h 19 0 47 0 (by decide))⟩,⟨(endpointC h 19 0 55 0 (by decide)),⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25704071208) (leaf 26912030760)) (.fork (leaf 28791078952) (leaf 28925296680))) (.fork (.fork (leaf 29327949864) (leaf 29462167592)) (.fork (leaf 30133256232) (leaf 30670127144)))) (.fork (.fork (.fork (leaf 30938562600) (leaf 31072780328)) (.fork (leaf 31475433512) (leaf 31609651240))) (.fork (.fork (leaf 33354481704) (leaf 33891352616)) (.fork (leaf 34159788072) (.fork (leaf 18859016238) (leaf 23690854446)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 62 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩,⟨(endpointC h 19 0 21 1 (by decide)),(endpointC h 19 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 25 1 (by decide)),(endpointC h 19 0 26 1 (by decide))⟩,⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 37 1 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩,⟨(endpointC h 19 0 41 1 (by decide)),(endpointC h 19 0 42 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩,⟨(endpointC h 19 0 61 1 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301467182) (leaf 23690919990)) (.fork (leaf 24764661814) (leaf 17516986432))) (.fork (.fork (leaf 18859163712) (leaf 20872429632)) (.fork (leaf 22483042368) (leaf 23691001920)))) (.fork (.fork (.fork (leaf 25301614656) (leaf 25704267840)) (.fork (leaf 30670323776) (leaf 31072976960))) (.fork (.fork (leaf 31609847872) (leaf 34159984704)) (.fork (leaf 2302019) (.fork (leaf 2482243) (leaf 2531395)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 62 0 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2695235)) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3088451) (leaf 3530947)) (.fork (leaf 3776707) (leaf 4169923)))) (.fork (.fork (.fork (leaf 25301680200) (leaf 23691116622)) (.fork (leaf 18859327572) (leaf 21543682132))) (.fork (.fork (leaf 23691165780) (leaf 25301778516)) (.fork (leaf 18859622520) (.fork (leaf 22483501176) (leaf 23691460728)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 11 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩,⟨(endpointC h 59 0 11 0 (by decide)),⟨(endpointC h 59 0 38 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 20341569134595))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (leaf 4276485))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 13745036271623))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 653673446877058981934644903940)) (.fork (leaf 18143619719177) (leaf 48933166587913))) (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (leaf 4210959)))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4309263) (leaf 4342031))) (.fork (.fork (leaf 79715733987337) (leaf 79716807745551)) (.fork (leaf 79720028971023) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 53331750035473) (leaf 4227345)))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)))))) (.fork (.fork (.fork (.fork (leaf 48933971894293) (leaf 4342037)) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 31339772583959) (leaf 4325655)))) (.fork (.fork (.fork (leaf 48932092846089) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (leaf 85218258313243)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243741)) (.fork (leaf 4325661) (.fork (leaf 4374813) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 708149458509379421723259224078) (leaf 4260127))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 53328528777233) (leaf 53330676293661))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 70925010083873))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 30239724199943)) (.fork (leaf 56628540203047) (leaf 727958917284696616160911966214)))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 34638307647527)) (.fork (leaf 4210983) (leaf 4358439))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95111849812011))))) (.fork (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 4210991)) (.fork (leaf 4358447) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 31339772813363) (leaf 64324987412501))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))))) (.fork (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)) (.fork (leaf 4227381) (leaf 4243765))) (.fork (.fork (leaf 30239992635415) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)) (.fork (leaf 4210999) (leaf 4358455))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558553) (leaf 66524816023607)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 66524279119897))) (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705591) (leaf 69823216705583))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 70927023349823)))) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4374849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 46734412128261) (leaf 55530505150469))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807)))))) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 4260167) (leaf 57729259986953)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))) (.fork (.fork (leaf 66527500640329) (leaf 4276553)) (.fork (leaf 4342089) (.fork (leaf 50033081294923) (leaf 58829174317131)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 44535523156043) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4391243) (leaf 51132458688581)))) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 61029271330891)) (.fork (leaf 61028197556239) (leaf 61029271330831))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)))) (.fork (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 4260175) (leaf 4309327))) (.fork (.fork (leaf 4391247) (leaf 44535523156041)) (.fork (leaf 53331750412365) (.fork (leaf 62127843434573) (leaf 44535523155985))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 62128917192783) (leaf 53331750412305))) (.fork (.fork (leaf 62127843434513) (leaf 53331750395977)) (.fork (leaf 62127843418185) (leaf 44535388905489)))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 51132995510293) (leaf 64327672045589)))))) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661))) (.fork (.fork (leaf 66528305946709) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 53332287348809)))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 48933972287513) (leaf 66526426865689)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (leaf 53332555767885))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))))) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 861672762837914890463374573596)) (.fork (leaf 70926889394269) (leaf 4391261))) (.fork (.fork (leaf 53332690034767) (leaf 69825498701915)) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (leaf 70927023611999))) (.fork (.fork (leaf 53332689952801) (leaf 53332555735073)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))))))) (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801482793059) (leaf 124801751228515))) (.fork (.fork (leaf 124802288099427) (leaf 124802288115811)) (.fork (leaf 124801482776611) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708)) (.fork (leaf 4358501) (leaf 61029942616163)))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65427854876711)) (.fork (leaf 886434585716887172541300916262) (leaf 4391271))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 66527500755017) (.fork (leaf 66528037642341) (leaf 62129454227529))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 891386950410702958152473182248) (leaf 891386950115555052973120356392))) (.fork (.fork (leaf 70926621089897) (leaf 4227433)) (.fork (leaf 4260201) (leaf 67627415068771)))) (.fork (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 59930162339885))))) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438324303) (leaf 69826438324271)))) (.fork (.fork (.fork (leaf 69826438291535) (leaf 61029808201775)) (.fork (leaf 69826438094895) (leaf 70927023743087))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))))) (.fork (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4276597)) (.fork (leaf 69827109511283) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279095) (leaf 69826975162423)))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 70927023808631)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4301323)) (.fork (leaf 4358521) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (leaf 69827243630683))) (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 70927023825015)) (.fork (leaf 70927023824959) (leaf 69827243729007))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (leaf 69827243532351)))) (.fork (.fork (.fork (leaf 69826975227967) (leaf 69826975096895)) (.fork (leaf 69826438225983) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023841345))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590881) (leaf 70926889525345)))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 89619258433539) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268)) (.fork (leaf 4571525) (leaf 78624276406403))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 110510650499207) (leaf 110510650499205))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509498214958530568) (leaf 970595771292620742025836265480)) (.fork (leaf 4424073) (leaf 4456841))) (.fork (.fork (leaf 4473225) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 114912857825423) (leaf 4489615)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 1000309959160538700495509815316) (.fork (leaf 134704470073493) (leaf 4424085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 118209782145159) (leaf 135804115935383))) (.fork (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 1020129090227928585098253926428) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 88521357615247)) (.fork (leaf 105014166282395) (leaf 122606352326811))) (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 106113677910161) (leaf 106113677893777)))) (.fork (.fork (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936)) (.fork (leaf 1030033819615609698666218192928) (leaf 1030033818471898054197563752480))) (.fork (.fork (leaf 4424097) (leaf 4489633)) (.fork (leaf 4522401) (.fork (leaf 4538785) (leaf 4571553)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 100617059360903)) (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902)))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 4456871)) (.fork (leaf 4555175) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4506027) (.fork (leaf 97318390292525) (leaf 95119232770093)))))) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4424109) (leaf 4506029)) (.fork (leaf 4555181) (.fork (leaf 131404458746027) (leaf 131403384938639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 4489647)) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 4473269) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))) (.fork (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 106115288719541) (leaf 136901614297269))) (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 141303955857593) (.fork (leaf 105015911211163) (leaf 138001528610971))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (leaf 106115691405487)))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (leaf 105015911309487))) (.fork (.fork (leaf 105015642808479) (leaf 1104319288879598739917588643902)) (.fork (leaf 4456895) (leaf 4489663))))) (.fork (.fork (.fork (.fork (leaf 141300197744825) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4571585)))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 114912724066501)) (.fork (leaf 119311307448517) (leaf 121510330736837))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 127008023109831)))) (.fork (.fork (.fork (leaf 122609976598727) (leaf 110514274869385)) (.fork (leaf 128107668906181) (leaf 119310502109321))) (.fork (.fork (leaf 128106595131529) (leaf 128107132035209)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800)))))) (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (leaf 136904835801289))) (.fork (.fork (leaf 4473289) (leaf 4587977)) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690)) (.fork (leaf 114912858317003) (leaf 4407755))) (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 131406606491851)))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 131405532717199)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)))))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 114912858317001)) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (leaf 132505178579145)))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 133605092925651))) (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4522451)) (.fork (leaf 4587987) (.fork (leaf 121510330785989) (leaf 121510330671189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399)) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 122610245001371)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 1178586625400023222798062420060)) (.fork (leaf 4424157) (leaf 4563499)))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 131407143526567)) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296)) (.fork (leaf 141303956250857) (leaf 4424169))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 131407411962027) (leaf 138004481728715))))) (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 130307900154029) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 132507192058063))) (.fork (.fork (leaf 132507191861423) (leaf 131407411798191)) (.fork (leaf 131407143362735) (.fork (leaf 1223161534422098876556561989742) (leaf 4456943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 138005152948451))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 136905641320661)))))) (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 141304224751861) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 136904835801273)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4497955) (leaf 139105067229403)))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163771))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 1257824460501553204927940493436)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4522493))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751809) (leaf 141304224686273)))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 1267728283084220669928156954752)) (.fork (leaf 1267728283084220674327277469824) (leaf 4588033))) (.fork (.fork (leaf 1089541) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1515577) (leaf 1531963)))) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 1728595) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 137998441078801) (.fork (leaf 138000991215671) (leaf 138003004481621))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11677319179))) (.fork (.fork (leaf 12214255627) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 11275493416) (leaf 92369177608216)) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (.fork (leaf 11677319203) (leaf 12080021539)) (.fork (leaf 12214255651) (.fork (leaf 12885426211) (leaf 12886237248)))))) (.fork (.fork (.fork (.fork (leaf 16912769148) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (.fork (leaf 105564391079976) (leaf 11274838056)) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 100067235512366) (leaf 105564793733166))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 136355548954736) (leaf 2301963)))) (.fork (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2629643) (leaf 2727947))) (.fork (.fork (leaf 2744331) (leaf 2891787)) (.fork (leaf 2891915) (.fork (leaf 3022859) (leaf 3088395)))))) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3530891)) (.fork (leaf 4071563) (leaf 24764350480))) (.fork (.fork (leaf 2301987) (leaf 2482211)) (.fork (leaf 2531363) (leaf 2629667)))) (.fork (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3088419))) (.fork (.fork (leaf 3514531) (leaf 3530915)) (.fork (leaf 4071587) (.fork (leaf 4169763) (leaf 4169891)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17516789800) (leaf 18322096168)) (.fork (leaf 18858967080) (leaf 19127402536))) (.fork (.fork (leaf 19261620264) (leaf 20335362088)) (.fork (leaf 20738015272) (leaf 20872233000)))) (.fork (.fork (.fork (leaf 21543321640) (leaf 22080192552)) (.fork (leaf 22348628008) (leaf 22482845736))) (.fork (.fork (leaf 22885498920) (leaf 23690805288)) (.fork (leaf 24764547112) (.fork (leaf 25301418024) (leaf 25569853480)))))) (.fork (.fork (.fork (.fork (leaf 25704071208) (leaf 26912030760)) (.fork (leaf 28791078952) (leaf 28925296680))) (.fork (.fork (leaf 29327949864) (leaf 29462167592)) (.fork (leaf 30133256232) (leaf 30670127144)))) (.fork (.fork (.fork (leaf 30938562600) (leaf 31072780328)) (.fork (leaf 31475433512) (leaf 31609651240))) (.fork (.fork (leaf 33354481704) (leaf 33891352616)) (.fork (leaf 34159788072) (.fork (leaf 18859016238) (leaf 23690854446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301467182) (leaf 23690919990)) (.fork (leaf 24764661814) (leaf 17516986432))) (.fork (.fork (leaf 18859163712) (leaf 20872429632)) (.fork (leaf 22483042368) (leaf 23691001920)))) (.fork (.fork (.fork (leaf 25301614656) (leaf 25704267840)) (.fork (leaf 30670323776) (leaf 31072976960))) (.fork (.fork (leaf 31609847872) (leaf 34159984704)) (.fork (leaf 2302019) (.fork (leaf 2482243) (leaf 2531395)))))) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2695235)) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3088451) (leaf 3530947)) (.fork (leaf 3776707) (leaf 4169923)))) (.fork (.fork (.fork (leaf 25301680200) (leaf 23691116622)) (.fork (leaf 18859327572) (leaf 21543682132))) (.fork (.fork (leaf 23691165780) (leaf 25301778516)) (.fork (leaf 18859622520) (.fork (leaf 22483501176) (leaf 23691460728))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,249914984625695158228834904699001540620,26611551472501694385986224773140494,3644649027684030516660369002511,186104251986542214890497141950568992784,186104251986539797038821883895200616466,204715715923834479875035254791665913877,22717804197570936019325552790081562,2795589178279578608743152335584827031729545696354209435678,42512821916204311943080085215842335,32886730854116157514563312765433374896712696565801,25151990491887668129870123727786031,334986226631124635566015799560618381361,13470597561010530488816491844017154292746227764,22068687851214777970012097658523706,233962301564917945434038904101108486204,204715716399240931661029344854877540414,180781498580256658232740009300354928705,43567269502090665129625028923592771,244597423595527730689204753130610757701,180786691055414826935007800800579948616,180786691055417244786286724495748370506,3169205089899514502266808701003,334986226631124635566015735788138664012,3644650234838908657026756776015,3644650234838908665822849798227,337644682622678749505226878858565652569,2765985238665621959419466316736701247262811,24989711405599679413259709092335709,42269670743487100654289191162679394,29856974738307892383682901658996835,146314006630,139865002087,142013272174,3644632100508856551023087980657,142011240562,3288099320137791868688260272244,3288099321908733349556975439989,30506011848043778176203174583111799,3268289863133344097525284802680,26854801702185222375792807223038074,303083537579696611855188474320744878204,249914984615784381850534671952799076478,233962301564954213651349200758264303746,2206991148294064896001969964121238533673771585601999573126,39674790119581311752153971198857352,3169281252668872079474821173385,25962752021863400093065534578921612,25962752094399687139706233443356813,265862232723678548598829126245079847056,3169205088866370713557492830356,26936109646286007343011323707789463,186104252075671479867369263687937560728,43162096766047774152942870219264153,186104251986539797038821883895201075354,751328401830199965595201289394025873053751355124289691,43242750948432238402841872903016607,1676988604278473241580881439276315462733984,180786690857339584946068513693184037025,3723878398533908730527130325165,37889938074459964754846613085687984,265862476172014914599720371986606067889,22068687928586473165191941049422002,285803329829594543882776625237187825843,212690516010896621932307325074059301050,25962722349988821341376621411569853,244597423605431250413191978365706735810,265862395022569459364472591800288678083,32454242362093741088905258800255174,2341300877963929563555027474510490168103111,724429103592760930810884941663036444392022799853818059,4912455596463784758257670164685,2911758289621937579575088451790,25962682735907564155164629111148752,4437082994599965164110731022547,652578758135506789800385801693572528914920876331503829,180786691213871151963536491380830638294,2341300881777161219535163002771723456516311,149533593816,244597423595537402833829644264231375067,25962752089563983807211123655053533,41657524977320113908159717963498964063937754140898,122047429718497046194311240301905140033911867412711,3961659608259324773984574607594,253903155380969617994779996591278756075,42594189297145527381072347183255789,35374632025900666463176820036079855,244591987919657472650655796081387278576,2504646385162247045344412018594736892186867,2177945404801393765991652593900755492540663,32778473668930289380422941205074168,4575714140242945341170752360697,4912455596463820795857493037306,29856974723800339286011030179057915,244588337076025290608459886472533020924,370205737639938783449907585827650932989,329669314529127012267078770800868200702,44542568424457712653901311507501312,41945152189828673927506035142103297,372204367044940739490769006057225261316,3410846323653959661689171095856844821990675454692523277079585299370249,3268289863133308068728265838859,40242687689799242288995239051301134,200727545010068633427437175704557555985,364888825656799119958292357586529554707,1376997623410690678515672364753467167166164705389056280,2911758290802529200292499755289,233962301564954213651421278145123488027,30506011848043777671793419247849756,233962302485982816232872466982086414621,1916619174420104918231852760711298420085022,26611551472501694331934218119287071,29856974723799453788243500499112225,200727545178486508832921899181491556643,2674044785497858175912212893988,904031575804392245143645056591249485087655456158093606,253903155380969617994779963607809233191,233962301564917944991317048545599983913,24502874146735860711267074377716010,281147461922349419965352512788867846445,244597423595537402833757533893366812974,277161725224587245070889657044823183664,380176407275923842260080016913644009504578146004177203,180786690887057403723516010550748516660,1807715528375983369304425462182401990365494,362232316954821860936733308902765236536,30506011848043778158188776342065467,206045106109543777467506061348937240893,32453915510862602248077773164024127,42837340469862738669863241236418885,43486615319706200879726026239840582,364226158948499234746089019493185753419,366884614940069066491896633613746442572,45110475893359959425771834543509841,45434994447018386152554990564086098,138791063891,138791326036,138790015317,138790801750,138791981399,41944676733798531495709248820711768,41944914447302065171209562179834201,139865788762,42269195287456958222492404841288027,145238626652,145238757725,359571913673659456466677129345408176478,359573860963252029190925694782204547423,146312368480,362230369665229288212484743465968865633,140937826659,140939399524,140940841317,42593713841115384949275560861864294,142013337959,142014452072,42918232394773811676058716882440553,143087669610,143085310315,143086883180,143085048173,143084982639,143085179248,144159052145,144158790002,144160362869,147385389430,147386438007,147386044792,147383947641,147384340858,148461097339,367547281648368951704099971707090243965,44867086978116139380684467528077694,44867007691916920606535985130705279,149532217728,370207684929531356174156151264447304065,150607008130,150605959555,372864193631508615195715199948211622277,372866140921101187919963765385007993222,42594367514562262008261894023057799,43243404621879115461828206064210312,43567923175537542188611362084786569,111665861431691405122957699513307009418,127616597381139409817474135336864092555,42837994143311386508185462827782540,42270086674409139736314939791774093,43568160889042846643447563874079118,111667808780722022333015724340992676239,42188976845453308407842385458303376,111667971059808310026584433974321811857,43163225779453746131677400647471506,43487764142570948211683791339721107,45515668438861625791706024665813396,43812183745658419133560577319637397,44461220852975272587126889360789910,43812342201985809133755960339599767,19148456740462739700920832449974680,45110416416619516040888584421904793,44867027501375695995801217406472602,156864157617870763630015519223218180507,45435014256477161523720047385776540,25963197756440607443559670334099869,26936753373896771997326899487871390,32778156756280232323072567029272991,37159692081219635016118158491750816,2537306182768594302271187770813936359969185,5031294213900534324130001359266,3644646608061341711345616720291,37159692081219339868212979138924964,29857420399139886651724736125899173,4555910727129671834804542804390,32291636424574613711617968346075559,3169281252668908119266956415400,3169281252668872081673844429225,4437086614293784211702045217194,4437010451524426632295009489323,30830500683885788332523516058833324,30830500677841897104213320446415277,3723878398533908730527935631790,3723878398533872701730916667823,3723878398533908756916214698416,5070913132336882679712627823025,5070913132336882697309109883314,3723869935610413541557664485811,3763492480381300689683561189812,3723878398533908756920510714293,2614616411532981747643557482934,3644650234838872628229737812407,4417277155518394959670354579896,2674044787859293618926168248761,216680227991626147812073671582868935098,4516285764802221305012859179451,4516285765982939033117443494332,4516285765982939033116906623421,4912455596463784758257938600382,29856974740725743914825768683082175,3307908780684068547398021353920,3307908780684086572792720855489,2753282622960706511864854680002,2733473164185317259833700913603,4991683760158784831759117455812,4991683760158820860556136419781,3248480404358026903089242706374,3248480404358026903088705835463,3446574989898129970780940669384,5031297842006212819711761977801,3882383085170482968103345066442,4991675297235325671585865273803,4991683760158820886948710453708,4991683760158820886944415486413,4991683760158820886948711502286,3565412399737351657696087249359,4516285765982939033117445460432,4575694797429831507103957062097,4575714142308998702820923478482,4516266421989107470946063880659,215350837716757361801984392577199215060,3565402728330794740662689599957,3288099321908733349558586053078,4555885338949590164649665761751,4555904681762703998716461060568,4555904683533645479585176228313,3684259481425906158219733635546,4575714142308998702820921643483,4575714142308998702819847901660,4575714142308980677426222141917,4912455596463820795851050586590,4912437462133768681051288768991,4892646137688395506226247963104,4120135278462438790265752261089,4120135278462438794664872776162,280485769175762097949789580204547707363,4120135273887592216790255014372,3882421773158037992859834126821,4714346501600092891192249684454,4833217761362263787724288037351,4120135278462438794663798772200,4437086614293820249297305211369,4437086614293820249295157203434,3169281252668908119269104423403,3644650234838908665829293298156,3644650234838908665829292249581,3307908780684086572791647113710,3307908780684086572792722690543,2674006099871630507778622296560,4555904683533591429792578015729,4555904683533645479586786841074,4555904683533645479586788676083,3248480404358026903089244672500,3248461060364195340917863092725,3248480404357900795702069694966,280485769175771769356346497237945356791,28559851264043388645279596993843704,41216362206317068411627154429088249,29856826167367962444069992995918330,28559851265248772635984480359682555,3644649025913053013600563106300,40242687689799242252902669551702525,26936159182022499016046890506031614,36348613544294680262278551577203199]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 186259777693280810767486559521555277010873815244494676006584247149220226896507464252308715495903097280959374696313365981556348386927455227568177031976292905443995422293900628040866971746939886765295423959319107743148284126928954980242304856041608107455954631440777273628463385615697830935751264260928272319565598683707918866446857181459086735261033562261769182063040962608448979717736717857153388282628793532611740158151851045035576059608109514346148437989419185328485010287697796189678885069130876940722854989485023204447345635500752651470627043811068143222647375538396975576692143762698907500174746901843030361002462340052709771043712269323477473314233717812507565909216922257782273355312762081011782236114715644648106803939354198006549201407504378872962092296567349697906343064840122719617857179345192620282055483405085307592341008282679010324496311708851914049851998504050907296322176986201440823616896388106398626451574831562728217252717168345761452375571353108809960002035086465860302133199378587350480725327359759189115983750612334296761811504964869140364067256630741549221358797671781147940338505531351231657253676139927774510508144130266581497553458349148976582687913721692724661646105843170575717124256533028262575706056709875296514477290046961791986977116161159729529912465659731700932097278983291911023592513568201335914789552514719134329941062811929114399012176310192220649594960140214408938089217365775455010261532461748837911033856410178030256075685259965579643941314884603624651412394836763903435251605434866119423696271901766277563904566804794840290320958536577571140133588185702416863302509641528977000461496402097283774360597715121278227145292652182854096693944954673643159288107069746866325932757739886688043582468760066600679606958723417768535305580802087898089505364462437010235489101560436176358547212753256451445446642900008511409547675268168384341047416804217153844235270806322357468234762275401574532183075430530037412796656611446632251337922903803379842216336009234379362658386815305486808640905926949993647303277252473050374575257159943165354929402629518286471054813725814671498116345494707863536716804716371807225390984205580801179105874910861473892830184903736733004794422652678878505583993732593197416857934408950583321391205717450957301400195757972648246675344703072211032012849097181153302894575713058733589242959440891476886757654000955142911543469529976682024783053836502017267552372492408231477649016467480524541305940322179661300587622271974186871154432795402058887049791606731491323709504381858773979936718939740810910620087244125268944020689377138522383046634898779263181859287201241675553053382699448391680255442807469032128763924305114201372361704842209044654957832249937447500226536380091462462612515411914680389350085456984686969099225474263185841548613027724349289462436761659854475746000720638084944316678400917463041906487287136488193856521963249569859479900773474394622225020470889487547587299670223505799377076028736286362887622642207417847630898023724291038960665579152317077766109970509919775243141620042514833864423571405512624483411802716581803466195274711585935123771252782998503310481546829057849616778256630369632931859234523727020347178504289059927108978593144691920405631618917079933403949327130937793016506200358580497329543096343440296938133706234864621280316741689274995551384404801196221980185319436772799347120911266811647914382754132173625530403083100340312451347907315312454225266500191990057647479749106184496665481211276834116562143183474772503541295590908063761776004641127336590474701883139916546190811930679547521384056973658796411830018860880060735207025337788277578560885188232514185295996775616624621025908712257919619400820627481439985006229343103113565777922673128162594136147231465520988883263281888188440504032890017941840904984635862728378421777008378666230565457873049100654206581562947579174782002495138098046357179128805915222913773155779794301199793622768582162149810134590787127883693259574645199498347952652566590404712069914056693580262171673173537027381228109893595045060766984126556623662796253329554804876607989507326986770744144158205581612652567210090498264773389606586166231271544846424678868549305817994375014322135641550626135033689317993586592756171485521315450666579186720494226949622517375661509985357005557867534922734805999813110)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [29856974723799454148540266781774336,29856974740725743464459209144701441,305742966938750860027394045238614331906,265862394982951749853871815225852301827,29856964829951874714095794441851396,40242836246231324739633639013782021,41216391921713714539212265485668870,220665883688486002845391156707193164295,30506011848043778176238358955201032,29858083935000943687647064321692169,36997502145959059064354061806735884,28559851265248772581947881634042383,26611551472501989533895802172477971,999812544253998590460794385441513639343217746919920148,5110351897358949323736796631575,29856964820279139505146324918506011,265862394982955378107340423002442961437,28559851377683448706738262461387295,36347989618887365047954577283879460,36347989610424589072672802137444903,30830976061325863755319075576910377,29856974740727514964384231824331308,29856974723800339718400574065513006,30506011840787714159041206554366512,36997412993724048735567014506140211,37321812696675042520708286523019829,36997244631460116396829827500610102,30830530399283615249872336041447992,37321812696675042628810070742700602,372203474579307724337596985681841820220,3479275619725248328983523385117586881175982654,3308021213146746178520289317439,212690516020836410021178806148493480514,30506011848043777960030392469328452,24442994367444064169757751962836030959159349829,233962301564954213651421258353375973959,3961659608259324773984574411336,2989173914187913686821388671346466608124489,36348613544293942338457013966606925,84046469741204491001260890444789274083860124275279,3054508128636733871806356595973366104724049,3410846322047021617430179749737539783993186429767217830281953636782676,233962301564954217193286221088143970902,26773880095735248403402004212552280,233962301564917944105729211220783796828,26936109645077081523396694264648286,8141604095638547892120304075643675190909192072249525736036,2068999877609126981555367684919829447742053,40891873368057206489985562741314150,3644777174263631538332431290983,204715715834672574343773432228915319402,2918337352985941592883281858904180409832043,348265037206907844846912664000298029677,3288099320875715681430851162734,43486476661956663344217073532375663,41216391921715633288841700593537649,37159860451945310204367207345001076,285803329859305104825625751834766807669,233962301564951795799709984695933473398,10544832519685995402344480995411874415589267173789083832953,36997581374121130480728698708562554,372204042546194121397460360335843201660,32453905642403350847595833979310718,81853815860908185787200928598771494841426457662081,372203474559489802933572223882201469571,4991680133381362016668612301446,4728248039213607473803321072649480717419745927,265862476172013705378482625205320028808,37322139518890485843187749662102154,1481023850745019875295676635358312045744779,253903155390880392306648525745857991309,5031294214637899650934769095312,3666789717468756055520180534594975302442822852179804280407148453794453,81853815828229114942891589982242510024677830955670,757350158322919519759020568941159064357667537438380696,4575714142308980684023291908762,353595011675925481313622101479824364187,4991683760158820886940388954781,233962301564954213651421275947709502110,41216391921715633288755936536466079,37321971167507623768772758745551520,268521256295882975676298745870455935649,285803329839493228493781202322612228770,36348613616830967308897256181633700,36348613616830967416983647238525606,24487345372134613332533309217520347473809511079,36348613544294680244259755021210280,1644360053834124907878527572519464380863146,30506011840789780032247875438809771,233962301564946960096377471987784618669,5934523216631852867493776841628805816339750472328393527983,30506011840789780518643240049316528,4555925234239507208155616023218,4516285765835455165716335202996,212690516020836418285482280756957942453,36348613544294532688325962169225911,40242836246231619437187652528804537,233962301257902770176578692055997321915,337644682622688423272516633379289797308,4912455596463820727671933407935,36348613611995263976402144514282177,22068687851214777970012093631697602,2373971972710137065860343428173843142415043,200727545010089187232423986059018801860,5031294213900534264751002129093,40242836246231324307301269463536326,40891873363220617479517355325952712,40242806545342526317202417183527626,26611393006504373730557868005102283,40891804032532165086738498650346188,3723877189607836898926196953805,3248480404358008888690196353743,88431287059663199562113333663126607758584455467728,5476929649892202222477537252049,5345964100589470054162773361620868134519309410677877379795,99064255188,19148842992262549350840910433325782,233962301535226727747097546739365712599,446096283949101959950209754,20528264743312024857251406316573404,26611551472501694385977413647635166,52093929536524157817570,138253991962742876746046859520825103076,700481302603528408208192407732004648491988107755000549,2337505251030925999026462626536,289791500535351403848500148974770361066,26449272401930184010181749831209707,236968727547448260767086522290024252662352056466834517009813836528,28559851264039846780347651235779314,233962301555014424824607943530302182134,233962301555014424824607943539160552183,446104400660633770826765048,2814900155290158316873581431276759979201273,289791500535351403996074101564446774011,9024387452232821558911250618473614195940164889310489744128,2983740694511902496471218740731690876146438,79197344519,180791640716103037802978328794078909193,34238985495088146722386423364817674,615378959296248039395660557,40242836255903469112283620210807567,249905249059174629048298761330619093779,269408099157023010857464874322448136472502234062623509,337644682622696886934710375181049500438,3644641772358171363418626855704,29857420391886331842123347839521562,3836087548218650282393803440915119821295817500,25962128096455789640779783964758814,285803329829580036330057194135986017056,40891873368057206489989958640243492,40242836260739172444772137492321061,36348583901434321181318742463746855,204715715923878005484186006542571311912,25962752096817538851017280993006378,212686865177196978851373818865549480747,200727545634048443732645679314963469101,3644650234838908665820970750767,60628364239798116763750685446144262895695402253311541563103049501044380469,36997502145959059028320866741261110,25962752096817538850997489246409528,40242687689799242252957645939315514,30506011840789780536655439535543099,180786690857339584946068513695331816254,22068687852419423748623281525494594,186105550694623256468994486612605014852,877110176003554890745426379573990777148318206278266233903925793609,186105550694583357637068373973730071370,3723877189608053087101741962060,372203474579310141894088338353777873742,634619825213125159822314652852339932844886844304003920,4437078158896686718790319641429,3723869935610413561348873786203,29856964829951874786206165037912924,1287202962679106736687261877917840783126101621098419037,13437579476150277656680970258618055499670961868797834564449,37322139546697403061859105378800483,16415090826825700055800632573809323406120719204,3723878398533908730527935533928,3644650234838872628229469377386,30506011848043778176200975827374955,353584951580955029456525739244800512877,353584951561122601090581810463697343344,25962752089563983933305310782460785,186104251956814728986137381747525161842,40242836246231619959664587495084915,269408099157033899893044085076450046244453651451057013,186105550694583357489494421383516787576,37321961263987309521768161523143546,81853949806954124494909965543443696090845403157372,26611551472501694331934220267066237,32453885800303577860326058170487681,186105550694583355275740995360062182274,309729758638744421663963350929434219395,30506011848044368562078928765490053,350936555684355638941192705867319153543,25962742176372263093350481607529352,40891873368057206742228926537700233,29856974740725743986942745207378826,36348613611995264102518327780742027,41216391921714895004714603023602572,354245183993957794326849152608494523278,180789044280397931634582743388680098704,40891804034951787901624815785350033,289791906767859638938543304787067802517,29856964829951874786153388748280726,40242836246230733993472114470327191,43484089617517742749910672974078077134029203805083,22124680539817591831485038769703506774580433820,25962752096817538760938691644265374,4555904683533627465186666746784,36997412994933269685059215350305697,2983740694674241011134352925377895828034467,1377018815095212671564847581162046186099149934054970276,212690516010925636152086164764332397477,37322020685109933053746711951348649,3307908780684068547398826660779,25962742176372263003291684005385133,244588337076025294150126596262206149550,50825570876210326875584870953552452867244914655229756619101103,37322139518890338269224164869575602,212686864563100137711684613937781183411,354245183993957793293813470082250150837,1524576671290116034924754672638283259057079,180786691055417244786286724494137725880,41468604950067456086972,30262246515598703007015945439089597,233962301564917944991317048532981879743,455767690506018993347859394,4912455596463262281318677255107,26611551472500956462171267321205700,521071823092159946442413000,25962752021862366931282220647486410,30506011840789780320504644432991179,29856964820279730161315023364264909,233962301555033768375591571344690516942,233962301555033768375573541551139197903,29856964820279139865504664390112208,29856964820280025435358374872519633,244591987909753951450929009756027130834,1524576671290026900823926876047845477782484,253903155390880393044860584262595711958,233962301564954213651295159763369726935,1524576671290353720625502893861996663083993,233962301564917944548451073376585028570,233962301564954213651421278132237013980,29857420400348812579478538015904733,30506011848043777960030392468411358,233962301564954213651421278145392120799,4991675296496897394107794232291,22068687851210498055109441380160484,2177954044864248418350395662832740449391590,40891804034951787901631408023180263,40891873363218994166102640828257256,233962301564954213651187057966533350377,233962301564951795799818071074105234411,40891873363218994166107038874833900,8653603923711966051396631401469092670838412270,285803330275256584802972368088396665839,311059554472671179879322269063951553520,30506011848043777960050183677711345,37484250250168539914656309943145459,233962301564954213651331188547771995124,30506011845625926320820924791428085,3723877189607710771739761480694,233962301564951795799655915099240567799,4912455596463820795849171538937,30994037522091017587401644041540603,40242806535669791036232736749163516,28559851261621995177147189905331198,904040344814216246511890287541567807235314452946686975]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4545047698724694802702469137374022811220292211316829616346540372262735700349897680853236320460129079502245950905528391118871123948091983228343168245851356298966764024197811630357671851468139183635336584121664036660779604046341031985992570644611043622391818128724697178388256306716887059729001301380809753890055332840020580217338839954437905267694788459119335191615537054394915509656340660531652108817152801600578327601457775102337633771949555364310441841857203330969660318250563217936956660324694407894288792190132319567284343355020543745960717879120761494829917094265297122742729395119497969957406101019928806160389067514680243159376162502813934381893324864773162090411901281467741239868768384046967860553303889298783684186094847589903877330734824733895615246578666154051176710508765982815667990697617511578959523853080016790560808578514831721888730297636159803704366139685271011610214671156988895361965212197473098635961384215643225243155171169866393974826109804839097664921015385502489028511450162236518155789304876235784036919074763550782683138300625015751593163004117461300869023941512169020534062210506460489236885581891199528137717160334206549682441842316616535151599985091915136575755510750414003791779851090169045306072941477547208923870045400166414600902666132806846375862413584296847766385451599256589282479779800884859442989922745601712841579338667473968787996449056688242064644995410685176159617486352558099329292225244863020145151332824241157786072941817675690770629062779922648530250996193056505357130034440333334147099143351605220032045588890112624595701460830782319253022190323672471406993867195969435674201140778796392451609099023962595410128262848646392777032240810270088534756179444427596741039551939172275819758848239933626548702242689092769465923551694921770957832929506866878308897784956513153600977140484103498924743622816695048876516319038982154336874850113876018682613103170309816749395879950699728642489393316129547643887679091366020231440408387657899907423920231452599426824871070779419636927778411630125347230649779489300226140951070961762653854215925034936562250099558709605569158560015685800239855867694313808114007256410888218721521847193788683343717071360487323598475374501017642479822847648727704218951785999130968923871281324219529603153654478874780525794595918884886257753260452722419303039943053864687703095142900437984590487350691082665733474677389900792236100633584371470123621861269075250132196295639263099448832781222079426021289751372827428391855423776514086642442089642845308290029273817475760674379260957638388190061330679200820813946907481148123263610468069439798222571067673928677735177371184198391446379325258500865138672426085047667395789919115189046889491383291544271422050583139171569667213474611030816037736442218498771386104060104402652938132901801784316834724995795520603725189886670019262576478441989790491523157673800447099211818547535251409611983066814080260495038640298012305965643999304926571255373618722869923876283651393016903009750154887206186100476294834063419903984212844507534218529391597035819209069683152577972383457358880394091293659979829924814496407372600946964679303849003157512109179647601717620579715084878904841728067082369503974424825141499833693827870681324900498587085565318220950368785512482110222351201161898893942314152931999117709215788010208200024435398702293999064545905475252358758396788101654402029887350127153015534871912364643566561472750119639286387725884668701007223678452974018644774011077917857805719448007221613811144415435937713914285363963780388378999830302542465026345249129359051952716095119646513414371890929296176474858021891975193573068622041181579945394821858826351344018268863856133069804994972159503485426803562311433559555309908281585475597517993903404026824069477554958540973162762251470220662770987777997679420883786862140709104771914854500726658995436110248707827210021529916456671810786842576597766048176333989631828729063990569901442353805606508394748545632452817999863638330215085644620837110169113806890433066873035477323181345620746)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [253903155390880393487528398838243988482,233962301564954213651349200745378911235,233962301564954213651349202946281673732,40242836246230734389795478748697607,233962301564954217193286192484198159368,904040344814216246511890287541567807235314452946588681,29856974723800044570442618959860746,3169272790188170816862733472780,3169243775968373949579543352337,351586728002387961548005855961689461779,265862394982954168886372903193915429913,4912451970867007538901256016924,30830530399281401352353118770598942,25962722349988821341376621411341343,4912447133983083493446827643937,34888101777375073651259213396513826,2341300877396022094652780702639967132095523,265862475835275876673440246468148991013,3169280052597579674625787073579,212690516010925636151978058582066205740,40891804032532165068693313815286830,35537218121317955232211248051065904,28559851265248772599962280142050354,351586728002387962581041538487933834292,3005518766157131537059517155118578931078200,218001829662727834746766376423557010489,1774997241655212254364048418374820850406466,36348613616830967290882857672152132,3049095516132774056459739129932759820211269,36997581374121425610610668426499142,186104251986504738041974677508349727818,233962301564954213651421278147269629003,22068687892318255800852101250421836,265862476172035466043487901105787507795,303082807254484881893733984622384092244,4536115777825355249546074100821,54455112777958980424790,37159692092101738334143883918808151,21905774882800077508576728058008665,23853123972656866553195402505589850,21905457970150020451226353882207323,26936753379942138965160789619938398,3644649025912980896623501022303,3644649027684030461684249826400,4437086614293694133112160031841,25963197755239945819331059543708770,3169280050826692261144004301924,25963197755239945819309065552827493,4437082994599965161911707767910,186105550694583357637068373973730464871,186105550694583357637068373973193200744,186105550694583357637068351982960645225,186105550694583357194346516204700832875,3644649025913052998207131882604,5268813058533514346204580942957,5199430377267353556949168985198,5546266388730122256313482351728,5318301638800411886760642352241,5159845313771883211573554451570,5229169955971864506967905408115,5348166961139943741889718916212,5556111869978225804651614344309,5149944211604387308210647143542,28559851265248772473837299709252730,4991680133381109777699910095995,85507971509219776392601612271973151630877286208636,29856974740725743968868964479964287,29856964829951874786153388479779968,28559851264042208053658877703492737,3723874771756197669658719720578,3723877189607836898917606003843,3723877190198438927662693782660,29856964820279730161315023095764101,1524576671290116032506902997380227890680966,15577564092362419610404890259657863,13630452741397639578954853943252104,13630690450064289276280745505461385,13630710259522769481598800824308874,30506011848043777959997407119578251,2003795266946496588842850655980383863051405,1524576671289997175756021765498287478281358,22068687872975737888951016173573263,2003795266946496588841817638312256127669392,724429103592755476988986430831458377816360688599438481,652583508372738043721041670119734879702050942634693778,5308116408388396331776202835703656451886126227,1652315302386369409831371695187329837703700000386847894,993848156205877428237179536917616913653569662451258519,1676260544721728074391595157167801099542558120644514969,447606166683197760683615782468577704922341420401486074406953391258,55635704398676391728284,26773830569670458164952863059580062,44867007741484650152229848714679455,3169280052007283877461758481569,26611363294734209913816903898600615,233962301257901561250759077438902244521,212690516010896621932307325074059072682,1053717844979177208324426795761812552790788022872183979,3644649025912530536666133599405,26773880087272767395863820668867758,43486654931369753568252011012920496,26936159162678652884555691091956914,28559851264042208053654481267594421,26611551472500956498200064340235448,29856905399157844589200000361731259,305890850043459838516925629,12489332091207900074441579769847940669023360190,1524576671290353720620780293174347765552321,26611551490636024402067829469484226,43242770778445114142980012639425731,233962301564951795799818077685403882692,1595404420911676969007388216165292910117578776242132167,2765985240045113053244734040914617091495113,252696047134381388898505930,128985013372486030606251188465589777761496289350863,257530865491592501848708304,9991675835614252638611677436961386096025933014,244591987919657472651088220817162933463,43567457716127399983701145887610072,209168961829763779417871577,257530274673287620554134746,1524576671290353720623732042459717564601566,252696047728907117246289120,291381969212566821246604513,305890850151546229573817570,305890849232787716334425315,291386100670749782863779044,305893210506125332960253157,291381968509954701841929446,291381969104480430189712615,252695161690665850840028392,252695162213133985149883625,264785305961082206012314860,37159692092101738279995128829875437,284128119074916272807613678,209168962045936561531655408,286549216800670548753650931,286550102244386086812128500,243023164837912070457660661,276873678605426568644007158,329668097554835387813268009318616405239,17841690623902616971830258933687263543163360504,2177967334304589679117569692366547475502329,2482865656764828064956885972244093530805505,337644439194121615148981161748774262018,303082807244587407094082871253550765315,757350158322816061955856704400932932396917561352262916,2177944737590970139652135434584561814082821,329669314529129421411260260526320784646,2700651024622628261305703017355207245042951,2700641055169211530817395577773917920826632,20528264728801963452567350043481353,156867321990708179420038146287872513290,2482860339852874641898966304215595861939467,12132547401258887863985200816477437477809034508,2177924134394726651216483868052425634452750,2765985240045063535643162625703621126526223,2700651024622568840183817319102012087080210,307070978079090029669187969155220116755,329669314529091945006090234771340006676,81853949806954123034398198625312968703788457399575,15700944303434140832642411335209231974426219801,877087678478424838996661868266780425279191833096068511807498720538,337644682622688423272246417401647568155,7441682517603478193243251542450013872421003106626340220730658484655388,233962301564951799341646958827802236192,233962301564937288689946673336139388193,180786691213895330036846605238414873891,1481004571746467187767210688394810408146212,4437010450491282843585693619493,21905774922697433659117078279460134,2700641054682186082098605347225885021050151,30506011848043777960030401059263784,30830500683885788332490530710000937,4516285765540217175348414256427,212690516010925636151815924593944466732,1595471651057511637145781069908116348316134054427727149,233962301564946962457776897199837287726,33752148201164298551842643976754480,348271771580987055188166378730661352753,40242687687381390649757184340432179,2700651024622568802706674099068168559662389,29856974723800044570458016686970166,1481023845552534834158399017957915971818807,94768633145,29856905399157844138796057965860154,26611551483382469574447648922146107,40891873363218994112033057020745020,233962301555014423791446169010584720702,1921986594551649649267268345641602916652353,329668746621615791860731823087431193926,94768698695,183441333914373557670151563539707467080,212690516010915964745403122748622673225,4991683760158784831759117423947,25962742118342052648240021454493005,366315296692171233885787473,11062487347334487942603347811156493484757685593,1922051727291380289608230757603231918036322,1524576671290026886316964650653682076194148,6204293315465299296989838698373209000649394798991710098789,137755450531297043041078997288440426591106967377259,156867321842132405853503949265734341997,146231956501879062688350876400595768686,19148654842304490836573140475450735,19148773691801817150767305839613296,19148773684548262233079530791376241,19148773691802702594482843898090866,1377604600954465600630527540450673212790131,19554352551975701459364514024920436,146160913993657334263491145273350690002595043874165,146231956442449478321915320801214862710,20527908211742055820099352911943031,168164624139949414139468638927088522616,168165110917787155334476501436167624057,156202140085361327085023933682649666938,19148773690592891331152676664907131,1370952487040207941797264964041226583165344316340311420,160189824122226422720232889079523710333,168164624130039849196087534577138275710,156866754083246531466558134044578813311,110282106784482381763566646534065987686348224429853553621996932,24799713691945664208589636855254851417969792390,156867971027830007515902183610424497543,40323589484373032224980705496798601,156866754083206634257657282712816588171,16458891953818143569227199245614054489710499218,250576678352775726040422765672282723733,446097317110909466358945175,1640342679411986669969198155818250143541032762370954651,903431019538669296866732399723045017428290437167570552007228134813,13756446302243099661147470809235235903593956307460649391519,156865780468164434300679531381359121825,40891873368057206688117553503114659,24989711411647997950219589423764902,19148644931526489060664142936151463,1236051788613281025913432556341024137680297,3723877190198438932060203423148,2765985240045113061706181760548893579548077,19148773690588758755936268092446126,30506011848043778176170189234279856,30506011848043777617684252483950001,37484250264677715929505307776456114,299838397724321049574905267,30506001942105612037758934926005685,299849024616298723656603062,36347989615260735199092076455138744,40891873363218994148061854039774649,40891804034950016671893775145670074,301058984012027829259867579,186105550694579730859609530086205953470,45600675622578395649474,446104105512724192085251523,134831242885678234715287371766528706132179909973449,30506001937269170889504483959412171,2983763960869458464017171374538040177595852,2700646372324335988045296031164923158730189,2765983245229207163984780905374676432459215,40242806535670381890522439967315408,3049095515321428109974908623400760589424083,5486560503535783591158812091441884316251035092,2341300877963998888197227455792690379527637,1655301149383877421297759991084138260515146744354411990,7549502556810929727502226534994606865358818158009816346815526434248155,3016268536164266604342102009509224348615480805237666944477,30506011848043778176200983613019614,19472836635158570695597135255311839,281709381361361985115264481,13631047040878708231298012071335394,40891873363218994148061853771273699,112496207391879945482244676823769701351642450470757402611750372,92003064003245270397687779626907405855425665264475718798284261,19148654801192747477110099077764583,180786690877116401986188172019386979821,1219712917926566153612839406895568142243310,233962301564946960096539601562290132465,9024147946090807727622075473780297745745379743803032245747,2700649030780327557877041838779043719419380,13631047050551295379855556237071861,724429103592760930812832488799126463121595871928784374,127620492594212726163245535252710430201,426754503997075399563646458,249904843351555391124128105038241076731,127619924686783719355279736113265382910,249908494492306477236876066183944869375]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 18276924437753109109950062788373077005181348059831941651631095900891075175055656157548212575336361567927308745518130497177553326087951008585181807367979731981089881415171559124350194062329547858910707194873568536010292042396127818391436645875946657222644028480146012843604441029966140672129190255100080049561090155755810386142094267086854650732057703445193583708708662123097288896590498001618580886481034550972865930506107682012343112429612290712301155655234434127829945589583776958120177128760058028012681404501769881745029922346246608052284200019744518391033847576475193472926005004195139552303340913903603171202673861862125778573045490822544362879192651247156807700397143590307231687755741833487644523806051946885213461863842017481522573024591027204185712236726295332291077519781798825799097670871885748663523947467148218708943123805939700896444277300778947023136001129872372849748957970137719958622048211995463073414178417037879941208763598768356869635570950936533732512772075688473015464847898167610322943625324725777343380592731840179026203229158160406190905785105445911507273636007690180870953747831467912281284998667970829813735399118721130583378043726907670608000517276387437592673885471105437704388318786288585028830680960229326209317684992260943816330912617006768080814540533071509964401827118322425646543298117889880717560769271819365758718886202812702929774809930776362713513308788123485430314197764442071361927975442100698831144736785983242522851678807240683799616283645194103745432962651720672966750388503065729693095458858566482311179239394312780153679669266058812815243795048208033862680867451940082179094077632272158586961671513171134011023756564067151611630698818131632113417514353686277672149584444958574809163601322369776788887009806596438896663204328617860358992668570503434147287961099517516233577592746852267728627869493734983217287908602863283117556935552443946006088505106376942745640760072618580374405428845459846888361594340542643866656038061519916313538598014699050444602378490033190868843415243954608458216234155360642646562110690745954000709344861993139434042912253497061070245092541949870412766013030461065539451041356170640035218014384489349471115587582402913182301813886600958194305735806231795455330798841641032317683896107151307288052150689152601786218517374711728829309666753794929397942213359052917610504641255100462736379474381500545217060617799781251643396438275870385252541680355130861678487674919631357237204039818294573403496918627513567728606408117514430754943044522553604024507814410122161541330672936445309025868564955079812221530635422579870395783738613136065416652060897499669539008310144864228416301650771598270690272575144576063871160302986637849234995424139040124830425000689917451692684307434246931516402629750756455963318177421189931665246930046215660758226438226164961878933178290587403662341254391607177380244825222540223169226996534266878531419929278521454900927706456226401081369315107514131903293690717051842837490391313632117179494183150837702109698614793969847813792899567947429799004316222043231248150259756496168757060993295842125991437728138148137643598326881949083820515477481995359908319640083054850034787772964971835348452628020646727404377496037398683672678530603387448926795138184118524504099781556760829808130001736206763148205186439016176158688379223025418296277126102490026987089681564716653449635882707352727289394967613880186949622013470361114161745832969007909612366331390932300073200069782372433323742247688833532486129330030448309591456874622971940352930460157548092795514408711246967879957480044879292738702025511853690111124065869161464017635034581073165299419850971148296894706384525215934958600525050021126850282598637174769043326221056522811341859146359881894988511719787441889055423765003890215310825728791892399242115357147399710783453935097151650011042753178004618802601439646442356770674997641157360519162634739155042596462959153565502770802643054924463839138291460746113019847977157336511712814155793452670100459085444527774790368594506063281418866451594600457497766049017184436587674099103256852013831358162606638562965368330244255041784597906359231251370093904345214723185161256458888312493793906501749591902)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [253903155390880393044806541060623799810,2700651024622568840186326076296036586100227,70711061321100687899984658731799906242197076007932347102008843,12489332091207900371550815975798059332993816175,42269452840646544884311788559406740,2700649030780575155558961802897671117346469,28559851264043388645290593989170997,8478221253777206638493651777374257088019574074401396652979895337035101988271057397883332829746999,249905249059177049409469889520141604664,3268295909090913988742438033209,290171714524713996806002490,3763488853013203693685460866875,25963197755236404044468907309569852,329669314529122167856342572751272548157,2009142084206316353665429595411869469873982,329668097495384043077317418143525902143,3248457433439234608620227499841,1916619177665290488667371035234983568480066,28559851261625537006028333647435587,1219686991570862150468904830243320515008324,29856974723800044570442618154555205,16458891953818143886143477998843836195359790918,3723878398533656487157964773191,307071221596769172790912886986341881672,10794834846150292915297037800674564365531322185,921570136329459195251691856405786134051876502535904891089471149898,3016268536164266604342101360234427708220789828257075795787,1101580559825538052688241634982946502166177450197292876,203121971115936503626471245,2060145019929749903983484868430,14604483842678171126063670352779089,232138550672848360930056018,28559851264043388645262002928752468,1125543340671128423985212530465956086749541596939687771,4421878878062363603959293246103074275592110988082461833619223081129831,8478221253777206430989703962541326606431110806230406438951981383543990850989949292065932139665370,148890249897368950978493691201770756060,8478221253777206571797408376680128524042686709397161729496384169626137101543489009325370157144056,1434201154043620784477661087697795620834090168916488484206549909274079330171103561157796239359]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 51057972333981656046622212938870382718544920745979799824131012266214797302780831464579698735718667781725324647831761720135341537680459438667972112071367087582048734869720234368239059108721833989371081939400014642138554786112611361329586742844572003775768668896843911947400454409270460344462379723617301930558662042102038344384377352728919936258560010089920801286335567591066319703254494444182346853102884070775715075858155637421168546339330287423805773073234846947042525429778473192745083647490745171053882690529515816358204862097806350827478545078356108540156882868865334698627571241681538770617716114958473202875015859938278098612970491119823472678052564864136675472720492979299887015118782016362273679594192461017996781996286380059943538519638720204377275625314539447409124323143327821926313703720593035693855397636337032724447483472722561306253643721132738269004005793252915330598828803959604578908527987898865185865892605136607688017765982908738838018623423775793520606215750822667420655089382864568832562051485773624319003894798426422312632038706343903645650072066849492459532753497341175915450408341631354361331678494965813226712021007422500643397760354747273939713678588484986665096046848855109244527857583576969714616124928787295128238606771460336059136330565384830905042885639235647455631616243238625204667896778389562630176092922888182489060962006352237145847003317913970280448393910637837782263216453167731238418469503653487665801428613494056481344248166285482698203746475251714837788440336425031323492586403042521131979041720526170718003085577988995375449392483024958660075934491438241281131782511237955394871139140361754927074645126572037989820311227894002705248074809210139466506901688181546286364305853714245770167128709669423354450801852759138240956209563228435255310066011132923617176407562341102947239736468130936500445314503211659840770832418150458985231288986962755700219835242193638929309843317201079398424935459595078161099330594578465123870160274842445222911223380204314359095113161306847604061421719426694120615708579275534925849580860235659234890894622101665164595256544156229135542663489993339194704035980898219456630388515606453108442238326975328397781543143798601301009674811516361801895022340572087060419627091064034938907484135112161208969831066290965085378482536425170263726177213518334051876193867809122502071336357887726380174679040028548268178680668591450980388070250144624517581544544698959208953375283324894030201551195204835596113008548353310895281415677621717032796220719595234064042201405248617329651571304471695536348927856843954410065296650444505271409803709843126059469131248587749342732426710011447704091872145545214549695785268880621742309955179268852898198757682882336719510088712382203765909396544687798506868937340641495412601016955401365576631955671326346753533779214341771916723165840145160992749183432610224973648608636656096316859158316395478966236085914009211783311181020686293060014251000892812227252028)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [426761587546799704031467549,26611719850481367213785215750379552,25962742186043669560208717403035690,3288214185357366171002347067443,1154365408520103930076637037180977742354492,32291636445128713828308099138689086,28559851264043388645261990043359295,999800125861359482862784566579432408988611569143715906,4745500259350823278975853679521530853621624189055431734881633509513283,253903155380969618437501821376838473796,38133366589275717946837072561674311,5934532196097912525096855196085673364538495547632080132173,3383749782027972496901028352344894775814298418022138204926166784350319,107066367001760844604084700716159719882713846813469530447255664,372204042496676520563914927684375877748,28559851265248772635991076624144506,1377629857178811536592786031435258310957183,156867808887388164386442528381407074433,233962301495612646489965377941788432516,233962301535226727747097546726480320645,2700646372324583592980770912971325604894854,1312270385937460642126488899259216839317640,233962301564954213651331181950702229643,233962301564954213651403263748223277196,4912451969686253803995791792269,30506011840789780032247877854730386,212690516020836410021160787351937489043,16950243382032016258489582540312572082906765479,1742368685856099777522458435781873137621161,3211666673355196745085684786210872366706301099,3248480403915251002112605722796,233962301555014424234150003593870055598,3723877189607836898926196857007,25513157709174282682218376104739414928141933905928956340705463,26611719848063515574542745813031100,25962742157029449979536206826608830,233962301564917944548541147577282631871,25962752060549764190503218990454977,290370052970161854091564477485846026588871671232436419,8921354427547468002462916984370281288922568901,25962742157029449979516414812231881,1285044473594876189721668540991433721780426,40891804034950016707948960175265996,25963197756447100751516811624716494,4912455596463658589289255049424,244591987919674398055266631612733233363,2700641055006645235189246708636377554589916,26611551471292030678585439728965853,30994037522091017821628415673833694,220665883688493256400344882080453662944,253313749149913410316238326478821668529241624036630732799405278156627220994275,233962301564954213651349196348943276261,34239074626770975269766216101763302,233962301564954213651421275933482195176,29856964820279139865489271227324649,4745500259350823278975853679614096297649480968314463547936333300701418,17841723290345227384012152509272786643398203628,233962301555033768375591555938642794737,37484279975238658778631905355438325,1383005125890874026729080467310815207747940216016902392,29856964820278696837386727805327612,30830530399281401442425111318010112,233962301564917945138836955728106526977,28559851256788653135966705682487554,3268310416200443119517873314054,2548201201415496824414240465040190275721479,26611551483380846044780974320130313,4575714141275981034693186754827,40242766921589124326005875112581391,30506011840787566422932642013616406,233962301555048275485372872900047575320,2700641054682126681528163344347456909613337,310729504440682191439272218,12489332091208630568042169588878628900584036635,3367464108536527704703445375264,233962301564954213651331188545892686113,3248480405686282557185776163106,233962301555014424824607952324516157732,361889154004737712642960722302795154107517418737682731008123540313419069790501,12283359695003922373087546697964693971963392960422878048601974188080539884730073310422714370070829,311059554472669970953502654434776848686,2341300879343272075559443289185064362350895,3644641772357612848886253525297,30994037522089836995798518816282930,4991675297235325671585865570615,233350577779523290894965053,1524576671289997175756021801527081275988287,337644114319017043940103346295212874048,6848563710209420618929598227239729458041954323115472705294523962759494,1053672535930867158523381961745351521803291628489677131,2983762624907603653067801540101091527760206,999812545012223927210835572253728060613262038123256143,291386100670749795748682064,194748527886597060954438363504550474099199276325203,30505962323187766345569868097263956,221990000487332983556733215380162582871,1307705524235362103491457352333503247477071118604857828405319833852253,1604452579020448685690954801581464742314041477198616926,25962603507745049926866827702442337,3169263123504034410500541159778,29856964820279730161299629932976483,310730685032302908850575716,233962301555014424824607958922659928421,233962301555014424824553915727936788840,180130758225993949273053498621294877033,2482865656764828064956886512746417559443818,28559851264039846654222670534547820,40242836246231619959596417774164333,2765985239314589750556600526310021012920695,2765985236799323353561310361054268445956472,1383005125801671045934714585829428514612259402977548665,17282603799063355922411491909966202,286540952569156777303873915,16458864731231467667393821091011254652147702143,2765980586367636750902488950300677692987776,301058687963402734633490817,4991683760158766782167377418626,1595389806252153703421801825166832420255186735115377027,30506001937267399876005604162705796,2052652364263082182445058595743188119558535,267204042413426297565092232,148887166574932111594020290261928647049,26611551472500956390102677898500491,203120790380270973325941132,1034939117892725419737994601730255992189889413379076739865709880009167723177619311265054824845,126335341539639330372060894407947757897075092682563940870836678759940913349519009070029198,2177945402042659228005224057624114099657104,1481023852692765045515498871506188458269073,265865153113353232313994195050068187538,2177944739700340738432646848225869514152339,265862394725460222125504662049791678868,180788638632245757875822267839054879125,10660992255355643705351488933209544236018702742,180788638632204654397991410241398151575,3644649025912854795834472438168,180788638632202235956380629797513763225,180788638632245760827301319630703991194,29857420399139886651762124353083803,180788638632205859044040270385571436956,265862475864996111236419550145910675869,265862475864996108580088403531735243166,265862475864996111236455587739022662047,180788638632205859044040270386108438944,265859879637329007245452883656629033377,1481020527675198792194150301409708754606498,2177944739700360551518347684801256656214435,2177945404801136274463923866591550637611428,180788638632226415357910382145261771173,17841799535527923043139739749269619853186570662,2177945404801314537829581303633503884679591,1481020527675357272697252410414728921487784,2177940749988112423319123242729583392856489,1481020527675020493769201625878523451447722,3307929335227231365467203901867,25962742157029449907472015451134380,669741501052793603087434263608826733369773,1366734840804053956537292051786639048022446,1481020527675000716952161362107210075511215,2177944739700360551518347324513286466574768,28559851227771186676115851883583921,30994037522090575153813840025557426,28559851264039846546127481236920755,1481020527675030397288777894998600889506228,36348613544294680100126970463426997,34888101789465955160890588653885878,1481020527675198792194150301409710633851319,180788638632205859044040254992945650104,28559851264043978941092154455792057,28559851264042208053661078337362362,1104537542790260318127311110593978248852167701599197627,28559851264043388645290591843031484,17841908446491373811461321444500664908438313405,200727545178449032575217684648743705022,88431287059663199562113340917861648692709223045567,993848158881901505218739533760214541955515054213405120,3479275619725248328994404160306048305324988866,4683695546151472998891178289727213347167902148,3479275611749555806009808925782865945187948997,10544766670267242386942049304130732662597534450626089982406,9024147946091878250513860815655797769766642395184595212743,41657524977319447509379147341180510025884494830024,204621648525601571581005268208812286973050129783241,137395427328017941342563295300609867774393012197834,110285931878391356582197666578107274823703385764236137333266892,2264872488768201191012796353864607437452966481240142368562820604336590,21371373725827172981254333629940547028890833574204224562174686193940424775690411416017,19914431291546759256319525402995892543639121140420812850727936035690186701668477934034,201698511495471230131547212802450750169987952155091,4416015825037921780944661925077989312310647252,154207973622649109478481197839203604949,6204293315465299296995820224354241122077461915357460830678,50421923454485260590718616665568862696165699095602070514932183,195846304571209691234776208689040940844425784269272,34014232583082358616608751840467900200392389016911309017167114818950371801,2015865208242645584548452513384002121045210328436902391910224078180513982258977242,233962301555048275485535035486210890203,41216391921714895419078755432700380,2177945402286048143248748936981019252759006,81851808439898134418565266854669981032391155423714,2765985239720307258809353178781956166654435,2923821088437544130600207207016885674842598,70910383653487780733246879425049938333448385120604224330242536,233962301564951795799655930492403620329,20339591904074749066436331964116267858398550508,301058688539863486936914414,37159741609703309695206128017840625,310730685896994037305711090,233962301564917944105729211209777715699,30506011848043778158188784126794228,1916619174420104947247400488944913374550518,233962301564917945434038899713799657975,253903155390880393487528398829653039609,30506011840787271275027462660725242,510162660064252858370825222095412922606176641662700832820834703868,1595471651815824086181754016966977393485680878293195261,36997412994932236667391087615384062,17841723307625353638038302020354867792152369663]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 48782117811874968099751539220445672844812414225409313030783446923128341876326776000726048905328323620431770294913051218448801802360511038521225547338880681591086473975967592133715172651885111391417847988593698343543798879373238398831233485897009411179236650960598394924913659341330400857729381909690664357119875686967751298720850686317643747727777459828663532724706556506536554145176451742173417497449400480135873585947401180121681138039822679816868190402525966827704552453890166264339114832031912464766107298894012938863813706256397966266066172766179808198385037826845012885699836892993399014155074064707542240719495187098044158082695941444903198224797200302962665541508048257710406391098443318413733741050659253188880889224926972354305874449457973278315410949670433114209646759330860685244008222565841669736222243770089319569743288022297622748899054659058965635799683220020760088019209889723864220657721679754600086225213789995506302725116883958989159541402034784545152815038221385863479897640540053275231846562036573230630087152962785284143070559710044786044276884191251566146686906401234752384825515397071522308745272280980715406149705285821401296489510805818495422039463826428609162935197233401741527813094399133035734709961345607988264043875998206983958069486792621949886599770452149360551867436026984506570697520023335109098109221569001535830035273273062996408911840196523866525247773354773434751563269112563701596998753256332122906301874937659414276944252838314896126728344074917202727789363245168642946862731686753429062400490386032288374209808135915679160557761368280680537000593565837395761131711675258375928849585405477568259002099020923882568609058186478349447275666541666188300450661754422041750115551608996912003518312975712629342844200203661576691282779182072629541930214118438637373222060864296057357447747568830147941576033307113049322622641588754802220056465838898358596095065493056932807106138878624130781612187615448200939538551077306100785291573867224271607734126608832978433313256762301244465073600101110550808683925070752073632871857514201638454143824441835299088346874288857300718383156982883325285308210619800708985812924911967305537545214562085895858488359866152109233066866114363363445466837203095439728079617860280225528390252607246016101692967452153581837281258592052949420099319104383133984143970770077386043106404023557737657019285353675198339875376176109683786871502657641811968201534017413695223235017127125390067702965069935514507102979635321460684879417374692591059749196565856582307102116739187997674076666020550933309176337065120083224064862034561618878565358982736855087778509408101970661259302118298074496157805977295674677880959024396439702299160489226653798450831601186710918906001442246976246369070499566939658893340327310615675003159922199178511055595621163034888069305623014187345971689021166947726459514156895410887346720860806081935146283955972039649364139843823746927693386935598074001359488518235887507131969382046704532203630830639353308310389423463294346164050013772244707208886792127343151128650608888841973932834084544221828919579719520063131312603060611669549488782810965840223208644045073781321496964513701751389088341498224236211911215240071582047694574959715775475609820693890968369695438472382728467937998387165953090148616569503829269820858125642220530390618486335013624853267371447546971538405970465593128399483468504871939706055744269416370869793177847710057730992501578910986302112857345467079742388275268308241962978780957127521297604315680713848756731350449435755316080264442781970671993472573164876065430394887385807715890404369826122588147741034981101666577425803873902706536090055166859795138130051471739792190776725234121936359010745639328985454235844020356063865755626807245345771333818958734702267005395838456377898005694390920962950517389819463773559395638857249495020072189941617190809007671755426370815375472275025491413504750092577590710773654138652600585954738764820053286814350671492583278100906107643282423048983880237859637)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [20771099040865178006996831396174337,15659902110184014211035526493116930,20771099043283620086169230860622339,20771099043283619942036448451238404,128285918037106216068019067765017287174,20771099034820106169062515247684105,170156843332864018952196812535686765066,170161386652032731001539463707081579019,20203666946983531453023543367047693,170161386652041194515330474033322138126,15659832777078005272821225303054865,128285674658096910413896251855544261138,170156843342756657458219651194967824915,2765980586773215579644744580595538793339415,2700646372324583594187187975391943165483544,1644360053834293265307051744656921612196380,1524576671290353720623732006430920545573406,2765985239720465715134381707457147817957933,26616194207829350918069906558637902763474753692316369355465342447728728622,329668097495385254659468179399760943669,233962301564937288689874595938543901238,334985658515640697485418391545222273591,43567457716127400073773138435021368,1916619177665290488667371035234983568251451,40891873363218994112033059436665405,40242836255903469112285819234064958,233962301564951795799655928293380364863,233962301564954213651295157563810945600,1524576671289997175756021801555673947019841,206045106109543777319895989802288388675,111665537438054550041001845532671121990,2453631617190461285222464657378535657694342447916968615721294954076756,111663589999934565505802527446961134229,368627774994960273976789131281933293764590562105845051531748022942,24130642357928786941123494534480147518530689697,28559851256788653135949100611312292,228513693909444056784837285,296218262318461348289452710,44998385018325623505766209257388867969036881644358945684429489,15745240884877189474390306257883453082721950391,233962301555048275485372888293210626749,29856974723799454148540271345179326,6155190601164376926207446784060828555172514961486972721855,7405826668992391340346961985551715038307922560545332501185,233962301555048275485535035486208826053,1595413189787696474593488397331418674633133864595331782,252573441013403381151847441681958050503,13630809322536667138013212703234760,13631046982843479695274980284570313,114991852682378066485802521503426681546,5070913132336666471737549822667,5070913132336810622118587701964,310730981116956810696465101,301058689080295442221374158,296222689537039038581840591,13630809326163887318780843980495568,13630809326163887318776445933984465,267204927857141835623570130,267204042413498878217427667,267197401387401378522208980,310730980684611246468897493,303472702445580723481221847,303467980079097853836008152,301058688828093863088626393,286550102244386099697031899,286549216800670561638554332,13630809326163887318780851497736925,337643708948156183655318864471291861727,13630423048973093267703054598150880,111665293811454818087867946024387484385,942013257093228398513922270809526373456610,111664969292901159218419305099337669347,4119728190254785175109496888739453201405316241396508990180,343619067818783884087649800747836578533,348935979801923547579265028988957956840,3383858400998878452140779352526878950094113307323690371866157095590633,356911347043685484502896977392280115946,351594435060545821011281749151158737643,354252891052115652757089363271719426797,346277523077406157519666520910037359342,6155004988624919798931068926904939734461737774828067560176,170156843303140157611434344211425794801,170156843362561279497132597406583757554,141579658506700530786679312474193533683,2896650338975536357389060714918227045587700,6155004988624919798931068926904939734461737774828067560181,334985658654310537018569383787980135158,2765985239720465762283669354217160934955767,303467980079097853836008184,114991852672542246460121741908536990457,2700651024622568832929819589433910812220154,73927781721329725929363383126832451505484543509733720483437307,22658951085119932716022318499387743884566338300,165504545317896579571743774509775461117,60628364236502889387699230991776968266326225321383220264790958526304623358,20203191553826681820731972921858815,4119617419023439921385570811660368110706432393928872401664,276473692476587052872957638774160887494014314380727045288443878145,111663589999940610577622458359716420354,111665537497475671926682095327388900099,111665537497475671926844229313363188484,13631037147023453906406796657171205,13630809326163739744823856257571590,303476244220442875715132167,2902039686176268935535009197445047621098248,145567342553476400291088986850192530185,4119617419023529124366364771893657424661307500975701990154,111665537438054550040947802336068672268,16414290479375632019072277034455107438688344845,7493698350134074030406123409210390539925560079,2896595172687376301340832691313477814393616,2744207168237624750336988916025097706543890,2700641054682126681528163344393649282882323,942013257093466083002350525552243573267220,141579577327544514608672477681770830613,13631037137352047385531754418019095,13630739973712703777195690319682328,942013257093466083001464919707118929451801,16414290479375632019063814553717805034464910106,13631037151859157076774522909924123,114991852672542246459941586925909744412,13630621148397140842523652987788061,170156843293236637297151302012232801054,2880261614693328873873353222569414455565087,19554154458599825225875574079363872,329668746621615788909162648736705551137,303475063628822158303828770,942013257093466083000136718094017558780707,114991852672513232240450990808343812900,22658951080466985069684357089443969919607905061,942013257093386854838803045377141426133799,2744207168237595002295065689960721925020456,2765975267589404493965980217041221668051753,1604392657497914165216654581252059069503846423921629994,1125489630262943612810728298269636530680371587438353195,111665456308416134696540476384312826668,6155190601164376975208107620675967293898332330859680766765,502882985720563973308183981054411690000481353822477102,278644594021597270519043768320228626486547941384720664827605171728595856497455,111665456070731647301321413994334133041,276470278787671789364716899488274985141626966596510654383331056435,413055393313961486438113812542100358249216441738408894222722997045,7493442418580300798353035178521671225602841398,111664969352350090383023922613221333815,13069624878144634351077911971762205054474441047805740030776,942013257174655142537809833789904473037625,122967220894844589980445731219894967098,114991852682431259664587422956142992187,61386547934623302714196094322345607074507823094588,4119638383900479369553222355615329365425675617291900918589,13069624860606614741233989630619359946266650120843331476286,2075146233036279395040858054823750554451040136382757896858835866417778315090828095,111665456070731647891509133562593942336,111665456070731647891671269746248817473,111663589990031045486667390427121064770,111664969332543049754349679247420988227,111663590089062620966541209797939960644,30922088519276539345243933414654302620687828058699955045141805554003450694,13630809337044957637139646042610503,18553201885697270626553717284326653489894090141600991061492863117740317512,100625282621472132080629623869105778146202041691001145743677140963284017317088786887509887595233516361,835987026303093415198415732705325582033323412678721379448913140554,61386547901952207481250371982245832999878778788683,13630898468724834273060508373130061,111665537200370061907913033391402818382,2765985239314817570212406833169292026190671,111663589999934564915416645090876169040,2700641052653806471239817284551813092350801,13535751989908283070074277894042727059853541732118825278290,165504545377314073941969272695602551635,3298075370097230685988058143572,15984202665487595202659473481276245,502891756871597101762740520510130528479865533202799446,413056398042632835653382415332505817168920684266124034958457674585,903996499720810627683273229416925703066705613351295835,30506001937269170763403694930828124,160187633394187709815195663850972388190,74124259742005761284330803609732293255099543899213843719625568,1366719552328798151029723647742716612451171,1393924860339324171147556620610923416820582,170161386652039985589528873802656914279,40242836246231324289216501672090472,942013257093466121688419475078146193070954,13630809337043776973388762799315820,1393924860258273766946586555239819591326576,20203666946982203143324050939714417,111663589999934565800950432626314025843,111665537200370061465173161223863966581,203121970683535957374311286,12489332091210577679364119706517476659916020600,186099059372704534510345424654246845305,2744202514560108796433096630129327663750010,42593822826992114746585663704046461,18905196561302594875609879279344510,201698422281599402531249439011126078775435281570687,233962301564954213651421260540050709377,233962301555014425119827921705714097027,111664320255793842660203715959196261252,111665456070731647153747463603680975749,111665537477668630560210208184458582918,13631037079321836976425900148562824,2608766841600723314258889258519960332981702350091057493534059864032888052819008397,13631205457300329122510187444575118,16876708012936655658138089841761167,138253748653061839626570060797546339216,16876708012933999326991475666328465,16876708012936655694175682953747346,114991852840852522892579963133202013075,13631205457300329122510187981577108,14280480345832664691471600560118677,111666835274599201544009866653498350486,16876708012934442048638136583953303,19553956370057733232782993999272856,137591406334572267049360662552960834457,1312287666875298232746826381975703653981082,137591406354385352750197237940102896539,16876708012934442048638136583756700,16795568477047544743249993722764190,13631205497199160904507640928017311,1287143770524652111916191732727567729336950498347457440,116986100720485050886380489109081136033,1203376703424529911165131150930648402238370,138256507308371663983816070187331361699,942013258228874989770076156728818555689892,111666835433079704646118871673665231781,133601694106257153525755166266839538598,914732177813020941040731671269736481823655,111666835096300776595334335468195191720,1101544387437006660855709862367979591434957352955026345,47410067309590436620214199245778263998630355612995400178604970,13631205456095683073650043271289771,111666835076523959555070564154819255212,13462060487573202168844290507717562710952389959264718298029,1127131520728870783577891154097438613871534,137591406354385352749836949969913256879,13631205453677241462869599386901424,318452983526398933205729776011173704720847778765270961793403768520858124000177,38875138124601944301394150645442066048716657555968384818590288690539666354,111666835106204296171603455545633250227,13631205497202112383559432577129396,111666835274599201544009866655377595317,13631205457300329122494794818788278,137591406354385352749927015365390900151,138253992041977083151449417702699441080,61389492079487166862234847695908111634008910470073,343776318543108219087030966410975869888076463571421711278176845533409022647226,2765980586367567402078821007492148427496379,15700944303436087943930511234913079135767665596,1301378026314734483886730253282915467664317,7493703804625374118810962275131840383077653439,220000863477839149593804850183404624832,1132576703213603691457883508529489768881089,160186254021955468327500160858270997443,50423321404738576314899850933245514177028079721540329613302728,92811854137237392914021373687980541631935842011524664400419788,111664320325157173143014031079812373454,21371017961862155765767062419992325838975846165469996973976501908820646282406217751503,29856964829951874281743633144519632,13631037147029210083208919297858513,7716972613404785880162068554623362096043367379,942013255957413460710314188798416869170133,914774714569477044966533681560934087400406,337644682533547061953502242897453652951,138253910961865941522757747793333853144,914774713190025600283585557833652577147865,128985013372464095667042669671666368968570794253277,111662291846490559768425560244343774174,94419037123373022630631397804893699017064258775783040307436511,170160737614936294037650481694186413025,44998507689814487327679381822414987244590063278457042470280167,10749917537158496439525922021212401203619044328,8631721352673423815916096036596668242455697754864890158057,19148773643436518603400511751461866,20203666946983088767194571356773358,14199400234693691196025806109809647,579266018678698569781596851154170381320510375496673787490408602614,28559851261624356414425208422177785,7716972613404785939580771850668474908629244922,1127131520728870783584237915001871984499707,233962301564954213651187057964654042108,2482865656764828063747960152627265332845566,2923817764068925848078213426431726266326015]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 201954685346994489511953602547420315578415486372898273312227985542988327113545113962003458784769608474511973448694870339673518709224960947048048198436756290316863796584568646481158761012951904784252377979051402191287402354135439017284257907346217229889067655905547187287293686253941223882356981892345394535307841115454072583258915510611647988145638699340097843902072262498049519562528892114526617702227838974065249106337665596564302937285881864657153060031704784574401230098165128341482215676826509330305717355875909251791110242285920464479097148715078345028850889398830441304633719419398936262589171934117680627856470423613509432752474725399520378910747240027789131861005101502246052973792183126260885442392611265916877597134878923658522568667834616270876155590181811982336124120314184493221339415446808984786907607976281597771529390291961101985002692490190506995291454447289991304491518962243887567451431942856889393647615128823141564622745506686789497958272303066316820662938427600245347543640218942203339929686529849080623508485948377185136041708382524215038870203824547479632942106584247033734039133406286554356924100850688315021800359745484811065599141003351317322459364874566027415004036559990535904729906569807105581519607420712031668847813367035859786993506391056770709530164074520790969733846792377379399740138161858905698862934000721937373137683603535570582012335021318115178779439799046534589801679407132113088214615907237776039972690843008120189253236555143685718858653487665741898001343140002197964801428807394845805926806701929786577509529107657551830741254154342671097240033253313962124495689490555996865568912620485270639952396145537304771770223718777999153611320273600615946285274798941514278469414936603102881205200897741278156850175254031282387522250673056134820458197720928973724697692671054898527312552445486793575438785742754306330270437942909874184361694013117357046729775525995971122913438484972591515306543638773769620760602955942158018279445638606372026064870640328939293145703856965568297126488972478840512190337289766743930110326683790399573209400417769717367884207325422452662491094048510258511163832290688863940656781191585675435139905567300818216951093919532804407621777051908170534622352183203014339179336749746253334415722923111633485677218455459292883394738335379546726867194207942394085971669519403685718100536165874568743110015343865089744070188355686400149592587196992311572668183816927676352938447925190146312123576570980849136747435304595923719559139671857388472520496908450031941411706888575310826202388607893636154501875270952523187027484102115653373680342945261038032222833546145805877433830615413899448959931578767781190513191369332024367450420916121808844910101708336819663015956452230912268832745462539886081290491802643771187729767576748377515315612016585353816545529787041706474460168921463409049597849187126954844730947892178348544013447945790039222129101696380193290131074818406268971779455663018996258843989209717880501600658002153116201520436874045299870770628270480314886017696393253059007224313310126836985429472683109934626470766681788964954393427196761903795849274524154753842770258479649903930696977199660326005135827168807808330068070750469057954305801543486481508768522553625877535210093592661645543780319372733310651875798782108467003589457586348165531265398332468868226542262741071718045831165360042829436989024376342652382044217880121051547867443660425759386614624608356751688719485776818599738743383782853928385875392569216321586294221553475482680057959528913274582581095150155931371405690206228915098745693640851492460977083109061961741965205278129848418859616912881455507953890116184584482650225610574769121412069400411751243091816971778086244612309327497770466301063456081489816684836778167246025450685051863712466491584665438509586367105741826281212927727426444996860796179207590796598591648242430592759811600065070923109352184754187367773214511539947504956158857339456046057265603924759184120698615404893482808972206371829993178166299345575954462398959704313116312654298372958763468756557950591427413839899442546948)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [128985013372464097127395983892431704411637857491969,13630977716232228118918387798907906,13631017330311418945530552069921797,34239074626770975269766216907070470,249914985021833550439417783657979223047,3186817240631156362669094898273012508870264359452597054355864769849299938091211785,165121514344654668311378570508654557552952903416230537880789750485623667175846927795330059,145567342216750660844008474889596181516,124238166257454437273059385295487990059723496496142,8564477174145105783833689756262707736051751952,165508440015946935281787727157571623958,4991675295168767875983320194071,233962301257902770176578692055728692248,15577653234929713199536579652262941,1434212591445600324630190936526923806795533191260904718516838803070152992688724187758486199328,6848247751640334460200185769452862661676063389209159141197712545029153,3019798732758518404989356569622252327693263868686890492971830640483376,10750222430823871598308239508281169957163113525,233962301555014424234258105368425569335,148890736992190669739359891546927275066,20771574470294228995766861205609532,19554600181095743986163811494403133,19554600176251333123858369090952254,20771574470284931116109576795331648,170161387127459739101313575941492186177,170160738060650327475403244952666512450,20771574432808525946083821814553668,20203667001391982223896338169601093,160191284643884772054693195405394713670,160191122384615200085632346161174289479,20771574463031376198421801747094600,20203666956655380587672137905740873,19554540724906597173267194000448586,160190797559035482822459768944383499339,20771574459408730900373013766872140,10750244225512327306252375507192380878501452877,165508440055562227679051552311326547022,170160738060650322900610714672697711695,165508440015946935430028392813078781008,165508439768341999955146586410632617041,160188769238825194476399973300566236242,20203666956652429018497787180096596,160190797559035482822459815136756767829,19554540726118179324028450235489366,165508440015948141847090813430639369303,170161387127459739248887528531168599128,170160738040808219585992739725178575961,37159741609703752417063897047080026,211586813468997436350667867,3644641772358009209633389452382,186105550783792425739344105861952052321,33998551100153618447776713691185974883436969285005853060630334526798317075503407963236,157122176235512192336773717808657832251700473502821,942013258472263908640230938802306213452903,50021954710563665786453974094218092812896841331743716803877992,1434184737944594454457255626818761174123277904800445313808391786243644947480056226929214332015,20771574467875786484248875501886581,2765980585069295102531718604139985825438839,16795568477047544310904429495196793,28049142430956789134761498445753348560384530141225965376674098509769497219269642427517,244591987909753950417911339429269970047,2003694243266057421212916773926673711373440,337643465083815141545934231544419064961,56102463355953145463240682631987068732651928596597760913675353658563239043,233962301564946960096539594974078737540,460775025476258489939590692241980381317229235403393878698215185542,41525651341533225252699790910335647770409536383473295547511004498202762375,137396854853381059034636891750491063454617769385100,160186254021955467440975502238363917453,29856964829951874696118778789928079,7493671136188921712933553918265719873049009296,10750222455414589520320722004465966242930891922,5738342830927524808113535019726514141291049075212650028179,5546282107422396647679851404436,4991675296792387603650521898134,1137874546724138405581052648686913761825551291189094275828937778432658813348104042750391903901764812905627,19554303023493797667575683783859356,573440552903107554714894728158562514163227422190063261740836800869529091942158292100841866745903590939811,220049293773765150145027236,19148773677290574740179747096239269,24978190468159685070516969156054572814916918438,111664969292901160251382919032400813229,41964882634656363241712432149412323197588729507377581327189045681115438256,137589296963973477239544990409237241010,17282326494446532319839283185982643,20203191565916973917436650206796981,128284538684674969693303025363556244662,111666835433079708778279649165990829239,252690291335751890168454329,116321486722610726837168753024940121275,1499433556518247908617880470170720157663061231127098054020337844235551423037103356303663799489,318465131584158743653461430552753963065308458665796224344981047953260045409485,233962301555048275485264786507111636174,579265014342352062779870034537969336526513871787984155586687409366,47410067207821324877959600601845762341177973257426310871129303,579265014342456823217813743923343714445883235916888762863598181595,233962301555043439781986336797243514076,165508440055561014030829415014197370080,1053672535930731044247385352847034637688965584455769313,38873817067465783630624224163660268978351386198411521025163001620515265762,3222102007585494634755712837696710368484203028617061158784209607990500,8925191253242001990347982154865894,111665537438054548270060371261025721597,13631037147029210083208919297858815,27720568020982812279958226043401241556058472274865469982748428612073168174,28559851377683301565137831667735857,233962301564954213651421258353375747382,3343429998323501435009355787795682904385603578439719275839322484481335,168827534078626006464205322455644609852,148887166565057605941967639380415257917,8478221264222026838672339134889920176256821292741427780593202836001524917175762055276224200154614,1312262408460115333851477932424132402093560,124842461204363125439533081420825915046859948979258037891087943047401125131735397504916991]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 15533344377650794224725862949894857932522379140711883155483536803431236537002362620893488324387048739333454909331403592608580375497108060383009902831346643647702004040089068323974650484561214367091388936600541752937724688266169934336460937676356598869812008713046126606550125659972030438409057365209666058863073523676407241071361989659196119923851718828904406842387306588037527956980488776750354502472181440226676684481563420499514942577697199072698438387723556244223027912469971588450168934785047532471145673420699122077410386281928947162904513947358917520298332768426938611360643995377530681294148570884199469327854390345796198561661627882666049747262640346472395411710468324544051521780261950739039166857832756530035969097606708356471304466124301456458023195815487117799917774482337925189734025926040655851818367301594918273659290258596138952138420315942941872399376377639853466696156358955056085746268335315458942730693995365370431506665591601503406451876815081147530286918202160113769212110410557169070647306554135013505032351987884733495933928389071349756128206562844180241590432635030421835852856948042489722065101550761545047852263058020582375951354517330075622692863912229216022264482102527387549336866493172039106125764731589451280494592945241885014591315028648919030591864263842434062102921635257342977534825360604760259733075184511366246012549405085684872497322709464294903192231700074614358695106133851779120601874734032867680964314708304513706816810248141900572384292719020219223314505353832043968097559687989590960716250807347528840837667196751818252452388907442423239439661169803186236382901874028537814664303125442978565658864865947049695414197241686664399854095629951054792338026513581215378191508124349871448714659658213536904388864128708989897463280716187486400455654731776127389149364196049335428293538854046942941780884578614735255341712557355841091813465081418299737645379095913859106460871783097758719732630684248119849709529941755916372512569763038221591051083541313690700713857795412165196511963828752832107677215554724019271854115018257333501887315146043478236989172291754372957502006131301668494336063402880263441629753518668284256453897076909293739701725504635070464328556893617164798587974847061481107853144631164257653982868362728805291480243210755394309165751852069252542228831792987473160366478044958162856043341461044231976188570580090463677828985112882179432042576623150515696499527248525487971502325931158425914346870323466630259547698053343488756524885590385674006896170979107430624298497222168953009763252495433785330928680732155825040912713880710097417698433968210721384811937623491685290119851833543603568787813119252671294754962842662736856888096226939942887506362702707084405590323795071247707276432147153532687075159504723084532697900536763488871915383640925640370125047916542662970665239423745102771292924096364812718944000784621702079886920644364797659771765154351548879960791093732407746434286615952952882451677113428441757371802789511154584840162520204513217502330850537651927668363759582491194333907201878825865489992888470222715247650544731204665278511637436819633294253305033364332181028228602232508301639261913548283437997223515034331200644575967375170023901667657334054379629157903136355353874222768452995049307610198646542769480550319288181)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [5492966921182416280182032737984887681025683088785748893201,3249047144309747735100032491953852013631193713484650814692343720189480,3186817241514606856654476116112364201274605211373366879127914581606578189000515116,15239558252485512162574497051285101196125536860933144910591566341084194695910526295605,160188769238825194476400019492939505207,14117646546336618962276617950436923,1050912258466016292735821910038747339300415,233962301555014424234168026778808655519,38133128897534620452414878149975714,60517895718442495416349878697607888705131517634751604834870279591384391337,4745338997493381859692085444395905056273537374836702806542592384442045,262368635093617649095286488,15421794640537021839322440673440578714247424236857890353984649035781487468475259658039,10259578825830626342927351248776766539475197752,210377886208024209373011769,14199400234690149421163653875900218,11230848761240216221798989154075497851895077545331509174076,14118221029106389172323235958398781,3496051482825508956677266284351,218041188476811804355618179920843934865989649281214969791079850322729273663359,15421794634203095927451188412121268169728513440929514687792876807661186240823047593931,126335341695266617815997791023062507244240456568457034457887658111078077427982680667037659,175072108059508638440399849600325543734281818101426210555960000380649267551191812768014332,126335341643391761838219342635574576150998441417877603558704351666957594474284865657348093,148887166565028589065857710254598168574,745383748960902122857328920965254877909734123490811903]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 961814199622849711429296231591159509301040273082603492600588505439336645094665178200862063182161095512976583420454369103701071621324318455997843626679755386289715788601551027454770185976266575920130216885820651862156288392157542811387068431680823429025759428738317760020097469358896295418115465820070341170088957082433131907428259782820571668753095569405130783928348288052977044138486344095247079599101732337413349441893428977967052921965233738028938665520823496677773669666814259619390412359699019816650575702175612065564537495170970008980755108416531928293741823023372814166410954771318222169163276773095918196671612288965390231153386304817488728181849062433969019840395386330011801773635585248939709896493245926818412011246416135620436171917234540429029335601874252491927399578728290645662039197117424233394110079362761055035374195349048917767153252913678191577997908836916602121907721285035465238701559078849216775296335086165522299479287151281546648015763961722234343901653330423871097797609706616744980154175779309853614315494932414835584914334867531896037004762471890071399989601902749652933758166739285262094823331776158368405603324369111107248588939202414026820510255510724120802326815940683679190870329477384658676871541768291951835493384590946825801561230693619684829279841177820551198755044834714292415565031587987383662248620905464428730609646363069886704203943423842338597997864121478748592204281387926953472443871567713583018845453597077500841752974528106417775487011457110994535402586193207164156156677589958383648794005486601479940603109563982090630797230464269676909805279180678087785862961295921034127317834237389311840247962776359461563724980635541978703115982719036468639403142915088034173334681757602919336511925019995468779565480279214957890440712584247507024239126737801403706614091701195149340125077398864094168070995555350385429375251191929705887490948467735524096297867010039001598452103800317331560892082258567065437225579113178416296808846970523304462437572453768670155421058814201563545719853056831389132581945701821282827147308430027008566518313611596693641150481585520168858184940825647192193735872892817192738757918776863490912250206431482804757423068364515597042404399444617022992954286757833832301420188438880004204674300988780890617877278439588744468206755002755844481787263074115695987278325888510441196793746447995428063513929306153619488615588824315965293379918664056553008211061792556684693082759036797585434666277078534401439912328452956182751114899544770011227937056424476467728802489177101317099218389201111322441252914457192438528543335255488796398969066965526230174167434634394449490024850209123881270271429560743808863297155020904527284807650323660102621963866439857030718464057255137360111647324866865682233188711894081205681725771372078028498043720106475877428489804143755229112048123428487237366382173085836825445174044651826785778200949081581770044364276)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1916619181235400646216968750094684489818190,111666835106204296171603488532055826570,21371017961867346418248403559084318630852996189400753950137648256418062506684651249831,1882543290307995108331443897964021992750620029603972637634329009851349165272047815,1723345525675856762933772132555,291381968509954702378803404,165508440055522328109363719113186484430,1350356088409201854206554594529610711703765,19554154467062305963177978302308569,19554154467063929366746049476305114,299840464750343661091070171,2373971972385568984929529223053256099635420,3644632099623214617723770675421,2373971972385559081409214940011056906641630,26936753379943024444913925890679007,111665456308474166825663136691813359840,204715716349729378998482910902320144609,30994037522091017821628407082885347,28559851256786291898664479923937508,138856393785606280678160755095576170233828804960485,9048371550537812656778662550016149078991643542384501956840,700481302603457618177921755337709245763067512182022377,11419293808709735243075067147914269628081643754,61389492079487166862234847695908093615212354478315,112496354532404686920372541065159360957671425520547624796823788,904031575804392245143645056591249485087679647024521453,34014232668652010561406710000027864947192323803500513901346349221612200174,7387438442192687428753647301948629501773664702564273222875055625937136,5122666336635674775592896565999829831412693199854997827089917046497522,218945703665158597802608673272977152615233374938556762041869708808861309477113,183036322817168934157456112081386737995979154190319586672404522001410085819943511025361146,138253992091504356424587344363645313276,186105550694594242249377778707135209725,33749230038645880477655961764423936461672997509592690049786111,1245099683288954564412124500731151946964787513140923917350605383463996036340621569,13599927382354702669660910468621672734882282669213056707630602802796929516006321266947,20121814269365300124100228692582666,111662291846490559768425560248907178251,148887166565028590984589342883382829324,203120938386652687697715470,203120938386648289651204367,303082807175244629382899332414507852048,291381968509807366210068754,252690290128782791986651412,259948421460301110903578902,252690291335894828290679063,262365977951754932272242968,307070978079091238595007583784931696921,269620418313171441129103642,245441311625068498929328411,284127528148404054177095964,288963231427005507924402461,291381968509954700768190750,301054556469190962038710559,301056917724489990899245344,291386395854683759772442913,281708791065588999067541794,291385511419774536634343715,301056917976691570031993124,301056917940662773013029157,240605313198691607127531814,279291234574135177698877736,276875449492857643687223593,288967363623833784011727146,291386396935547670341361963,288967953919644142717378860,114991853048892945283119578726770680110,2482854356947660040122914831165175255802160,2482843058347387059395967887693775558156594,2989169259780498399161402116533614143611187,3054503474229318584146370041160513640210740,303082807244587401336482746928291127606,724429103592755476988661625068453740116739621754511671,24978152354540261094440180567002019972261355832,652578758135506789800223532501134480906072745493930297,170161387127459734526466991446719471930,156202140085320222868782733844620255547,141578684673734938682986467189075484988,334985658604769962462326542065651163453,138255371295357407247005428793316221246,2744202515533852641217981479297669282406719,257530274673162275154829632,238183181284199159911686465,276873087786996341950128450,2482865656764828064952015455215939436683587,303082807224774320507658594881572708676,116986100720503184773584627758061330757,252690291335747492121944390,291381968509802968163557703,160191284643854548466390697603237159240,137754023196449514636627998828813930330673874313545,160191122384576510327207695794098676043,1921983935365441814893565672358310819504460,20203666946981022461429007219171661,2744207168237486080496570051101325289333070,2744207168237594981743178912246687654486351,156865780468130583639229929522854109520,281704510556217794415042897,13731926382360396385415947527379936215737631605633263608146,1312270383665781221107684561965904188154195,13462021567418287962705060358735834535275618437354607878485,156867808887348265702270395770681434454,952905619231478474297265286234382306943319,116321486722586548320776460441445998937,8653603923711965991974300147193336065865032026,2482865656764847823632217035810006323437916,20771574459404598739577913149235549,2744202515696111915629343167431191924318559,165508440055562222956649029625386901856,10348721929557946209632427202260684202730332513,92811902904713543900894225925087479654547377610282638224138594,170160738060650321719658794964210688355,157122042202366598284178973939929557316775454187876,303082807254436516595709046365151830374,14199400234689706699297088753639784,20203666922801767785147862741164393,160190797479783141053519044652171534698,141579658229395913225297049309634896235,2744207168237624750336988321453175911752044,396612199914313542658696430105251462085359719630744696576531505517,1619379996230882284516102138067830641894487220079042926,2744207168237486078080046541416577008673135,2744202514560108786760361619311840044786032,170160738040769533664527043824167690609,760314709092248722751663093226012107841509671709788112623348621683,1366719550057118742101653372125629579010420,2482865656764828016590111685360199576854902,218944820214664609810018390381269723440569550656215311079329695811552446521719,225279077369836669092883861782402352122121364890684709955139613963230328922488,116321486722534555951207736995520487801,4745338997493112071632491217250871501674447939241466941294097729855866,1860297638242860350013849017474476494318805546411871110258012452967640829659455867,28049142430956789134761498445753252778682252164385115371980778197818668050436629995900,160187633245621605735838149297107640701,3249047141899144446416918950619063757546612678813134659499191946191231,27720568020982812279937264455900192359170976282925150167457075795045130624,76006694230766511343381635020736697872427455619458,160191122146889604194040999671300891011,2515525452180526511326482315606721689821572,3249066894582034894670644175117601848082512827575029637254441972801926,51026143874639922245139741446688627565711206677727414741901703,11230848761240216221780379556357559103001775873752483242376,15578693219419964022251924252533129,233962301555043439782256559363097141666,1312267060595791733429822490947888442778020,233962301555043439782004355584941138341,30922088519277945465108435203092889566463036432990364853275098256320340418,127619924686742611449005288737831952836,15578148468979770443927650657149388,1034939117892725402550106355556259603886199079719430321272579266606480436845656249849618735569,1219657082399335387941845049010620176146925,30506011840789042396678704749781487,100622011561272325727632792918675299684920829563948833649178726277783591776284647533200212212712579582,100622011561272325727632792918675299684920829563948833648197482588049288617159108979566077969145373183]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2520827617400264721323613388468047686357153954673618774811084336769375049881632027764003428279928491808808248914494215137273256323196871137446113356776822405317194826956478112379751097466218641596772435268159822472340558134033520627590476355016256478479955425178845143685297831772534491509724253881291673922180860892043179321369921748809432710032552083245791483959065664084771374031163787488669599240903711511330181408128310499701064468081792694551769745748844446598570977198065870094485627978215261109793208995458195057074822753431322818771978492410679480463840694673228228955357637367893926381643858744164373959607764550251254585136079065461895953643890848814400774781168400071390704174395200395784075085853018756425264218781155451785750952754579575668134979054060350246808454766491109518388840075951439644940254922456233449669195219322813149596110751542790882684856920704725390985343751711834378398889589234305148856473867096342629789264484298645976559426314240940248596377299835998290982281108967195667470017247277163774524379680918367201794670758453213004155410241593517379998588538820343523567862681021444025658394463491817684828409523730269722894517768078763024485174165639676005968593175759204940346979820987749208483509417808556561158938543416579828761352574701548919092159981375519370296640735670148275761556781046575716585721669456878956911112813863101831137061209551038069461647045690605479575093679294571259154871418082771622938046418379587499076284283575979814286440824555563121824869786785715386613859729101255935816326996348425867851325026156897687947116608434564641598797823123608690610209563959980402195092609556735137739999951636659544068666832923103657265747404064576511578359336747344222299913945881971674996118485367190435640276375312721467078348319246712629479519350371292008255094175227300515693860322865883796974041462356753248429424297462017024362515665280324727698405323662183236477674355476695047003517903192453521305267590061970554332322499068470241992362889343118816237533837542452608597595308462146608087411767387001726776178386622214410922272416340638298318575631419289960846216384891618974319021154210049772872843510046499788760124889681346405726223324852251793830370512676652589179831710686614297170952148964379412200838657765653512642980482691812077684170495591734346555438029606713673470523764986753378706097457087969885089105551373482153252345098955747270366069560212156184992798464821406600908371438968259528703387521418347715197957134712277595412312672310406312705331677156922756336664735764075103140769776126448208690045828124651362628607147681843250762708411467250650797823960372589790884418366051505066101889017909100607287167041118325515826897969401836337421506233144756629162610608078596552776578264534892533008002927362425796733279771983953115789073190562766846486254828318273924017839935248970363368201624367393701076018645311346114679086043683197746487552624136994022545791205487212324693323218662791185981001633742958090470804764867832675964148919914763181584980587766539478676790677915232841871684563444825558803724326566611620293285434599688233777579810798534615179582312774298490549592122123150257226956774494722472237776575235651491180549586937069553137115193192672092309350287503688571384576503265291413842094712936669313130130633635805397259480736113945714845987420138418547828310978601545007287297400508884700211142899945996168924093571742996790540339450720769235663014162310763921905771537241961606877540026892610786390103312357476327514922934752132)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [5738351813682944632990906713680681941366694341859563807397,170161386652032730558727516349292356330,1089500885405517821086594605803,233962301555033768375573534943063352044,126335341539639331365979779730988721177514536098563262999574718800436594867010669591503597,165507709611469559906816366003474408177,14037091401565179089547977361466098,952905619231478526289634855012807572988659,276470278836774503665639411852722581024794692867832429675251311348,126335341539639331365979779730988721177514536098563262999574788125078794848306063942460154,8478221264221176898770961222547354341491064135299521041396549399927050955359444552997650659648255,127619924686772839022470858886465463041,5419484972607634287245961063478957901736793490119112008478,958350137102124358029555512610724470629158,148887166565047934535572937699536937770,1034939119167624133149647822946251100308098259652216145381868521431999890672780083380707500970,38875138124601944301394148817539157883366247491485184755593242543855510447,1034939117892725402550106355556259603886199079719430250492516258672465504360214913087522841535,1034939117892725402550106355556259603886217040113229946589825894710153389237448236795957453790,1034939117892725402550106355556259603886199079719430321272579266556942283535307590157683762145,409775633771083663684129070207938149976931864160623681039063327722,8378088711830656778040299968595720318888067195948428327789447410454241530105541517645679935202297,15220464109452776662988122850121723163359042408604852769733691177696967039811663687888730327557119]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 42682854358322498093538600379558372237912546217428123824153746772950169297042847143614479616234583908471320723877891676693190796305729326478649051180419434009785833289450007664582335160157165086694337210816792424278728690441401486740861058010972077167615126449241023155764252826355926273405202365447850034893760418238135943670672255791521557766563501477691649971135363755781524946404721324309096017932826049081813954172487765541540826144842338684306735502331782082398206543527720602899422987476060628441847161347252793492173116195523194629223179409125686946832367247715981109103161845935336957047699066976481408468387525939033090697816439762935211780791617249597146814290604259973378805981970761209830617390466868563763062135326459297208167835990785204739605308729456340197627514509814868475393004441353900767691929779163683837649794618890630645443035143607849512381055658153238481960967813069844512528043074959514830984745797247146523886195725880943188087132814043758406432834017461363409475341524687180909976789336315126918325971173456782709597204714547295909709922704321809403552489640920710862587014288615558607268748396152154528083226089283370447923701090578987953094811738789855158449028852148823415095620423857946234969816256385072322686760484131732969930733796196519701877940051790253129481038296288926747033845819444997204644212625830294909272356062786791407055911848125836409746618612285975511347548052664546851203550019740886562838665356201706949476831907473518337443436599432563934154646963159236603863563035340381371943194105336717518446092662263685955395550463802280944906046485431207548312656884797827650137547797278137089688448875778058366121378413418640754130258477067912517929624288601639620586667762267224503100417566960025707296714107236066060676836676331929411813402673443197560819009534874558032140638915266603801882274305693599923718066858614464610996157791214988723551095585218357390939659350412657198790936782168019413195948625584293266133650232536026119554599029290854882475218344086765946738282912800718977359219829842090212439824054784955052335075005813939825073161578212106254800604474565912641607851171656510182961107273439804950796930486627416742706630872350392660747311717781789251009612871035278931915152756584938703143690788687058263282512737583053730053256878200988650296264379609277016034817594702186347023015076003003283919395010102690657582445951620430318922028431201174727241610761501953625841266728810077638766928965730899366605999525161973361808860676804916708550991101880695174131620799923598858862695773772230445930874924192184244936246394733906132925836989013908876757179576059339699557781070584212758798024083100359445763171893641430517106387821878630322968424743600912357488080180678213921644463164631962630216976187340646700222644764761522118400482781844549330169050)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [15421794621538004317136203580442959128114567394844148315377767242455235378202485564470,8478221264221176898770961222547354341491064135299521398279252638938127866222472007950161479312442,1101591521132577415210826657111652537768776773377926204,164838389698388898069882702606133109825,14118221070201012421938855747527747,126335341643391761837936263195569494433154437759463897436631072512793460817780339139257602,958346813383186972089953161764638300612010,1034939117892725402550106355556259603886199079719430321272579266606459885106722801153648731563,8478180519026287501482922592395057778509633201838920010248990287517112441137843142834656681403823,568963797782584064920812014267783076572244516897735086567645148774294682170901468432170050949663420425702,88064751810096430465529411086360739959502231348719,312791155722771952282320406580063182212505472619080678949641223772463071272989646954029088804560502476176449584866802,1022687557231521636100433966135122412495796769797665118501981660635384717102950364143826347519]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 56794116902808130878306248216163619804931956900143785044351120368100408015795911629859595920434574723445583504656400241155598064797540784061890833963221015341810656429459455633422096288526599190261908406911074886916075358552267814892117748316039945635633238712275197206265334683249891197776505267710310106947573794435832323257146499548689853233611295294653337493641433868361956246089869239297260679676265738522261832344055899032128990882469112141167097989107482573301180506075589830403469367002759861983159074410264243109862496305733882574430300085819629449688788442932640895729118490279619866146191787501288683094738497167771405540854784121853546316377066040654263140584830726956188619323784056560648133291925812122860025068880811281094312710129633876589704544330948516073339638414553972656583461128688986991784585405147586363102829883356065546355695417335400071179246848049130784930589213548992431988547583772140438479290009929012216522604820618167980793174856241629207522364212781130053953188905769005555492482470622852026525581857369609076398361540507218094944878293261230827020772144494505269963347705440721383178333437155789214042242580180706202933320382377203933633327032964958322002952540911157648301098201750953416897794619296051950506350024270697907787880724652018409214501345342368672324709478236303402204599756052058869992373664690427377554166801997176619414201416632849157465469861418621587435009990034932451891282195344189554773822982893519823017823643088841068095376181044346176533452733234480410429768757537120907689863387779824498882570402063788723637332412759599357454356654549972560995516317037794517966834008689403726008053857180596063889375880398288051605410553059488472225660403298458887374630748454194395779372446157610084971278910030265871839138331422543106190713756868607940409790458590848358305685499023408244216553352680295794080752820316556692444009974088148423641425470958001417149952261843385280655305371453809859206812739385063803543656074686945252180106617511822116025676882966774325079036329049529863302746849265194829688982972149395368522000579726659593149443983694765932629223587509929281445794978957035602469623036005437116885922137745292157371220218587728094379183503119818011201523383526190862906916303224389799666011701722041535434983924445217740378697353991857306761565531231041762369418453157341381397721251198228440227369744251396831585602763242170858542061363322805239867873234895416470900489563347918447479571195758985719967759788016272996747011250448262499394264238674476580113965780289346526132360197303616736709477372383147256087931568085954881106445616355049048026176163930026243781988492097105490659838956222541857491973448488394788608189504606638509291343197271191343853040815931376585582772157345243757580252369852961991708702108597308072829398769361247781747041998669177375162556)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [568963797815958862357076167602627522238174300997580448170438348688847679253474043951792432199871743764137,126335341539639331365979779730988721177514536098563271639719148729073528832543427313903317,138900701504411426462530840904164277566595616600231234842042792006576569370313153454406068378483664598,116985694844505957435336031332179683042,20203577815299374505775488767895321,126335341695266617816119119011993542518078400836452166184310122224563959391316925021792165,2765985234770933834340306594866106452944806,4660951431707867741021956831984073194595887825577965133776824780048362004421591268644243256008641608520148991]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 660997339777276243991148995010768883409440220887260363914799159104129081055337846804983622668015884496284800944464181582923340253760373218533365463589116994495320809996984443447429388731296307441800984533172120897911568484133637912483422680051199598722957646657382746770653653778340407778413004307894360370387853607686589507657830652218817200495448117459822394245089029855404229064648699481252777305413185074188364407916318478749178914014224703991032656848814655677735809213654152591881192218848318743447448647787740804877681279580715127699517967873475076531263723638350229165981905102388750409699046873531915650487919423077081718301791409959133734901431312421709115997243824139770088485201669824483147701153122372163656861064714064481674410299889009641627071214233142137785756266671023397902375157120220613762539764038541062939331046997316289663443133770912332038630154783069532799233802524633586944218720206802957517124284966511132714301715943639866590538435182371421871734773344911841972337089137803907908683317394237794699227629634918107750205408502911712033881464972750069198686585278654899097637560373972097962614999594333065882870810335102220526507009307335163293332930348499648872659496199764044179864995591568531907209008971356367159812445319924815216071476572524899323595085650701011128984695169603043098976297500623031218627865429252948337621203503509075680555914460786809765126894366509677384169271262945176141565087668704358784722894349046057783784760792151990264616709071832351385083259873692097968140271688292850116023787843013077835929457299700056071130368626187220342791948877111413858957102398760586090410665731697522996321715266390489714263771988082583403534391055623357010096957462725645056863480887604180657250087119391517122366534984185215212169508248213329188008725192244663651991788789634454791367938661881048484244095581591351877530094972871067264710383376619643586038625625923513363379076147740707447723795986587177864209855674933353806885785821806180933657726036693445405679072383874573567811587919312649696148989483846264269300533911778701376952877615724477830162583367148125542201296348593046966742730278600440742341299886805847286456833923553695210978572590227566002175671142508416919397438393057955869415133219505030895651680626212401576677316042883970232324519524199148734944066169699278820292784258855504986217119349449757212194110339578041192117360901250733673612327339422136310149753192955072425893784503983794117637948454571532305509148659639716638605235127786224026834057678573252688152104850848480391513366103691155748016526653134904803551361043568073477263037874443331865581497627699897062427840438766137123477186229917257231575522716636914085766073911307928952396940377959722395306322087793603812836415874545703393271099604942095793119077728688729568448791648719932803778845)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1882543288761963417619165476128290909193672777690936073654508618251953346348951572,5124615128314145123887644460575116675518616250921836626017063220223317197493117827788153534942627094614907554467814680610,1882543288761963417619165476128290908569230131401247268037454431336655791398693017,18823740007581567808678384295487660,13630819227266940348489338807658669,453175983886792665548994807731403051379674053325995220874108961381585812002837151220914830688415537107830656253143368,2765980586367369307493280291890926137387373,1104537542790260340062250804419118233093116143048173945,160186172892317053425670564287959542141,9024004272806216262207671509563800265744714692037211367814,20203191565916678679362700345354631,2744207168237317683174378987023328808806792,14848437342005232743877240530676106,20203191565916678679362700345354635,425224435964312152343276671144816769462490796932975550694895120024322545297809,50423591019177253357409392412546724490050067291859371919452570,2734775782076013221735554721500833823624123912713791997924539796000601151643953563,229802647553950612502339535660191761299954850024437568709492069724682067224988,1882543288761963417619165476128290908569230131400192562868159035328730477931637149,2616204682697001437621818032851937405982375448416176060348135229976498106892659102,1034939117892725394407922766105127299258498288579267554621960614390682653681716567538650950048,45398025917561254358487222800330315495101817901844198393547266341601201553515055045216955696910297174423222987169,23139521292803225157882111215942799596932560037097150745615181488985500495057288811279058079017174928980778998974465261545890,119760455403133129389820446514481066694627793721861613587575866764038668382450612401645252236378483107,20121814269366333502056325274446244,19148258626523316960224822032607653,388384074035494431299730950167215217787209002979772858580601448875,460777436275736536760144800523852578758693700788722397264172132781,43567527025056073283410555539171758,618775200397805214496432840722327503820478902510743788791227591092,2608866359041775243362314072622376581351952974356678684118550556495615056317032895,156866753964370437034144375759105698240,1034939118742665312975380016624167457211010549281360356135730490312733909521484105996354824671,19898762945933793226791065513870496826461372372588295681992351249100120215830332080175034805828809855219708876431683078441915198503758335]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 41812387025643518102034802897906608473862327865394287546421698547678206886587005416610302400176728158034824636898214818690797992645410415185261866915658654222072449253833754242907642914668136816382987831949452249008148776181785265249809769493394928971889469452789390636015485462841416866376042090369055970795863176674750044016226207141093928868979383737226263124702753175485519436636698316106584585028206910636256214554044155123789383000539980021558724566465827622482756531396718597322253167878514500969903405651856777706950879374112270036954666372508892678489641678507771983772630730036149925668480752811879804090300234206255861894979166427416444482437464069516825954728783214431767408623967790973902641420415582495612172380375682016348687674090045753509777320570745983352899688207181509510660554034639804510359939137403571616710854683907550086998787945134741323381460709240841191290287368731202585003330413093758696759327086811761037048123936236612143741749444089189700204468098103701980198926276656902908997442792069107738174578682802759234918832007852886016950058143478242632451047124981976083752304717090011334938573271679602725201952708816256097846102487535440325844453590636278287535470391941829336154910573383110829235488842304299111385445883945203996208944852981995470574139425867585783036719750881192559742745971497671669897747151365531152251288428844186999238634977015074750230866378645682944479659449019968608866761026011367502305226435722597751489132789610384360389580269600843798892851050829816114555425533200571197123037492498979982175747261867611244935893700528689988503019247105654508186141348984811783848843252814572489869677924911685191751962684902695954443290437223136865555481122459561676322364971358234255992405880257402025390431300822352444293047766154762850439858185786029104120034748924239417039272603936092303296207354202026420669890885970753871417977343265518073425712441809500323763763936546091609168432481962875224977753539700215639428598962743794082010776038684370145496634283752157560371973220352768306220563902473048854037494376943592322689636439045635253165016267319552493131421178107741570431373401654087100316832492643426969568076770566181774457324093401937061427956022283851372985438532864306569926875519406911374429234196200977240549613548085760950789174713531623530001909093895779647427780718220210702119114809556020140651301795922460424163613360529808900458489094675290727614534025172432140493524258409354420506473720052329230318710131923419880271727350932240465848804062838491906627734771669716248965657020501585605593199127958025806815602821484010462377317544555691809580284253993468474065529819446561169803692629483354702128353108999458205643182892057393634411325044756069153693900016555359059756532804428570678678958209199474207469371405719945018742281584546224206818442000893241595884249488661086789244732047980240547659894233207341982706788232961780145587760543820424005725432728059648193902221986077)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3046560694210987402954360281401450848313599461135669254803471520550117134434747432874013729682864416743748312876636547756,1882543288761963402808619805191715021025626413159752793345226042299060353073523471,15903122641399989618446345335745297,126335341539639331476407721279637741734564993269340839580315097198110504249187912994892716,126335341539639331476407721279637741734564993269384404363425446918554407283268969312660411,1125511553010734257561570911797312363694874875361504189,1034939118742665312974275669787422136766548750192547875428423634410502020577295040964531956688,12687932506536514915545032714446334140246502812995109779815410269137180197675208234928181485886557142820420642767123475315108831575794081151953513471]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 22483314450807185228135748688981855463869277530520924446889908790971937917495139367856743169619971455392134413210607291715089213371672622706135397265413018947046895595484914659990876317028973496437339085377150814066986378227580923180907713380762578408230757155711106087435133184903182646320159041445734600601531595945687884558970996730086495675653616460749211435934611988644325230094806181449255376782490506836146931028303485590297142857581691176219086930155102215703558078867813697342222764023029210041811229405156158152158503852967341285348065143206220850263654860269785565045331104615656813772765509215746048030467176350009331861644131868109942584057475939720318387685234846480845758300605148653580371567009845916632642607990062488200059349164643129474589247939680315413945611822519520256599634448956281386265787596922554654443216568206984803162387462483871780475944500628988825590909917616319932494273516202637428305507829648354190104276078670192907359912220809209500890192590829293628225518068613399992225179264427746317702277653718404839173821326807420611766944164328121921050136818097145671212241451909561596912569433401816282678410867224656824774323612625392336955032053068391059394625434482454412287946058874168548893137872613817895383888882678538052464089673878895896983430841931746470019703044870613860873914358803487578891438555262540461965402779425470401226301967414602650946019958662952644394296537808570898335867199562543229596361525758468588612539453031548565658279847959487230893786904082420667552330080228171252088244329411402082812256693338852298451498518812972939586124311503692408809623512965373573792113713500976573947498669483249775930864553961283434645160141011502604907541997204579408890503133791832903502538631740278188683509672224240776869488120556452371431840863331812957719960261338033800427501876052512087760736672173640494133489039228003752715797195758823717575581576467351180055748278311057645624303152012538576370922913905177077436714668644579897304146289805557042246998843650147164692332991003008743566759593236853136602400897722356852685257084121237268620469892843370257234633935492670900480187305359652366883185842256895794089302967038729603391112539082625499593800406925754159065229441345867661536200214660953248416081599434495253375865937130501518829642747605657728987218307118421461230397678736841434930828826228325154330007945569325181455666111802634996031601388208945709786788162320803928709766617692421609563902803561302977203474643081462471927288988575661932135252903094050890837088077826412768722778011353436426255584321206286535083997325486889859668215486332638596986465501356091722267338246901263792878573610932573777513563942703381979162362645056462384868251768506596380890852423035980940148478578160717615215838308921520769369495922402264078568453247755466902081053)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [229802647553950610694411597313441775027542286762665132275490043749603785944108,5138005863614841830040916018860830315902479278802890002012972470845540723168252889795309102395993279734852655,229802647553950610694411597313441775027542286762665122604083486832570388295108,16771494437749771279359355844456614691590680008,50423174105540790751044624754294610748990354229003481195326921,15421794621538004195808213444130529452241931690949541244707193325079697726210746461648,1158601312810273629523981989720404835557910683742413799462178927447004848718080325865200914439980020270948510310317928534313324291071719782854143]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 261624018961000741466214224526504528891625112453594060029082596167073640488702630294801742197674835106229642377551677785497237690993727155744256886652612554685739728082394297259199610459731874978214485073188904743768286781128557367476683355048461439468876186124434931412300675885393856000594748170453199810281727488441014939903475685738086308139050420308828293160685200404146149411019182649002416150128974453166163662420917651448758178811737666077123564144531781080331698000873834747356037022018394075930645973427289037426888542880059468166950504069253307381477670414550284634587057660768590342106657752999043865578497629372455919387469399316078944845098499430970829998808121424887802277828019415793817542562616234909184480532303885892079473387356537300813775291390928002059928756729280524610842868674321925801002008064650864668819475064014514079833896791610941337081536322721332086834613073541944067346760382158122174495981438190529883320183505609257655921646628954743560151666583924601187293588525364067187524980405768903407367550295879599414634272436942409866561207737771308349719634639516622220239309934386373569465424182450879483856553994912286439638823646315101007721660460487695660438705155332614471945584761603204418113501537159937665629792221674754005971240455885363851029256086723266878056727535935791045133046214787374178005396569420410329255966347187002458054640914052320233991170812625220948829767434796287748015939247023261483213519594256288656420416821838564091274690146458028935822834102466133049177340623670050560620434811575786550820253769132391348005179205175336425412283899775381640818041187523243532299431457855123114668877202151961974648727207795943327783420195621070972852337262770153841314998786423006477704333676481049128448980231298531235329388411723055122303203809261627301183686525134573582590844143359239387010964047667097153833035708915711052121483521098275712888355015164509476629383486147403503541424336096071871051991764563849879790685373223936382796056852754965184147142794742179543735630484514864505763288112171732712096852349201087303406536751559651353387333847264414854103595933372501274711553582157818983036654593125845690213274556779535997265335577391464008289852624298311682015365089091668355330163212430380641078085976011640456945162668912334874595786892001334473767246623860502188126335029955236035109724929679591968701414556188507658765397112078607306179800521436266758284785055976769717316973932498989939647287646821509582003261669142754066077853662936424240672934136666433038219116257035069049084717520588583411588966652195336358735313677541282270654734111593900542633557426033908097651508221752323419163489644709134583074633581591110011760776640717910651627073729369891803800093408244936842562959636398280480612893429308806827344541)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [229802647553950610694411597313441775027542287817370267720225142630359431753321,229802647553950610694411597313441775027542288466407375037078596196671472905896,1882543288761963402808619805191715021025637318146392680049429935898304541607702269,568963797081644042623981750707446073027954029233279362741612307919234220630044943396782712063683996004102,171958756179494523038380628909461111919028218255189384668262765887573417757971882171223028070377559060394442977818916401583337471]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 213899283544685594058005751405804503559872445177616600367323432542800249911347934929463930796292757243363245292583847380923022706921793935292173551425358905193265853149250882940749380219144754232741620651430394890105261861662455461393017894896827385077037484241100910763212129258804134025027015225618939793319619910878015146114508250428732284548555540926595893042021086483383343744885373990025210429337693304280750552511635728630929204394666756754054881283096460178522723298566666715504928085604283708097608352194329614861144642163155696011677218111608615154186357149501613732860668817325510578292424473676116994588460841775418037280135539429975007584104703249195892098228775432060032259696408557745349219456037354488783798266040356560137726478224920200628632259280104488790265440599273722157124159081965817595200486202558297095244218865978108435639483273063558435955875998239318987319610900616628562723265334661796664009858405854211656746481328102583376043087150799914537032581793798699050406297082461005514955762557936836832220863662903719458008969743961286578247367702314717074048657714859299312219477287304167352496753487315957482750535569334374313153540117843110314296031802835593070208366423326680506168446934915284428298650653487845063940090849924708030984051949075168973297849731419236237249347585500022328913639661961549643311324256853064001942660339262010020089133435287555843388995166874501915837273475084212393693292435117546598065061795146023475423599442222591958498481989825979523318944347428709281567936272027255760203876371980051941750675241453182337476016846060161110596640189580609121144450389020298369180676636021033913829389154429304009529764620208375531766649155206884282133383562391432217094535006408887762374527036519492932835907605269509681652261453666862027396077358381681256989822079572173582031839036243751492938268276590532069948228333859184685803999922817820426223808174027272216925515087037166798011327867858675139480975903376532025917574873019141693710059111768676964953601885871322816146207605408217211913094395786103686580407795866859109247571371624249972521922616713518496722987528700216955648454660089639306168578567888001731338013852997441503168103919787637507117415490190875956274230699328845864541976120043863645431605921514202396383745599213606074713041421699163723618302518743920242871549127235948658415425270779881941262160284895489387881451309158200366384834302065977265753275016916321888059913472317759004730630691604576396502455039990992544877492690368388924020141117904120594626210940452763862774113015269812366837232411080753851827865465725250125940246383091786724008442264394909746829100628816535372581443116122842575841101193954041757612089482898644156408486103748125)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [28052081000238111657032665687675997928166783052083141897562132637947113675]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 204 s16 12288 (Replay.Compact.unpack 204 12288 15545596345366728391012377351284071430846983306275935158824032660432059804168381998269758805879265204747054053639603735570720738021511805044670322861672997141750443848373443606770203066866615182911528190547236976022185710184661161124546028850886045168569378620710314072905879695532772187531756328766945226895850950039100325586543872358725939898092166478975508458765151902441349988979852036548131381162489784737843840954265507803480911658340648920636530515904741266814637627568861705041066231894659824533890782295411365436379806188121761160958998960360386492490279845796559002733992622335232487779780287302585569163561262985263102995152085918931024802847734958167730485924074781065375420354741316547929654588906149564374488424325209314103777743135805224243612215110845837266872314371607220800958683796215232031392239301402552211398713723207643182162290945775642021052303912126383989187207439384919009139785886080555280924921578571941786972059437370849314671394956267825106131366556696787801864269378430353075886203341687284864548437757148742588154531855477386430079567210128161515813912)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967235110032513822958217160733979811412586287742257692147720 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12491
  rw [show get s17 12491 = 32566525340634699967235110032513822958217160733979811412586287742257692147720 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967235110032513822958217160733979811412586287742257692147720)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967235110032513822958217160733979811412586287742257692147720 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967235110032513822958217160733979811412586287742257692147720 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=97 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b48,b49,b61,b63,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b48 b49 b61 b63 b65 b76 b77 b84 b86 b112 b113 b125 b127
