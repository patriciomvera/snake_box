import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72019286728707) (leaf 72022507954179))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37933755179011)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4342021) (leaf 8246941245443))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4374791) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (leaf 40133315338245))) (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 653673446877058986332691415044) (leaf 653673445696395303623195672580)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535120011273) (leaf 4227337)) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 25839664226311) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (leaf 61028197326863))) (.fork (.fork (leaf 4260111) (leaf 4374799)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831881) (leaf 79715733970953)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4342033)) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 46732801155093) (leaf 683387635040034771392100712452)) (.fork (leaf 64327134912533) (.fork (leaf 4276501) (leaf 4325653)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 47832446984199))) (.fork (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423)) (.fork (leaf 4342039) (.fork (leaf 84114854322197) (leaf 48932092846089))))) (.fork (.fork (.fork (leaf 85214231765019) (leaf 85218258313243)) (.fork (leaf 85218258542619) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 52228882915343)) (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4292895) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 70925010083873))) (.fork (.fork (leaf 54428443107331) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724199943) (leaf 727958917284696616160911966214)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4358439)) (.fork (leaf 4374823) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4358445)) (.fork (leaf 61027123585067) (leaf 61026049810447))) (.fork (.fork (leaf 96210421899279) (leaf 61027123585039)) (.fork (leaf 96214717030447) (.fork (leaf 96214716899343) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4374831)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 31339772813363)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 66528305684533) (leaf 65425170161715)) (.fork (leaf 65424633258007) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 35737953558581) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 772530199529254877038446444568) (leaf 772530197463219540782976663576))) (.fork (.fork (leaf 70926620696633) (leaf 4358457)) (.fork (leaf 4374841) (.fork (leaf 67624193450011) (leaf 35738222026797)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 12, 92] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 33538661785629))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 34638576148527) (leaf 34638307647519))) (.fork (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254)) (.fork (leaf 4358463) (.fork (leaf 35738356228129) (leaf 70922862583865)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356162593) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511814691661852196868)) (.fork (leaf 802244386511778662864833232900) (leaf 51132995575877))) (.fork (.fork (leaf 4227397) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 4260167) (leaf 57729259987013)) (.fork (leaf 57729259970569) (.fork (leaf 57730333745161) (leaf 812149115899509319876720754696)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 62129454063689) (leaf 4227401)) (.fork (leaf 4342089) (.fork (leaf 50033081294923) (leaf 58829174317131))))) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 4292939) (leaf 4309323))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132458688581) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556239)) (.fork (leaf 61029271330887) (.fork (leaf 61028197523471) (leaf 61029271330831))))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 4391247)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 62127843434573) (leaf 44535523155985))) (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 44535523123217) (.fork (leaf 62128917192783) (leaf 53331750412305))))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 53331750395977)) (.fork (leaf 62127843418185) (leaf 44535388905489))) (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 53331750363153)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 70926084087889) (leaf 63227757764691))) (.fork (.fork (leaf 64327672045637) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 66528305946709)) (.fork (leaf 52232641470535) (leaf 65427317907539))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 53332690018391) (.fork (leaf 53332287348821) (leaf 66526426882133)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073))))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 52233044189211) (leaf 51133398278171))) (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (.fork (leaf 50033349713947) (leaf 53332555817045)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555817037) (leaf 53332555767885)) (.fork (leaf 53332555767837) (leaf 53332555702301))) (.fork (.fork (leaf 861672762837914890463374573596) (leaf 4325725)) (.fork (leaf 4342109) (.fork (leaf 4391261) (leaf 53332690034775))))) (.fork (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 4391263) (leaf 53332690051105)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801482793059) (leaf 124801751228515))) (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 57731139264581) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4358501) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 65427854876711) (leaf 66528037642343))) (.fork (.fork (leaf 62129454243913) (leaf 66527500755017)) (.fork (leaf 66528037642341) (.fork (leaf 66527500738633) (leaf 66528037642313)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926621089897) (leaf 67627415068771)) (.fork (leaf 61030076801099) (leaf 62129722712109))) (.fork (.fork (leaf 59930564993069) (leaf 62129722662957)) (.fork (leaf 62129722466349) (.fork (leaf 59930162339885) (leaf 62129856929871))))) (.fork (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 61030076637231) (.fork (leaf 61029808201775) (leaf 69826438094895)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 906244044492244896076461097006) (leaf 906244044492249402425136169038)) (.fork (leaf 70927023743087) (leaf 4260207))) (.fork (.fork (leaf 4358511) (leaf 4391279)) (.fork (leaf 62129856946281) (.fork (leaf 70926084202605) (leaf 70926084202601))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 70926084186217)) (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 66528306159701) (leaf 66528306159669))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 921101138278638931019851006004))) (.fork (.fork (leaf 4325749) (leaf 4358517)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 66528440279095)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)) (.fork (leaf 4325751) (leaf 66528306077753))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4391289))) (.fork (.fork (leaf 137996964618331) (leaf 137996964618299)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4358523) (leaf 4268551)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826975227999) (leaf 4235779)) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 107211444477955) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 4571525) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 92918464454791) (leaf 92919001325703)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 88520954880137)) (.fork (leaf 114912455172233) (leaf 128106594902153))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4538767)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 88520417992841)) (.fork (leaf 114908697059465) (leaf 88520417992721))) (.fork (.fork (leaf 114908697059345) (leaf 88520417976337)) (.fork (leaf 88520417943569) (.fork (leaf 114908697010193) (leaf 97317584773137))))) (.fork (.fork (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 104, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 104, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 88, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4571537)) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 119311307055253)) (.fork (leaf 134704470073493) (leaf 4522389))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 4456855) (leaf 88520954929301))) (.fork (.fork (leaf 101715631349911) (leaf 119307817394327)) (.fork (leaf 88520954929177) (.fork (leaf 84122774085657) (leaf 88520954912905))))) (.fork (.fork (.fork (leaf 88520954912793) (leaf 119307817394313)) (.fork (leaf 101715631349785) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 87421711769627) (leaf 120407060602907))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 88521357615247)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 94] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 88521357598865) (leaf 106113677910169))) (.fork (.fork (leaf 88521223381137) (leaf 106113677893785)) (.fork (leaf 106113677861009) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))))) (.fork (.fork (.fork (leaf 4506023) (leaf 4555175)) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 128105521160357) (leaf 1049843277800734667185862017064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4555179)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 4440493)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4571565)) (.fork (leaf 96218744414351) (leaf 105015105872015))) (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 131403384938639) (.fork (leaf 96218475782191) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 133603213631667) (leaf 1074605100974805312646807699506)) (.fork (leaf 101717107974323) (leaf 4440499))) (.fork (.fork (leaf 4473267) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4522421))) (.fork (.fork (leaf 100617327796375) (leaf 135801968418983)) (.fork (leaf 100617327796279) (.fork (leaf 105015642742839) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 100616522358839) (leaf 135801968320567)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 106115288719541)) (.fork (leaf 101717107974313) (.fork (leaf 136901614297269) (leaf 106115288719529)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 102816351084699) (.fork (leaf 138001260109979) (leaf 138001260044443)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (leaf 103915996946589))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 140200551833775)) (.fork (leaf 140200551768223) (leaf 141304358510783))) (.fork (.fork (leaf 141300197744829) (leaf 106115557171361)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 114912724066501) (.fork (leaf 121510330736837) (leaf 4424133)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630))))) (.fork (.fork (.fork (leaf 114912858284231) (leaf 4473287)) (.fork (leaf 4587975) (leaf 128106595147973))) (.fork (.fork (leaf 128107668906183) (leaf 128107668906181)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (leaf 4424137))) (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 129207314784459) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4489675)) (.fork (leaf 4587979) (leaf 121509793849541))) (.fork (.fork (leaf 130306960629963) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (leaf 4587981))) (.fork (.fork (leaf 113813078204559) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (.fork (leaf 4456911) (leaf 114912858317001)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132505178595529)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 132505178595473)) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 1148880900271092483464258715728) (.fork (leaf 4424145) (leaf 119311441764563))))) (.fork (.fork (.fork (leaf 134704470319253) (leaf 134704470204565)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 135804116066455) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 0 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 122, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 119311441764553)) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 122610379350171)) (.fork (leaf 138003542139035) (leaf 120410684874907))) (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 4424157) (leaf 4522461)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202699612367) (leaf 140202699579599)) (.fork (leaf 140202699514015) (leaf 4563499))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 128108474425541))) (.fork (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526567)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1208304440598833875863278780520) (leaf 141303956250857))) (.fork (.fork (leaf 4588009) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 129207851638955) (leaf 130307900154029)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 132507057627309)) (.fork (leaf 130307497500845) (leaf 140203907735783))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773485263) (leaf 140203773452495))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 141304358904047) (leaf 132507192074449))) (.fork (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4530727) (leaf 138005152948451))) (.fork (.fork (leaf 135805995344083) (leaf 138005018599603)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (leaf 4424181))) (.fork (.fork (leaf 4522485) (leaf 140204444672243)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672215) (leaf 140204444672183)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310192311) (leaf 141304358969591))) (.fork (.fork (leaf 141303956300021) (leaf 141303956283625)) (.fork (leaf 141303956185305) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 4424185))) (.fork (.fork (leaf 4497955) (leaf 140204578857147)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (leaf 4465183))) (.fork (.fork (leaf 141304358985975) (leaf 141304358985951)) (.fork (leaf 141304358985919) (.fork (leaf 140204578889919) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 140204310257855)) (.fork (leaf 1262776220732490710621275799678) (leaf 4432411))) (.fork (.fork (leaf 141304358969585) (leaf 141304358969537)) (.fork (leaf 141304358904001) (.fork (leaf 141303956250817) (leaf 1089541)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1400875))) (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1777753) (leaf 1794139))))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2089087))) (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 96216998600721) (.fork (leaf 99515533533201) (leaf 100615045177361))))) (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 137998977949721) (leaf 100617058443311))) (.fork (.fork (leaf 99517815234611) (leaf 138003004481621)) (.fork (leaf 138003138699351) (.fork (leaf 16912449547) (leaf 16912572540)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 22 26 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 25 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 16912449555))) (.fork (.fork (leaf 16912638076) (leaf 16107462768)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 100067638165556))) (.fork (.fork (leaf 116560312827956) (leaf 138550545711156)) (.fork (leaf 116560447045686) (.fork (leaf 138550679928886) (leaf 116561118134336)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 47 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 47 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123158187999296) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 16107724912) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 131954818023496) (leaf 138551887888456))))) (.fork (.fork (.fork (leaf 138552156323916) (leaf 123159127523406)) (.fork (leaf 131955220676686) (leaf 138552290541646))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 138552827412566) (leaf 131956428636256)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 47 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 47 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138553498501216) (leaf 136355548954736)) (.fork (leaf 138554572243056) (leaf 138555109113976))) (.fork (.fork (leaf 2695179) (leaf 3022859)) (.fork (leaf 3088395) (.fork (leaf 3350667) (leaf 3481739))))) (.fork (.fork (.fork (leaf 3514507) (leaf 3743883)) (.fork (leaf 2695187) (leaf 2236451))) (.fork (.fork (leaf 2629667) (leaf 2695203)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3350691)))))) :=
  ⟨⟨⟨⟨(jointC h 47 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 8 0 35 0 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481763) (leaf 3514531)) (.fork (leaf 3743907) (leaf 18322194484))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 24764661814) (.fork (leaf 30670241846) (leaf 23691001920))))) (.fork (.fork (.fork (leaf 25301614656) (leaf 2236483)) (.fork (leaf 2629699) (leaf 2695235))) (.fork (.fork (leaf 2891843) (leaf 3022915)) (.fork (leaf 3350723) (.fork (leaf 3481795) (leaf 3743939)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 18322456660)) (.fork (leaf 21543682132) (leaf 24764907604))) (.fork (.fork (leaf 28523003988) (leaf 20335738966)) (.fork (leaf 24764923990) (.fork (leaf 18322554976) (leaf 24765005920))))) (.fork (.fork (.fork (leaf 30939021408) (leaf 18322686064)) (.fork (leaf 22080782448) (leaf 23691395184))) (.fork (.fork (leaf 25302007920) (leaf 28523233392)) (.fork (leaf 30133846128) (.fork (leaf 30939152496) (leaf 31073370224)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 42 0 22 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),⟨(endpointC h 47 0 7 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 37 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891942512) (leaf 21543977080)) (.fork (leaf 17651695740) (leaf 18322784380))) (.fork (.fork (leaf 20201832572) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 20872921212) (leaf 21544009852))))) (.fork (.fork (.fork (leaf 22080880764) (leaf 22349316220)) (.fork (leaf 22483533948) (leaf 22886187132))) (.fork (.fork (leaf 23020404860) (leaf 23691493500)) (.fork (leaf 23959928956) (.fork (leaf 24765235324) (leaf 25302106236)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 2 0 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 21 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 37 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩,⟨(endpointC h 61 0 49 0 (by decide)),⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26107412604) (leaf 26912718972)) (.fork (leaf 27449589884) (leaf 28523331708))) (.fork (.fork (leaf 28791767164) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30133944444))))) (.fork (.fork (.fork (leaf 30670815356) (leaf 30939250812)) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (.fork (leaf 31610339452) (leaf 32549863548)) (.fork (leaf 33355169916) (.fork (leaf 33892040828) (leaf 34294694012)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 1 1 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 21 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 42 1 (by decide)),(endpointC h 61 0 49 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),⟨(endpointC h 61 0 59 1 (by decide)),(endpointC h 61 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72019286728707) (leaf 72022507954179))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4342021) (leaf 8246941245443))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4374791) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (leaf 40133315338245))) (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 653673446877058986332691415044) (leaf 653673445696395303623195672580))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535120011273) (leaf 4227337)) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 25839664226311) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (leaf 61028197326863))) (.fork (.fork (leaf 4260111) (leaf 4374799)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831881) (leaf 79715733970953)))))) (.fork (.fork (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4342033)) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 46732801155093) (leaf 683387635040034771392100712452)) (.fork (leaf 64327134912533) (.fork (leaf 4276501) (leaf 4325653)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 47832446984199))) (.fork (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423)) (.fork (leaf 4342039) (.fork (leaf 84114854322197) (leaf 48932092846089))))) (.fork (.fork (.fork (leaf 85214231765019) (leaf 85218258313243)) (.fork (leaf 85218258542619) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))))) (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 52228882915343)) (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4292895) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 70925010083873))) (.fork (.fork (leaf 54428443107331) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724199943) (leaf 727958917284696616160911966214))))))) (.fork (.fork (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4358439)) (.fork (leaf 4374823) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4358445)) (.fork (leaf 61027123585067) (leaf 61026049810447))) (.fork (.fork (leaf 96210421899279) (leaf 61027123585039)) (.fork (leaf 96214717030447) (.fork (leaf 96214716899343) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4374831)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 31339772813363)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 66528305684533) (leaf 65425170161715)) (.fork (leaf 65424633258007) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)))))) (.fork (.fork (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 35737953558581) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 772530199529254877038446444568) (leaf 772530197463219540782976663576))) (.fork (.fork (leaf 70926620696633) (leaf 4358457)) (.fork (leaf 4374841) (.fork (leaf 67624193450011) (leaf 35738222026797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 33538661785629))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 34638576148527) (leaf 34638307647519))) (.fork (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254)) (.fork (leaf 4358463) (.fork (leaf 35738356228129) (leaf 70922862583865)))))) (.fork (.fork (.fork (.fork (leaf 35738356162593) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511814691661852196868)) (.fork (leaf 802244386511778662864833232900) (leaf 51132995575877))) (.fork (.fork (leaf 4227397) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 4260167) (leaf 57729259987013)) (.fork (leaf 57729259970569) (.fork (leaf 57730333745161) (leaf 812149115899509319876720754696)))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 62129454063689) (leaf 4227401)) (.fork (leaf 4342089) (.fork (leaf 50033081294923) (leaf 58829174317131))))) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 4292939) (leaf 4309323))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132458688581) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556239)) (.fork (leaf 61029271330887) (.fork (leaf 61028197523471) (leaf 61029271330831))))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 4391247)))))) (.fork (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 62127843434573) (leaf 44535523155985))) (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 44535523123217) (.fork (leaf 62128917192783) (leaf 53331750412305))))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 53331750395977)) (.fork (leaf 62127843418185) (leaf 44535388905489))) (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 53331750363153)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 70926084087889) (leaf 63227757764691))) (.fork (.fork (leaf 64327672045637) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 66528305946709)) (.fork (leaf 52232641470535) (leaf 65427317907539))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 53332690018391) (.fork (leaf 53332287348821) (leaf 66526426882133)))))) (.fork (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073))))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 52233044189211) (leaf 51133398278171))) (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (.fork (leaf 50033349713947) (leaf 53332555817045))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555817037) (leaf 53332555767885)) (.fork (leaf 53332555767837) (leaf 53332555702301))) (.fork (.fork (leaf 861672762837914890463374573596) (leaf 4325725)) (.fork (leaf 4342109) (.fork (leaf 4391261) (leaf 53332690034775))))) (.fork (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 4391263) (leaf 53332690051105)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801482793059) (leaf 124801751228515))) (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 57731139264581) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4358501) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 65427854876711) (leaf 66528037642343))) (.fork (.fork (leaf 62129454243913) (leaf 66527500755017)) (.fork (leaf 66528037642341) (.fork (leaf 66527500738633) (leaf 66528037642313)))))) (.fork (.fork (.fork (.fork (leaf 70926621089897) (leaf 67627415068771)) (.fork (leaf 61030076801099) (leaf 62129722712109))) (.fork (.fork (leaf 59930564993069) (leaf 62129722662957)) (.fork (leaf 62129722466349) (.fork (leaf 59930162339885) (leaf 62129856929871))))) (.fork (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 61030076637231) (.fork (leaf 61029808201775) (leaf 69826438094895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 906244044492244896076461097006) (leaf 906244044492249402425136169038)) (.fork (leaf 70927023743087) (leaf 4260207))) (.fork (.fork (leaf 4358511) (leaf 4391279)) (.fork (leaf 62129856946281) (.fork (leaf 70926084202605) (leaf 70926084202601))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 70926084186217)) (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 66528306159701) (leaf 66528306159669))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 921101138278638931019851006004))) (.fork (.fork (leaf 4325749) (leaf 4358517)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 66528440279095))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)) (.fork (leaf 4325751) (leaf 66528306077753))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4391289))) (.fork (.fork (leaf 137996964618331) (leaf 137996964618299)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4358523) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 69826975227999) (leaf 4235779)) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 107211444477955) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 4571525) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 92918464454791) (leaf 92919001325703)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 88520954880137)) (.fork (leaf 114912455172233) (leaf 128106594902153))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4538767)))))) (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 88520417992841)) (.fork (leaf 114908697059465) (leaf 88520417992721))) (.fork (.fork (leaf 114908697059345) (leaf 88520417976337)) (.fork (leaf 88520417943569) (.fork (leaf 114908697010193) (leaf 97317584773137))))) (.fork (.fork (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4571537)) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 119311307055253)) (.fork (leaf 134704470073493) (leaf 4522389))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)))))) (.fork (.fork (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 4456855) (leaf 88520954929301))) (.fork (.fork (leaf 101715631349911) (leaf 119307817394327)) (.fork (leaf 88520954929177) (.fork (leaf 84122774085657) (leaf 88520954912905))))) (.fork (.fork (.fork (leaf 88520954912793) (leaf 119307817394313)) (.fork (leaf 101715631349785) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 87421711769627) (leaf 120407060602907))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 88521357615247)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 88521357598865) (leaf 106113677910169))) (.fork (.fork (leaf 88521223381137) (leaf 106113677893785)) (.fork (leaf 106113677861009) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))))) (.fork (.fork (.fork (leaf 4506023) (leaf 4555175)) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 128105521160357) (leaf 1049843277800734667185862017064)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4555179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4571565)) (.fork (leaf 96218744414351) (leaf 105015105872015))) (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 131403384938639) (.fork (leaf 96218475782191) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 133603213631667) (leaf 1074605100974805312646807699506)) (.fork (leaf 101717107974323) (leaf 4440499))) (.fork (.fork (leaf 4473267) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4522421))) (.fork (.fork (leaf 100617327796375) (leaf 135801968418983)) (.fork (leaf 100617327796279) (.fork (leaf 105015642742839) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 100616522358839) (leaf 135801968320567)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 106115288719541)) (.fork (leaf 101717107974313) (.fork (leaf 136901614297269) (leaf 106115288719529))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 102816351084699) (.fork (leaf 138001260109979) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (leaf 103915996946589))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 140200551833775)) (.fork (leaf 140200551768223) (leaf 141304358510783))) (.fork (.fork (leaf 141300197744829) (leaf 106115557171361)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 114912724066501) (.fork (leaf 121510330736837) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630))))) (.fork (.fork (.fork (leaf 114912858284231) (leaf 4473287)) (.fork (leaf 4587975) (leaf 128106595147973))) (.fork (.fork (leaf 128107668906183) (leaf 128107668906181)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (leaf 4424137))) (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 129207314784459) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4489675)) (.fork (leaf 4587979) (leaf 121509793849541))) (.fork (.fork (leaf 130306960629963) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))))) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (leaf 4587981))) (.fork (.fork (leaf 113813078204559) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (.fork (leaf 4456911) (leaf 114912858317001)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132505178595529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 132505178595473)) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 1148880900271092483464258715728) (.fork (leaf 4424145) (leaf 119311441764563))))) (.fork (.fork (.fork (leaf 134704470319253) (leaf 134704470204565)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 135804116066455) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)))))) (.fork (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 119311441764553)) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 122610379350171)) (.fork (leaf 138003542139035) (leaf 120410684874907))) (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 4424157) (leaf 4522461)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202699612367) (leaf 140202699579599)) (.fork (leaf 140202699514015) (leaf 4563499))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 128108474425541))) (.fork (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1208304440598833875863278780520) (leaf 141303956250857))) (.fork (.fork (leaf 4588009) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 129207851638955) (leaf 130307900154029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 132507057627309)) (.fork (leaf 130307497500845) (leaf 140203907735783))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773485263) (leaf 140203773452495))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 141304358904047) (leaf 132507192074449))) (.fork (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4530727) (leaf 138005152948451))) (.fork (.fork (leaf 135805995344083) (leaf 138005018599603)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (leaf 4424181))) (.fork (.fork (leaf 4522485) (leaf 140204444672243)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672215) (leaf 140204444672183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310192311) (leaf 141304358969591))) (.fork (.fork (leaf 141303956300021) (leaf 141303956283625)) (.fork (leaf 141303956185305) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 4424185))) (.fork (.fork (leaf 4497955) (leaf 140204578857147)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611)))))) (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (leaf 4465183))) (.fork (.fork (leaf 141304358985975) (leaf 141304358985951)) (.fork (leaf 141304358985919) (.fork (leaf 140204578889919) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 140204310257855)) (.fork (leaf 1262776220732490710621275799678) (leaf 4432411))) (.fork (.fork (leaf 141304358969585) (leaf 141304358969537)) (.fork (leaf 141304358904001) (.fork (leaf 141303956250817) (leaf 1089541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1400875))) (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1777753) (leaf 1794139))))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2089087))) (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 96216998600721) (.fork (leaf 99515533533201) (leaf 100615045177361))))) (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 137998977949721) (leaf 100617058443311))) (.fork (.fork (leaf 99517815234611) (leaf 138003004481621)) (.fork (leaf 138003138699351) (.fork (leaf 16912449547) (leaf 16912572540)))))) (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 16912449555))) (.fork (.fork (leaf 16912638076) (leaf 16107462768)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 100067638165556))) (.fork (.fork (leaf 116560312827956) (leaf 138550545711156)) (.fork (leaf 116560447045686) (.fork (leaf 138550679928886) (leaf 116561118134336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123158187999296) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 16107724912) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 131954818023496) (leaf 138551887888456))))) (.fork (.fork (.fork (leaf 138552156323916) (leaf 123159127523406)) (.fork (leaf 131955220676686) (leaf 138552290541646))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 138552827412566) (leaf 131956428636256)))))) (.fork (.fork (.fork (.fork (leaf 138553498501216) (leaf 136355548954736)) (.fork (leaf 138554572243056) (leaf 138555109113976))) (.fork (.fork (leaf 2695179) (leaf 3022859)) (.fork (leaf 3088395) (.fork (leaf 3350667) (leaf 3481739))))) (.fork (.fork (.fork (leaf 3514507) (leaf 3743883)) (.fork (leaf 2695187) (leaf 2236451))) (.fork (.fork (leaf 2629667) (leaf 2695203)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3350691)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3481763) (leaf 3514531)) (.fork (leaf 3743907) (leaf 18322194484))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 24764661814) (.fork (leaf 30670241846) (leaf 23691001920))))) (.fork (.fork (.fork (leaf 25301614656) (leaf 2236483)) (.fork (leaf 2629699) (leaf 2695235))) (.fork (.fork (leaf 2891843) (leaf 3022915)) (.fork (leaf 3350723) (.fork (leaf 3481795) (leaf 3743939)))))) (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 18322456660)) (.fork (leaf 21543682132) (leaf 24764907604))) (.fork (.fork (leaf 28523003988) (leaf 20335738966)) (.fork (leaf 24764923990) (.fork (leaf 18322554976) (leaf 24765005920))))) (.fork (.fork (.fork (leaf 30939021408) (leaf 18322686064)) (.fork (leaf 22080782448) (leaf 23691395184))) (.fork (.fork (leaf 25302007920) (leaf 28523233392)) (.fork (leaf 30133846128) (.fork (leaf 30939152496) (leaf 31073370224))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33891942512) (leaf 21543977080)) (.fork (leaf 17651695740) (leaf 18322784380))) (.fork (.fork (leaf 20201832572) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 20872921212) (leaf 21544009852))))) (.fork (.fork (.fork (leaf 22080880764) (leaf 22349316220)) (.fork (leaf 22483533948) (leaf 22886187132))) (.fork (.fork (leaf 23020404860) (leaf 23691493500)) (.fork (leaf 23959928956) (.fork (leaf 24765235324) (leaf 25302106236)))))) (.fork (.fork (.fork (.fork (leaf 26107412604) (leaf 26912718972)) (.fork (leaf 27449589884) (leaf 28523331708))) (.fork (.fork (leaf 28791767164) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30133944444))))) (.fork (.fork (.fork (leaf 30670815356) (leaf 30939250812)) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (.fork (leaf 31610339452) (leaf 32549863548)) (.fork (leaf 33355169916) (.fork (leaf 33892040828) (leaf 34294694012))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,304684727966718078444015619,2795589178279578608743152335584827031729545696354209435657,43567507215594198805125342282715147,42512821916204311943080085215842316,2341300876828104719811335405163223560130575,19180040270022906191279623248289334568771031057,180786690887057399296261375476134842387,32886730854116157514563312765433374896712696565784,4496476306026850073976747790361,13470597561010530488816491844017154292746227741,22068687851214777970012097658523681,281815159094122286975633414628268478501,204715716399240931661029344854877540391,180781498580256658232740009300354928682,43567269502090665129625028923592748,180786691055414826934773596026428461101,180786691055414826935007800800579948591,180786691055417244786286724495748370481,3169205089899514502266808700978,281811994949073091083036218040371122227,34400878286054996355003299541553206,140940972090,143085244475,3644650234838908657026756775998,36602664120129122504771,3644650234838908665822849798214,24989711405599679413259709092335689,42269670743487100654289191162679374,281709381793815306047623253,29856826167367962444069992996016215,146311647324,281811264772426257750606996552715341918,27304225998921011302497,3644632100508856551023087980642,307072357253233727294579514814862135396,2341300877964058310528334680027441021751397,310731571538922934552498278,285803329829589708031888176537700601960,30506011840789780518678424959225963,3288099320137791868688260272236,3288099321908733349556975439981,1484759985806680735895459857299617038740705919328587887,3723878398533872701730916634738,2991094064391856910206391095412,3268289863133344097525284802677,26854801702185222375792807223038073,5843372422724751833345465178456228494026313853,304677643984648196863725695,127620898252338543690742159934210707585,10397551317006367000822953176407099044461141174114772586629,233962301564917945434128989302559871110,310731127754063919785185416,304676610768885474111000713,2341300881777161219535163002824500014649482,233962301564954213651349200758264303757,2206991148294064896001969964121238533673771585601999573135,3169281252668872079474821173394,25962752021863400093065534578921621,212692057335377215059369014069516308631,3624840776063483376198047174809,265862232723678548598829126245079847067,204715715834702797636837746145349111967,3169205088866370713557492830371,34401264525765547754731697400451237,26936109646286007343011323707789480,43162096766047774152942870219264169,24989711368122979023220606944546987,24990355211806855621439434022064302,2308641084901010426155525582032168899842223,285804709201814690946484862032551547056,244597423605431251298635693903765213361,2341300877964058310528334680080217579884722,220668398865760987745790957904384790708,43242750948432238402841872903016630,180786690857339584946068513693184037047,1807715528375983369304425462182405211590842,40242836255903469238386607994998973,29858083935000943687662457752916159,271180037251692689122488069898568995008,271179793743935201531046476141237637313,3149471794041146863022618120387,4199373111202938668743448072388,34401432955729768821830085427597510,3723878398533908730527130325198,265862476172014914599720371986606067919,212690516010896621932307325074059301075,50624482917374825577117024631034283305277406995734014407348437,2559092895774950292349103764194101960577240,244597423605431250413191978365706735835,265862395022569459364472591800288678108,40891873370475058345391996686602462,265862475835286759219624245176182509792,329669314667782341886507307093751009507,32454242362093741088905258800255206,2341300877963929563555027474510490168103143,25962752089563983969351706162401516,25962752089568706389893164498194670,754363580306989335672810803021516055676202065160179952,271179956122054274810828167504234025202,4912455596463784758257670164724,2341300878207387803441047987334787848638712,2911758289621937579575088451833,334986145461866096401557601740264313083,25962682735907564155164629111148797,754354809512866131716417206616317990087034840102605057,180786691213871151963536491380830638338,265862476172014914599720371987683741957,25962603507745050016945417319125255,2341300881777161219535163002771723456516360,4991682551232965217129942749449,311059148824479106845913790120268009738,36348603640774365979220955191316748,34887794776707811614253449079099662,244597423605431251003163465779297947920,25962752089563983807211123655053586,904032306555553959086944797447808493758212629883982101,41657524977320113908159717963498964063937754140954,285803329997958016003047179914728378651,42594189297145527381072347183255837,34401314102605517420796239815282976,35374632025900666463176820036079906,244591987919657472650655796081387278627,4575714140242945341170752360740,249914984625687903935524994637622907174,4912455596463820795857493037351,244587769029903480873579303445681705258,244588337076025290608459886472533020974,334986145461851585601670849906387718447,370210443416458358808805038768969879856,329669314529127012267078770800868200753,44542568424457712653901311507501363,113278777098418822272698911679437475072252835991863,40242836263157024156124961383420217,40242836246231324181125711494943035,41945152189828673927506035142103356,1807715528375983369304425462184607456072000,38133366589275718217158620500136258,10544766670265815057580245487241964792448763014180277588292,4555904682500627811459051950408,2693952182760441666778899550539,3268289863133308068728265838924,40242687689799242288995239051301199,4912454387537965143628763894098,291121134486348403863161126539186868563,4199313873395037688543783948630,364893531433318695317189810527848501592,2911758290802529200292499755353,4476666848432088471460024291675,3704068939758483449699226030428,29856974723799453788243500499112285,24502874109260193320881697697501535,233962301564917944991317048545599983969,265862475864968302991017218532130722147,754359194017756354329787078464950736952285780021285223,297767842768886324675532517439380132204,3723869935167475475813290905965,1481023850745307100354381416260042962178414,1101580559825538042718301262144090851154053824177017201,26936099741556029352577140663914869,92084773446028141190846690888552808509841895985529,265862475865002157194043504385235358075,180786690877146625427060612515202601340,25962752089563983933327306921513342,754350425007888804793213646610518458368510330698928514,1644360053834124834132871930343372253204867,289791419692923541869961864077247123845,1807715528375983369304425462182401990365575,362235075679462368285721379428263399817,281815158995077412869076046160164295050,4199373112531194322840518398349,42837340469862738669863241236418963,43486615319706200879726026239840662,364228917673139742095077090018683916699,366887373664709573840884704139244605852,44461359499843887198057040104984992,45110396607160740651623352146137506,45110475893359959425771834543509924,45434994447018386152554990564086181,41944676733798531495709248820711846,42269195287456958222492404841288103,42269433000960491897992718200410536,145237447081,145236660651,145238757804,359576619450179031825574582286727123373,359576619687892536539913765307702710702,43893452030941640426186517068976559,146311582129,362235075441748863571382196407287812530,44217970584600067152969673089552819,140937695668,42593713841115384949275560861864373,142014452150,42918232394773811676058716882440631,42918707850803954107855503203832248,143087669689,143086883258,143085048251,143085179325,143086752190,143086948799,143087538624,43242988661935772078342186262139329,144159773122,144158724548,144159510981,144160100806,144160362951,147385979336,147384930761,147384996298,147385323980,148458672589,367551987424888527062997424648409190863,44867007691916920606535985130705360,149531627986,370210443654171863523144221789945467347,150605435348,150606221781,372868899408028190554612652889530569176,372868899645741695268951835910506156505,43243404621879115461828206064210394,43567942984996317577863393238553051,167493600068568106667903728027558973916,42513495399111735134625541478879709,43162037289307330768059620097659358,167492788613715547790515867301322297823,43163225779453746131677400647471584,167501226254634700615339458422335738337,44542112777886345611356556604084706,45191149885203199064922868645237219,45515668438861625791706024665813476,167498630502384936122017563281205629413,43893095480028267547037878207058406,43812342201985809133755960339599847,19148456740462739700920832449974760,19148456740462739700920826275926505,44217990394058842542234905365320170,44867027501375695995801217406472683,45516064608692549449367529447625196,167501875925639862725580610421598851565,167502525438183862775128340907517153774,34401264526974030852492955592593903,25963197756440607443559670334099952,40242836246231619887554211526119921,32778869862939138612074338886488562,32941129142186498798633550201360883,2363088258262086410022882507213735972114932,26286993318058866233089087030530549,26936753373896771997326899487871478,37159692081219635016118158491750903,32291636424574613711617968346075640,22392612131991751801903780575941113,3089975717721452691906410320378,3169281252668908119266956415483,3169281252668872081673844429308,2614616411533125862831633338877,4437086614293784211702045217278,4437010451524426632295009489407]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4253774225190188197550262384264491297310184829148325808158417293247554350613405390352830944609683403639338927669985922388349448830384079882132797100487867109963754278750177698031754210971033196338051788727454618220096578056623507092047796088964763526811777828669872629532888802533518354821827184683982396049264019966355012996627134023993519394858107815582319195346174022491806530460429229145853206577519452099130541414141191775439899124976514312149831050339910780222021407553562440823335588492983969775337060378180435003915330584023012407572014434216562845291649901127754515615787563806824127414997069262564341074828132278721573440266009682793444169949871827121058520925877017939421890290188876685541445014438861949416723207924221465829356943501564547651059526064808056071998595492218699878847993653120034138498075084809675670919022937651521292841701230786680661278483365828790470094302140340719706979858182178577694776183391641931150804051807881620425199256085702974424958070257921524820837962423907540560872348940729786161713922578666024126168126167983022615578299744942016800338519768916693239380376828186406129238872906150931405707565148896552069882012818635813609307418484913474490563315995654443133712092895093423802376563157016963443378034191664660983378290871469675451335017252728097479802153716202188234295006718868997893372032153285242577094661310929389588949593930322046959018440970412454904167182031856493976026839396667721627156038464656983288942546515786890094225731644638693614560327475533192395186779756181820020549798289068921080026518640696554900290658161403792960935562551628852890399464552660667149684546406437791008092119985026969840383687529118166332135359044019638333438754861945304275581343015624177537802523429145610702906733071086753032428645426555447965495178677612714358001691190880356547703228616820681840181049967357707194776666897494253438220530731191182546512181218394944405739992307185735519331299999286972383170490612685795893544044047448196231872702387633664600622846436965616260694541032904776187885663419929014777916304567933246437500152534588227277937264029962519869890901676776129121461015427547894989833498232374519190548292779904311830626508867674003731601322624369212738551502130975475151433931641703762193190989462421248935553020044854852686051474407106010427996983943984464710574967239932155641130257599979651278120694492106774916074553999921656802017847748729450844840039145800155193520416015899745955456067541334115683161671715128673765864651227015913673290360883004065356656663453535113161755519575486244796355688589726334238258659443613469726210605842400879875153213953581620984316134068649264862403681249908122445365934655574214135142141521994215731810092134409765447000172323218709467134637871344507018324347294168528795026594806510880489681983867528372303823946759514257802450033033082390644359406213948005065141444434064593687290024268175504292855194444854924275049506907898345761679494389193662268196512405916865251546965663052654482242820653125688440674142763315727384241580354621594794679784211643939996518371291824226991672498280567367188814567474699772793001708823196598940251499509738216422551470038461204997870872856060935777613964746106128798852769876436182751753529852838395465467765046218597810347965190756208354869724101795135954522130920805026055296290219596832976969236958918007416171505562776187936395313979654673548853848925273080789187660444993045818034955078098836727412520504313864887943778789609951944017850111886799577127121522723882738908502690284061146781498218378384769442139399937317352113538046680894883666257479030084831079683876059570488518116518140778021398322267911992860424473926988605191365998565733525167273586908404579202606448356985451464379426011968834015265133648640046671936039119171619568697032174067848881398639461411553607964756735217788900527809602133975342767705411446516403538018219295788748981340210124501144269733909821146081396744982509887230122550516664100649033906351951140888531634211772950750311334339600655518663595121840424969418610717392745886611998312162729582760166051447709115556825685079245167370362226790343836992157518238)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4437086614293820249297304687104,3723878398533908730527935631873,3723878398533872701730916667906,3723878398533908756916214698499,3723869935610413541557664485892,3723878398533908756920510714373,2614577723545570838075144278534,3644650234838872628229737812487,3624840776211147409582807519752,2674044787859293618926168248841,216680227991626147812073671582868935178,4516285765982939033117443494411,4516285765982939033116906623500,4912455596463784758257938600461,3941811461496542637806823084558,3941850147122770305940413682191,3307908780684068547398021354000,3307889435804919377075756274193,3307908778618033211142551573010,3307908780684086572792720855571,3466384448673483194015612342804,4991683760158820860556136419861,4952064842608042356492755145238,3248480404358026903089242706455,3248480404358026903088705835544,3446574989898129970780940669465,4714380351965818014969986159130,4991675297235325671585865273883,4991683760158820886948710453788,4991683760158820886944415486493,5051104882929962842485103202846,4516285765982812925730270482975,4516285765982939033117445460512,4575714142308998702820923478561,4516266421989107470946063880738,3288099321908733349558586053156,4555904681762703998716461060647,4555904683533645479585176228392,215350837716757361802056450171237143081,4575714142308998702820921643562,4575714142308998702819847901739,4199315081582879438439014732333,4199373110022220940639400628782,4199373111202938668743985861167,4912455596463820795851050586672,4912437462133768681051288769073,4833217762395335503453115126322,3684259480983130226464554357300,3090043417567351111140193866293,4437086614293820240499064181302,4437086614293820249297305211447,3169281252668908119269104423481,3644650234838908665829293298234,3644650234838908665829292249659,3307908780684086572791647113788,3307908780684086572792722690621,4595523601084369933857034867262,4555904683533591429792578015808,4555904683533645479586786841153,4555904683533645479586788676162,3248480404358026903089244672579,3248461060364195340917863092804,4496476307207441694694159094343,34400878289681773813847194585010761,29856826167367962444069992995918410,3723878398533854687332139700811,28559851265248772635984480359682636,25962603507745050016945417319617101,281816538684205374286563181400411247183,220665883688486002845391156710414389840,26936159182022499016046890506031697,34401432955729768767786889899151954,29856974723800339592255804840251987,29856974723799454148540266781774420,3169272794910591342927906902613,34400789156790314666822143133880918,40242836263157023597555461481075287,29856974740725743464459209144701528,4437085405367964597072870511193,40242836246231324739633639013782106,4199373111055364716153771659867,220668399459958907385740074008964403804,34401264525766285732600836907078237,220665883688486002845391156707193164382,40242836263157024156124960578114143,37484418610013882726389100929552992,40891863459700451220893261931188835,244597423605431251003163463579737821796,28559851265248772581947881634042469,92084773527703884863265257419763031349792543216230,36348613619248818930118715507741287,40891863459698679883016460899717736,754350425007888804793213765458806858863089866888385129,181245115454917082018488752111769658049384592708202,1269232338501753784280145374108639786889889920920588907,1287202962678927056298359362745851655836206944544625260,754360656589960142467069272452494732947959317037716078,26611551472501989533895802172478063,35374939035030261663501614721929847,34401274451047560024702330778980986,29856964820279139505146324918506108,36997412994932974555177245632369277,1484759992229295328477018051158059450253077572833776254,181245115373247317681273681939249965361282342621826,2896563935180329289225474785376220488995459,27685996310166247366034910580650624420780673326820072931229854606467247489880150250128,2341300877963929563555027906908830953804433,34401264525766285750615235419706004,6253336173601333798580968969486533119197025778808425124504,244588336937369961579110928389862036122,19983776327666737325173413738646118295877882529,2945651667104091047748243394139368204407459,890303139406834698994697827677537082570347201492260048647411372711,4575714142308980668615094538920,1269208223501768491332862749197987745746325214986572457,265862395022569459069324686621476655787,265862395022569459364706811967606887084,19180949504507318879431666278502548461569086126,29856974723800339718400574065513136,30506011840787713996911619969028785,37484418632984506334753980345160371,37321812696675042520708286523019959,50624703596732710265112618263796155238288601334319262392521402,36997244631460116396829827500610235,2983765290179405879533736452543422752723645,6253336173599727785542633847259136953525308973761288835774,37321812696675042628810070742700736,5531221893601067047596593882825090231511880386,244591987919657472651178308204752179907,29856974723799453788243505062515397,163707363415856724000925370810305104239307542401736,212690516020836410021178806148493480649,281811670430531522800075408498838901450,19983776343617473274592404213491803012799566541,30506011840787713996916018015605454,5051104882929962842476510155473,157122042436485520159703673733862617460938336801490,297767842768886324380384625457659941587,329669314667782341296265610299314705108,36348613619248818930129712503493335,1644360044828120950642380898005081282351832,41378651200962698327495734434960089,2341280274929994897358997897899396608463580,3644650234838800511252675728095,265862394982955378107502585576793051872,92084728773755022908915212091900692158203463340771,92084862550995648721897836726678556756870822761188,92084773446030799646838260720298616123962456675046,25962752021863695313050305719440103,28559851380096725463352052007572200,26936159168723281982628836965651179,233962301564917944105729211220783796973,28559851377683448706725066174370542,1287211731689061386546065902521368541196404962178274033,34401264526975211570229864594412274,24443005257147421820573523649651928849778086643,32453598578867518377523693843092212,8141604095638547892120304075643675190909192072249525736186,3211666673355196804509224523548354820213674748,3054542023950636290681429926095602449257214,5620408538847735341439116704470729969573630720,26854563988681688700292493863916289,200727544564406592507241439458740343556,28559851265248772599960081387229958,22068687921332918247471179847045895,204715715834672574343773432228915319562,174443973988401363246565036099699655027577094983116954663274222348,4516285765982921018718397141774,3288099320875715681430851162895,43486476661956663344217073532375824,233962301564917944991317059540984763154,32453885830526723783090145503744788,34401432944849288871359028661457687,34238985495089327422093531833013016,1341090720299871455868478214488672755377476238050759452,92084862659901958901055919439085961353863353996062,34401264526974473646414915732411167,369546073282943220349425811689477051169,36997581374121130480728698708562722,372204042546194121397460360335843201828,25962752021863400093087530986476325,32453905642403350847595833979310886,37484250269511353028505781443957543,4728248039213607473803321072649480717419746088,265862476172013705378482625205320028969,27748455804794756830026510030836524,36348613619248819002193903611188015,29856974723799896564089489206973233,34401264547527393225536329593557810,36997412994932236667391094057833268,36997412994933269703086823031706421,36348613619248819020208301852234550,36348613619248819020188510105637687,269408099156990343750078204944663368059641247310123839,3666789717468756055520180534594975302442822852179804280407148453794627,6179704543141480241560527648840937354624989926459734627140,5268825141150053860269454463813,196210475538831934647383962920441103879536285684550,7405832655303098032860191660972618321080153553078332101447,7405832655303098032860191661111268814701209764465127920459,4575714142308980684023291908941,41378651200962255605622576806564686,5797086282011421563807322980385777983700895193552650077653144172893013,37321971167507623768772758745551702,168821191800840131848027118312841203506587338117977,36348603708474949747400941826478938,3248595254672217664877706351451,20989952763121175126978464644783072899200013649597314367425502346009653873961116844781405000516682342160565180687182156731800538006983533,16414829489969283978913743081716961676645405551,41378651200962255605637966211027824,5051104882929818692104062997361,1269208221762310363853632150480827911124042426294211442,29856905399157254167244872430818163,212690516020829156466243086382749717364,233962301564946960096377471987784618869,233962301564917944548577176378059789174,233962301564946960096413500785340453751,4516285765835455165716335203193,3723878398533350242383841366907,297767842154857183824535649307485180796,10544766676478624438165159962418319496776630366195948196733,25962752021863252519134941309997951,212690516020836418285482280756957942656,134470283546630348015702813886870229444198434116484,1677031148742631301095789977472634523882374,29856974723799896564157659196330888,2858452309922845671490145923197958590894985,40242836246231619437187652528804747,329669314608361220295993045049566204813,4199393671353677495840956224399,233962301257902770029004739477326795664,281815158925738261787975545995378299793,297767842768954025997386648549674226578,36348613619248819020208303999816595,36348613619257083251634114519372693,180786690877146625427060645501893612438,70713415545545460784008519118240854196401973908633625456546716,27098388734991847698855393933857694,329669314529129430118501833881687593887,697754600885477211883748728502318361937412927596475701243161383843,233962301564917945138872986736766784420,40242836263157024156074383580238757,88431287059663199561875624992787363496949429113766,10397353766926175210673672391247592793198749292705414943655,204715715527663444600999124053932512168,3248480404358008888690196353962,200727545039799746109219751006428500908,36348613544294680262263152507917229,36348613544294680208219958858781615,4575714142308998702820919317426,20771683340099616241323940203467701,156864157617870762744337563727712850870,85178064500997042872472319033092063620190626613237173457097677,156867321792614804282106803248229880809,14952952340698979495960830996376568731690583548916798826703743001378480038233461003883572704973804,1867708331954075585965158213885981160788838832327703290879634398604675022413763569,110488122143831165721035378545216818964903537554301167273767518034175673982895469001620594518504426517194516639316283033833075531198145173580192292115455]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 91309590838808113746695287300491897010863085333112653845761772181938078990239301971446633240394858816355599570455193149800496842767107645781983968787188990715074319550572674020241444066837262616923259482889995120428602342566770762406950507144080398425353385124261759408510409920994086473306182739778940539637387183001495281215652404512258452502382971387592438592341986331640807512137082184372077372725843082014031545103969655390878045956741158844850580087663550387339022698249074522203463311358557240484942888934090897836004906077807346334652111964600835065100905223979924914773950138300156236026919298039610692499925960436504823236804841906594794555451074769669991063859145379086257741783706751541868810855437094933994900476625337660442438473733650264704156491108646060563755481704691044706505475961465042094172896515450173069760784494982454858356008100559513555754312266581840063166871145846416002113279407424538423536294279822638515693306718177135929273362242440045965503222854387257086132222269784832005390015426087580220178811311812357301242751341314543325638819015008596616484394244956256834108125637576184176977016957218813507967659610527114902470833619587801580623173871590676096051845168673162900502397313841062255666870346803225616800555081307760145095959329857576093927638554202425136744431377821357852191210849430265140825797093699866257958703996180913352775135531877244201495032406077961179035986540293688596353685237848787109997536585680966488285062423844891685264213175261406061249348483735538884195798985633608437325760563093013531829346336457199620950227563528177503053105363135299554471905510756687729255010926076978621857515375067931190514799784092279669552251096003205162293147639709953952183370262736061811344714516714079896170060724558505147457412164463076467783909298682312061384863362734040079674368051063107482950735466064113823953727461043374999356870040654031514527813826434680495585590912905478011149044623285717244495970140358289426089996029150353528142285021080964657638116947278644180029485425429064350627927044898889043476952706549735894000673374653274558169009739293729206118279690975772232756364962342623386195612416538063553044944095550434141769159466447925416536060489755072192231248219122338014733295087126456328405072158979001944880400661096169098478085237525077761553392600306408435650926628536622044706642338902349159307181515456891743908430945680274091698891393711360510532169294300363778673227180321332046378733089975926692353583061481516001134614585130043319669686728236785805854234046578204511458582372581663465558626298049302873877555277841849243235276976789020784735546655730531184028854597394643090251587799983456890831305526565133507348041155677352347205478412535978814443756844853467710829783924571408290433761813256029987985717610831737339882209413249165444410994172445332748972563939859476392388634575058942786263368480356095734627652319157033467880928067900330481003140871818457964176208473935062476750916251684648491977137335236244184852369137756495622833125109400006117924280497878643387406131287722819140703460995345248460140782496936583685406828333042636509321620979504793293447724810685004603860260237396090711445288407819656690993445455514149627103545143569370724792917863953778655891938373052227365112957556202726040626925696388346163584407024802974799892776767948988125452991496158359183095698075973568048975191429588772005690548336913836494879739227780588652101561344549919781175140741065116252092277760683246243271351391513312318551056462860892219795080242337417265308115710182383251802947776050902098073203243018095685098590894469252016352613669573587938017858481390730698211949469903389626176588202786401726168049298284409775753456717488121707501534003064556698859875343679554919552997689059172554795974476742784319034809336315110618828875957119518430962783651689908958047571465131359311360012028376726866480833098519579145187986574500377149057964122063783015784648634045258630804428396801315755655254)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [5358087406120805716087221326851,397739251164516792961963045,19148842992262549350840910433326141,2989207809501816105697642593089420363961443,271182714529760371142984030935738750416,170161874014253134175289824463968474584,353583896776798888393265819896591226340,1101591521132577405905500351510456731693201362649290215,4575694797429831498292830639592,11240795298959860601965833106436535297798706665,2177945404801433382491942101056731835012589,573444381025842001777857164766312311646855747511493235333898396822742485857900692618075715158350026085874,754360656991438892249641469608227899271229415108777459,2337505251030925999026462627318,233962301257902770029004739477327877624,28559851247114885305742838762870267,8411377955249038355712844715529880809752837177127325710205077127568078166455183386760069622371839]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9606599658946017068553632815119302330485446403026676159266715113175043506992748369952197891150352996729691945811239955422178153471123805137371812952168416928048964717229690404004160302919331605498693659638383321758808972040730513323403351996306815097819030101928244431085062130244507127784924152141008711437161459222114141491837759502235265913431813655479322871468690935067074032342010953089156143244726080734817430989894195755007080164624129616394226131068920465274700452998165964263786002253124462255265309933343706364707998125649195637656370867856952890858735159003667811868879564113496828334314335661617118762505017340766299321217418315636859221630950618954692527868961300976570797817602056554035360422596639451278954888068411521849411549597856831775700271426863507576113297837889808371674962711966162332266706061819760633834710298848593764155755734573628509279368408857466038560353434067691382715976265240653912106727814645867873720643997802412633307188508494955088150438116728807015870321251181994859561038795096144145168186361832588207127516907684493375121894822896494884215291891672520796524221144098849746864007516114908327929588182289375643532695943949826109598504417615565727343853081489930307929469472052373289281936391251490640460908348546816101809297480567206502389170984929755399046424898513390898930511572434996683704871668174414214623598746219306236479286701631587245196618034681015434980289751010961421397268970683674966034789446479613065636235140661010648696509776472602735822744699108302593509089620621786064486259033416109784629212226535542951801282138577769550656307216204641553827592819693759693456060849914261080665225038081477360097795546369314390692506878255824517859480853680962602556628575227049495002399183313893438898121075791871464204939962347518694373598858214844194250235851049422055780586450127940591985638850011717009967065365808429880619456255443435494641707503702536532360305893997403745672762201734163592623530721384583159414325283431739926015873686685501228567381414348785945484561676494274055778365576195821864884664289556712002931418613971559185781778360882619519965726289398338507021351507301272134608525018849144752452977561754848265068061557592122069655712728270379965835447738067840261065588332878714528471119052965792910553954850806059066155803298107911173885474158831930264249374337687690714433664574706660745877678675822324801620200205412090669342231683130047829490313976564778126604367569222696076934791725703211477046040132517829263234111340525657566586997062479690263093873786462429700307223502049370951487551939144316156950675608463399383662431358448750730959985421705670294378033160470644675597431044428969779604535138583118862725168317213750072225398252184067793332023043868499688513144870716145341964861001497929238088508591432274027518528083927340311473772055740)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [265862476172049973448723401007897777685,291120891097433160043116039172976744169,3054542025897915971269883288656764150355691,70000534793193603732648579683387733355329070741149076578845019143401182355700768141512632543136028397,29856974723800044570495402229896942,26449272401930184010181749831210735,236968727547448260767086522290024252662352056466834517009813837556,212696925797062478553162010238911518453,289791500574969112473386972039515608822,180791640716103037802978328794078910204,26611551483382321910427464744834813,233962301564917944400877120798183134974,36348603640774365979214356245157632,3644641772358171363418626856707,36348613544294975266037752501409540,281815158995070158871328370235706611462,3307889435804919377075757356808,25962128096455789640779783964759818,285803329829580036330057194135986018060,36347989618887069809970807240136462,903467175865404360851273784909626072335140286656801241398167115538,29856905399158139304706844298581780,3644650234838908665820970751766,265862394982954168886535065768265520919,2177932774376709174826369230320620253517597,36997502145959059028320866741262110,34401264547528721391100839246731042,34401264537855839094671104567023396,180786690857339584946068513695331817253,34400789156790462168706140703266599,329669314667782341296247521126498342698,34401432955731096933360196986869547,4199335634355046747838459713325,36348613544293647100473243922863919,281815159054502161532197105640876185392,19983776342956023431633318785236459290443028275,134472423808343525672186717381100637300792832268084,92084059724167171417804341110174888804957871281974,291121621264178891503251327662302107448,3723869935610413561348873787198,353584464694173729691511836379152717635,16415090826825700055800632573809323406120720196,353584464743682867896637870471059150661,34401432907372293315395946845312840,3005541365061370187397388296609640510003018,3723878398533908730527935534924,27098388727737259745465289083918158,3644650234838872628229469378387,289791500624483086086589599843102627669,22068856289649154070303106226591577,40242836263157024156127160406873946,40242836263157024156127160138372955,25962752089563983933305310782461788,157130338433510667773913501818234581623533955618656,30505942512518736502702754286442338,1644360053834154618443012178489415758813028,40242836246231619959664587495085925,269408099157033899893044085076450046244453651451058023,37321961263987309521768161523144553,281815159094112615569076497599437641578,37484418648699361344060452782937964,92083256788441026918718136559600734171680938530671,289786957275600183955413381805773592433,116932263533857540553524040141639520911905914099573,697744556541897464383851371748089647047864919616336109140398970745,134470283192706776272804750119453058819839408478077,34401264547527393225527532158752638,25962742176372263093350481607530367,26936099727048771907200412662765441,40242836263157023633650230003931010,354245183993957794326849152608494524292,180789044280397931634582743388680099718,85508105368150102447628187303475393256966192437128,40891804034951787901624815785351049,289791906767859638938543304787067803531,4437085413632196022885269641100,249905248999747460172139049569671026573,40242836246230733993472114470328206,43484089617517742749910672974078077134029203806098,35537247862103076625400500556863380,22124680539817591831485038769703506774580434837,25962752079892577412450068075026326,25962752096817538760938691644266392,180786690887050145888953636101090940826,4555904683533627465186666747804,305742318060122840006759277675078358942,271182714549567412066571908728794912672,163707095806951563424863613256766459896982276577187,36997412994933269685059215350306724,3307908780684068547398826661798,29856826167367962137818615895332776,92085531753035317749050304167553177492356555741099,281815159004973679185611375051235825580,281815159004973679185611412434631169966,30506011840789337598627078824826800,353583896776796470836774495817057769394,212690515951494842859830994535776786355,157130338433517982908890793244296364134971775293364,6253336173601333798580968969486533119197025778808425125813,34401432944848993723449451261204406,265862476172014913714006429475520649144,212686864563100137711684613937781184441,4199393661761154389335370635195,354245183993957793293813470082250151869,35421351714551235123147,25962128092829455029901055595911117,233962301564917944991317048532981880783,233962301257901561250849151631009781713,220660610242190476886619678899851106258,4199393671353677495840957208533,22123733203014302838835930418744620411677743063,105262288946663110514090840460802215974750161441340379671893976,167502038204720104756529083238304880602,34401432943640510751799977752795100,34482592247882557447121817801988062,25962752021862366931282220647487456,30506011840789780320504644432992225,281815159173344404860799690075618580450,28234342353513698030934110197618659,36348613544294680064089377620137957,271179956003212031039719917882912282600,34401264526974473574346331142002665,36347989616469513300632327317919724,29857420400348812579478538015905773,22068687851210498055109441380161519,348927703786425697165992489281344608241,269408099156919562359302658182893868680965111221950450,233962301564954213651187057966533351411,19180949483904284944765470248493539027223746549,34401264526975211570229864595396598,37971087502988172222432345991059447,36348603698803543262561294213355512,4912455596463820795849171539962,40891873363221060489673670495344635,2700778631646068291820592621434194481289212,2700778631646068291820592459300206359779327]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 74909404575177130284805395708846954451794445693147683678620838369915168972371690712222765088950456382969053298007542570789676918446448214080498661616340986788609295002134616975899294420219810460180634564100746991463344249905962330973745094137331470516170429688158619455836905486237027532098800498590476859241020583514980212573026639855640659595825853342638954076477326754422799135686779925337795766844887488040110755711692652848057766937901975147839619892178893174282032589424980951070673172199339405279479016275770655240740964610310402950326722772666167910079562327480315637886668973426588742568729009307993224599912024826488939648999163814000170553563000603836163082986610854966629104253335225141089103101356416374901900061601301722847939191380092858953063747976668245160216106764850334230064100209116005662679292963545220428099566442966844936792771545542022259589081430450045663671894502325891175275636582427294413950370343630788793134617108202687916376820769555225732199382123028554562494494104703724518496563615851635141988602251947354275363392378657495164291077365833550199675653654921736435998191408939905504050260012385467891477354086800295352744196079328875351171955342639007765648247382401577657134066798902924036165283882955265842607197402334979476613785475931112051752827869360340819040483482250099837395322189499863815260161421371228554333078841401517345624763744908666873706932798137213504007308138402033826018977150930030909406396699592063328504597890642269473343243871310106763967149206908843086523484843846238066244687650227123091080797024538091635487710302427631613238563321254488240555289516016987097429699288928909793836911167351833587712498965528928620972507164464997615590527860019403009720571690513560037688543325259967720231965790596928445783988382745955981067948760816794910876739722949550284398391180823984915176855939773210540113761513039630228469431476726077977100873453370134051701763727302168757956768683624918619868709006752558465631452633999384048203548108299994325316540142712834986218778182440633724874632883284459341625754854300124764631935673665331408026507556067654069872430334207393033224197052769630193811569303571705559519662492188965750223030276046588857325071940096180919939235009197674934449484684723817918160728865597251112828379648772521218303190935079616892713318698208708652587446209658356000314140327750497359107955914383796678520843243293365065782924841433597148980239270564233318953195453060093594194012968418404388237680502317624153807102564824062186885373637533767053098943696605281446945694124608110696878395804913500531923362234045831291964116124547390515702412066300133387311587878591331228441138439972677360751883215921527750445450544351640437097656677003039866338556137422207079915833093379521414056611736350776839665182481461091190886562185800698268901189501884780137156276390953155665921921452512936843367850806262891774325612315850835046017254723243282889993733414881112614975569382251065621986629911222894877999184701254381305960156888267894012259577914573132364480099712700090851416242713276462859564566182128737307183184878327590446035283613273728469649336743385547805731334177153111124808526212629568405194435178587838474272875632853601281007687027171417635762557418676662471251173869177939618158303886542624970602953722252848191258804395757967966478884327620457857844414482079862876662705178797)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [36348613544294975410161736666748929,26286993318060046896767398479763459,92083792115220801366359102228858259138560774772741,6179674606471889070949570614438102606697529294125233215495,4199373111202938668735928637448,41378651200961074599653096927500297,4991683760158820860555331115021,180786691055417244786412825285314877454,92083792142456683973587307149743086726520095250449,291121621264178891503251301274023041043,34401264523347696187571032771794964,24989711464845308805797955689388053,29856974723800044570442618959861782,3169272790188170816862733473818,233962301564917944991317063940371912732,212690516020814649356425727430185981981,2177923469780758495919401224712934495098913,30506011840787713942842035893082147,25962603507745050016945417319389220,157130338433510667692704632822671412320158199748645,34400759437766595860423767918942248,34400759437766595860423767918647337,3169243775968373949579543353389,4199373110760162767775937894447,271180036964461581656322212317681588274,1526637853722836656681257689843594599023860879570507827,351586728002387961548005855961689462839,34401353716686922271041619294885944,281815159173343196230200044816904394810,34401432907372293261343950929172548,265865153450081387399248813215248291911,4912447133983083493446827645001,271182714549567412066698020513477564491,312389269533495926356626100785668364366,265862394705648344612942549387177367634,50624482917374825577117008678594443123362216453069227345975381,2373934754001736534557918603079115039447126,265862475835275876673440246468148992088,981873342138933371907559709246840418771092724886116441,271180036974392908297564157524103141466,30505942510100885079679265815664732,233962301416365140424627338351949650014,28559851227771334232054041977854047,50624482905401473368502414406749313186263486150666597240281186,92084862659897971217068564691467249932682512963689,5620277838513471104152997434859958932336875626,34401264547527393171484336630306924,1101580558531969597292822901474625625909551850305493101,28559851265248772599962280142051439,351586728002387962581041538487933835377,297767842768886324823232579614715320437,30505942506474107620828778805762168,180786691055414826935007816193742739577,36997581374121425610610668426500219,22068687892318255800852101250422910,19148456740462739592814643741038722,21905774902143333542426947486849155,32291636405231357677767748917237892,23853123972658047144816119916894341,23853123972656866553195402505590918,36835133924361464071286379633547399,36835133924360283479665662222243976,26936753379942138965160792841164939,3288105366537777359709937375372,4199373111055454801342875605134,26936753379942138965160789619939471,3644649025912980896623501023376,3644650234838854561045811730577,25963197755239945819331059543709842,304682365432396758632142997,3644650234838854558846250686615,29856974723800044120025480812861593,36348613619248818930112118437976218,32453915507237153225034192329906332,5556111869978225804651614345375,5189558292861519477007419119777,5278658539781617894542712936612,28559851265248772473837299709253797,36348603708474949819458535864703143,24502874092334789106400322591856808,28559851265248772599960081120139433,36348613619248818894087720539560106,3248480405686318590380841638059,92085041136650255401567562208035560173265143863468,34401264537855839076652308011030701,34401264547528721337057643718285486,29856905399158139304706844298483887,28559851265248772509870494774728880,4199313872657059819408840693938,36348613544294975211994556972964019,2693952182761000181303219722420,4199393669877974005338281744565,29856905399157844589160423312758968,34401432944849288853340232105466041,20445897057251189820467763135781050,20447085624778303561417033802193083,20446610168748161147707222080231612,20445897001630270464141534842558654,2439425821248381021139185121778139779209407,92084862730686008700551246006777682009431264336064,2439425823114748954056358815575385381968065,92084862730672714473234492934260305258058386118850,180786690887050145741343654714395564227,35374988619123491063346348387080389,2003795266946496588842850655980383863052486,265862476172011286936547585587996530887,2700762680991248473766548111694273682249928,180786690877146625427060645501893744841,2003795266946496588841817638312256127670474,22124647882680307863585052748018757086106523852,16414829489969284127477428128339126327112669390,19983776343622017019636671540078572498660530383,5308116408388396331776202835703656451886127312,16414992826172372935346372078371774988754131153,154935588196014866245134933362871067735582265743571,181245116238927652401969836634248923741556356683988,108679582447123376342126199002891804107866156623992395073493205,157130338340949876287351654427621723573700173142231,993848156205877428237179536917616913653569662451259608,163707363317855402327695093332853109212567240612057,134471621232004077869323773377741300253318184114394,32886730854124797821054468377034102546341315057883,32886730854130114733037608041558843518106111940829,157130338340921962499440171194290743612240146372830,904032306555553959089378864863612351303845885512194272,1287202963437332084736957993318950218541094544068843745,447606166683197760683615782468577704922341420401486074406953392355,829419472159134942721713822488723780515463674833844765459221190884,5926750304832952549,26773830569670458164952863059581160,3644641772358171295239509678313,1372169386949346168217570119713749303433450,3169281252668782003083959245035,28559851247114885305709853414299885,2700762679774274186986652611083430702520558,4728297049179121278206568344148675895746468079,6179773386811445075262088781458794800256097912710598891760,903467175865404360852745634092729093462452629547887289585594964209,212690516010896621932307325074059073779,128627666623434717813040380341575231875032212707573,61953472520833940179225097292484693458320888293683079333518987502687885558,233962301564937288689874613543615076599,3644649025912530536666133600508,40242836246231619833440647257561342,36348603708474949585266953704741126,233962301564937288689856594746522212616,25962445012733657300747364502116617,33103021952493062383989320865028363,29856905399157844589200000361732366,30506011840789337598651277476894992,890303139406834701552771751472047923181427151014498729300128602388,999834466600130817667909504981141722675341968474741016,34401264581377316174745946485430553,26611551490636024402067829469485338,244591987919674398055284643804702349596,43893184654028370315877685861259549,30506011840787713942842038577436958,1481023850745346749501718801246537436633378,36997412993723163165631924591139110,304680153228277177519577383,2700650360901086132196217806466628549220648,304680743416115494377625898,24130778464892081768527584213186219119128484139,244591987919657472651088220817162934572,36835133924360283479665671080614189,304674839449082445487806771,304680743343917162851342644,539746387153924151535757361444083591564473143712834717659756075319,271179956122054274810954279288916678969,579284300149192230399997247374061026691278769902821670689351047483,2896563935017990779398043879188531699063100,13045727517036719166927110706241671148081301497456006076733,304680153228400322821888318,304684875630925183625599295,304681924332030569331693888,304684876135253575100406081,304684875630788844183755074,304680153120190786462685508,304681628967930617632528711,304683990151172052455135561,304684726525533203746691402,4595523601084369933855957096779,304674839377007259263834444,304678972456486086734387535,304683104599356929200232784,304683104815529711314016593,2700651025758581889497926816581279633774930,17841968310929617843360738850124920045288560979,2177974650575431425949696433935590112106836,2700648366166636721701677546691299551615317,2177974647817043542611947248798174491842903,2482867651986213768310643004801319013063001,2177974647330245900247975314054124210231642,303084430005717963307719608188052838747,70713415545555692187499661325444753926600854592661455034915164,70000534793193603732648579683387665924196209239280796597992817013760792505973808453292031985085159773,2177974647817043542610914231103645591017822,2700651025758581889502649237168917458590047,167501876311915843854933376769248860512,12132977521493746355425041868187851863735146849,2515536753296194613051696908370048096541027,2700651025515084024655039702085696747870566,307072114052502294407260610101258885479,11240909637821125807016848757347169403482315112,17841968314917301830715486468944454018352421226,303084430005719170462489519218013641067,329669233508433361171311670108893878636,2482867649227617889283267777316972621338990,2482867650606851458937300887297718837713263,329669314667792014030970073047151057264,180786691213895330036846605238414874994,34400759436557670040780546878183795,2989207811043229701046718158072346264869236,2700648366166577270352071547527696547715445,281811264703099197108636567768246163832,36348603640773775629360802011060601,3169272794910591327533938547067,66696020751470984332238641286424865389959195665997090630244732,2945651666941831768501178391507536728430973,2700650360901086132192528403547118459296127,2700651025515084024650464855450648599468417,29856974723798420806612965607774595,30505942508893287263437985714706821,29856974723799896546138862640339334,4437085405367838472092169279880,29856974723800044570458016686971273,297767842768886324823088464426639464842,353584464634741726735062828236680894861,3941850151993125098955074541968,11329572009006953638640625573733392176037178083540849793426,2482867650606841548162397804208488406456724,329669233399483758415451884721966324117,12849113144633727326005057152684118721196913062256237156758,829419472159134942721713822488723780515463676753675252208634599831,3379638221455840742924183420489578176364828286965340933988019213368908249261676952,51227329934149068833760071572769325316176123674322328413378970,17841968310929617843360738850233032837511387549,1341088528850547213558008641410430381845010186761574816,329668990089807556408777752910582127011,33103358707245695955364507380619684,20447105414891166189249900288088486,2945653665084260771625838496511064713042344,167500578049527070769899166919892048297,20447006362761438534693826219874730,20447006377269433813784914374826411,20447006377268548370069376316348844,20447006377269433921871305431718317,20447006368806953184568901208775086,167500578049519816181963811017108920751,1372181352435643098929260732647992895871408,167501795112952788819752311604031920561,20447006377269286239832324698413490,167501876242591202540990276461815798195,50624482917374825577117013332839787276895869747377621529139636,2700651025758581889502649543413692119783861,20447006361551626262522149762111926,38133128897534620236136525740054967,12132547385307178685761299984929150615064680889,281815159173344406336611280158658566588,1372169388653326091840809323926851637647806,170161630427217908075752695060433869248,2297891170954439507351533885893,20447006377269285230990810910202310,36997412991305311526497230684723655,227991739753979235498165667515899092595048745118509945759641992372665591405005,2482867651337176660992755957143510328941006,92084728746519140058208949363149704057462892403151,1508714005135660851992051983440464031559639042471926228,2991094064390740015298436864472,16414829489969284058152785928357830932761713113,34400957528726243840259128787343835,307072114052502294405927399461793274333,332327446041756057327644805706848246238,414714558708472822572178566376978109125200013246543505658426563039,289791500822568000662839604866769885664,27830807213281691231647165781492543710216007780011787446266181024159799779,36348603708474949729382141777058278,6179746449874767429393062393440795668936646547064903047656,40891804034950016671893775145671145,92084862730672714473234492936178838699318217415147,383589458121071151151660558964285902256597087021337686601296710300894578448876,2341280274930123644332304671070783234546157,163707363415897930312183618446185167345543248517614,2297891166231496493352251136495,281815159173344405156019659441247263216,19982861661956733800431573695699762325732366833,42188184505795003966374198772865522,163707095463903733683164066085658798683865382033907,1667342827551941328195680234622348872952982159998982647,110286520491382366617668161759846964602848509715002959165528569,40242826342711010456573848172534266,181246186838042025835265389590622608872914285926907,19180949500520770806059597997942242693285845503]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 268129326826604853135505214551092245386851019823107799941393953756813386152747671459535756234562164423334645562907464511541231270559439164270823034947190046345815176538948305473172897399231650128585251262968936175877432980532177020746355381429730232673290447211987022758342959334252666764583997837597102701647555646639501264055552558439417454312575874470683897103156119025609335369919853569406722321716229117621200874794061639335986704092860461989964905002662037244945843210774292233612413062859215648142775831818649051454935735705739315565960186406692303313820913270455501536165860122021693016204367600460954337057346373265131459699449255640573624403102803429734506996279639991542959836988075090976311265941213662188470498767199151130832754258299834017420301527743314080749112098136375526964350353193297470026549378778956423808041873567224942257302334776243173110147292126709449014914270095756100389303177036151159863233895840872706952752409448152715653545383846901680208656602450482635204399360866693073169419229446004956984387659733798755892629506131291461077315150452641332810915396964367721709616626446909648634374496398341485343021184839416834784994117710897099027899383466499139998214930750038249192727845647679161352577575306708345812635053624970027992028552467058962268317518598142609433091919844073118646079276213698545652078967431712213090971493515530378108336010195257937669972216532487972254929667109473505452858150411626489030528317761356916700457395237145995880046067687303679648404180514268733102071806315951818090255147956522114645230225730471919819950194437801013075536366537856295982171448846353822913535014531918162011869445417691987745274479755272565839516689170976358467518733078727272498056571450846664380366755747129793052080386343458682962785532348392517629625657474366546400175243406254742288408870585386524398321996584441920848633773048828596911912029281939262538981173139047667103196799349449277374309556463297869232483548776262127191826247217846235281775669896444256701819409686387135462932045548399682594732068097999834669034254493527508188582756222972359619907587413938856804571654883993362432552822456394753556085672231794742943612225515333032215897153263914593768942846486628361859954625098223504213020025314274871218401982941673024223712790447265422977710796354750979597313548826847257139127022051724442784480173683543561730191081407682829759981410392934651837917186481323615619703320915494884731632968315789624067291952739028704557959711671537614688810736121930874952424686196867373862096568566812215357592369692069774524105328616786296371022310556166695778370023537813460418546138712906348620931385414824288464663365193574264721468941837537759035900882666867602368224721146619394236566201746041230345657963438725292434570652637491046678534997760328988961284705021262478017923930380276784388145600119506238282333507839584186101891324134513482487075805440451818990524858124166288359247136807955382875240866417045757191852300916266861139981303751361983208746495936887133035686489268548137490879252457703382305423516224028950398998623280189363891769145231398518051364101207679754830962734219450735836186832844310567858837708133958913152566531363269707683074919336611631677169655454013622797378045366993400569917048163619108283787055920907415461644576510485213292084164075911089464585831855413041580078594843663908491238441891829516032381085820214204578972585441274997972974130264284966805440594469287365097205816349602935846192640570700821912810649422342299928432666490765500455921600085249725010293003454893863297599984177218492532532441006254204429846668246545745906395857551481698740357695071055263724500221957326887266263999857441726338372438029007136423963752372619705389680336427365239216113805412789722510358684869760326018566843167735538000666853047037434125268669230309883394554946440749741330750513149681681020116875792802796352265969582556173854252566850370441523396687224598531543349973837069871178950590207567122821564463958727568753577266885302001238372338445562605353034986458032303613289715615154470179320871471267789993109375731915948037184392759228967873552404187641708682485374872174441278904029461953567906583794900826479899342259164527382353025580870636306127330813474735519811415568470374070887986678997936547948671092002642729736595092484970374275155970)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [289791500822561956476607513468725762560,4437010451524426632295005329935,22068687843956943137421666868926993,2482867650606821741121769526391849567525394,20339651794435860019868413085127870869737445908,737272420853082471755437874811223086321358384802514866785138154007,350923493178663382704348382329758358041,24443005257149693727786387062892260652916546074,20446659706905161079362237061536287,34401264523347548613618443095382562,4199383994044162475220502616613,304676168137035910117038631,33184518033245308765127041485773356,20447055886407490987665205928270382,3397341666145012895707721774905365623434659663566602801331883550841392,33103031854804450847416890883316273,2248360270018290800717692246581,91601648239278208777597676887416768521920131449924136835881550,4437085405367838472087873821264,167497332071614554076065851949775329874,20446659697233164352715830428441172,1372152104875812453021110605523800820292183,34401264525765105032823350836501080,18912404101061878260282860470924592235029109338,11240523041157468283663299280961934379961031264,169497016597655071893666098224668514914,91802515437929303231107641845037684513793230742212508108855908,1269189954731459762017644236573248623642522737280719462,11240697266397677963499835107559735097828088427,16415090826825213277970147000060749493430131312,11240697265729088385530793521557145443867040371,304683694895006758135667317,281816781587845704559879936404241193590,304683694895105715256171127,325016691559771219130075598719438166648,119217714451301159394577792467943097951820280253662733814797577271425336943218249685197197012585028218,489452863024363823364210656446296999741612667128276714362740055403909531212413,27831103799026919749599872609009236585213060979177814049366756909475338879,281815158925743098524559968990955739776,7549686854526921097561453216298613966445788292733955284977495597521538,2918332036073958453220970979429436961659523,329669233508385000006384255877660416644,4150372067392114862779076283079405433611204137807114686448336720365635530166540937,6179746449874856632369868507377897115024809135097334078090,92083792115220801366359102230039012888864771414667,20447006362752287652493206621428365,353584464723875827563219733036420635279,25800760213831722304990772684757649,22828731021445349401092404098084016935379269855701599403751554551232428542265477372568,34401264547526950503678560564976290,35421207493800379325152,126832725662308652443969444267670185837288761506463099906096406763940983027844967431707488,212690515951475500046591039888205814625,329669233508433362057115682413235018594,20690553725863526240104928134962020,4961044894282919653112463095726495839124315447291063714321734220422041,8511600137221363497028011506313020156689344238851778824374409474886683038419584553057361523219415,75294353116990132750184972200484792215659914901938619651444071915504472463363362856979385066663042542580229315123647390447869158702367060172155046632447]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2903947672396814730117392245561595111531897213596133409006798768685205974685398982139902372205525999219616548382280216681991067978199930231355921770316028631493441953012912852382775568449564795839491193424143778092375226493558252888523246650303415948884164071920191130907503587208934927480310210041039114363821716731054085954899160781597766587111779540088297639785006030836534023920868545574452252555507964329414390904735487070444560016856530919214382427936451901931270476703536837333689318541814982053764412107109146280720375965105919352340950503395502171519589166025841701429941739624856474123552973510055969388359647198589881248153594592644664184748070989106766495733467373694516835952874609540561842989338334032852543974188393065284765911423577080108393059271203338794680166900694634922078260217121215343712823105919351953416737940726253413347054072606898099990546414707617431824452744852245097004878373904900772582943210913679137522213640222347319068654514296879150149932702824473261180136122830449207505725382940945168768579218962523325113810982858033481850047983101849767308718994410625289927281884085183430992582809418749104961481876127746255584531296165728917220405302830034831882100358992665468414194780310826046649243777371633947628458190862809148717906457220017711875822722064033913372257344504648385676813097760160546332689638722708644626500946152674580355656163942117305816671884415136559913352219595610114203119422552915377185237125887318438387639168015785225183622681530545468134874012844680688571331243912472317640668584284579440805612551831989896482017049839255028507509609197888199022202816341907007148026514968813608102751644443284410910318202188184712679418274955916390069777051107298483121024547233701872412688153648652358631558072993600949604656965635956579106494523687670253304751428087416281864626883096640536728376245797869469388793794977965768655128161326394987921141355699960978383355285501421518042155066451135427802619464569430497574882163994673471673708436676351812613950273924753926012859768640414542488990012844272774735588475808730112534420355621504432943754195222764655253116257611254441989626789932624944633080338406088945380540965275759332715410997766072624529598525611112087848172904876051482186345979412016659149852267926345115334804923958520282692356490503206242095810944546259147721323547518873381047155795067626144935366053274644975183972447801936274124837580632338130585990659752557704560236732852734065118063021132300238391638599147407357095361757271318978616974360063832032170432259515643506071795181930797843770622464289540178836736689667107763909099883238066863417714702878576578156836531752542717694683573923783852331919785616633913269919330575105865311334999752982862980237836379025000765503596907107441046977308966625876943355267528104769435725157765284618517165681028963620169285042443915650662427696175001509028850659608218113684017710576972993031629503337674137535189113971284380559196335857221141345037969575716514878115014773759895742686270982344952822954887808365522268457825780879679255501786)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [20690553774225576971531463709564072,20690553733120032708902090749385897,304677643065913888987978922,233962301564917944548577174166419578028,167498306142263421845973518378131791022,2308629781838557822278375221195153876622627,4496472679249391230081975819590,4912455596463820780448492330311,25963197755236404044468907309571400,329669314638071780352785843401309691209,329669233508433365746104147612304547146,329668990010568514447256340019353623883,28559851265248772581945684219927884,29856974723800044570442618154556749,3723869935167637605399876246862,92084728811869970424893821847490753507712086973776,3723878398533656487157964774737,110282303003790432722896026436496892595048736829800745260195155,1481023850745505210664221135494759848353108,1372155428027060298278788465278287975816533,1372134160297542515095617588001449681362262,167499036239723198503296689067814034775,999834471996911155712320305232785544656245452922002776,19983776301745980031751617972803803339795373401,754363580306989335006087464240839288349332417561369946,70713415545555692187499663986091433922274797636704476765527388,184169190080036725096686033134822269477492849286493,890303139406834711052844659001540209514590975728461650502876568926,134472423808343525672186717381100619281996276276577,1383004395630731645341873238979917163296403634849717602,3397351537967153289745712556312766400648303476009492848051575892385123,697744556541897476441685905525032922457281558046847428428587474276,27831022919186918395772176210436900930275901400501473536186714396471729511,383589458121071151152469746544339939623020562909940637038154902628880686620009,494487851272655637420318059,92085799378327206898660772506985697694961473822060,85508105368150102447628187303475393256964313161069,13462195190892208221363465872870796092162206670919487593838,3397326853791487592546225294540425117414754795118282333309931768683888,59747663943403787031796923780430928013422730418677718377127972552488426865,340174600707179566335193685842093850658861861447563450593677818867262473706866,1776482380200939765491750724135980264326895140913653101702664327726749805622276845809436335475,1039013688625654723757087100995088598441564496414865725245773856231089807675736328315307400564,6179716515762937901366432056545048681224909374995811442058,126832725662311367646128796508189526176948791066267788726290753918739774624156351539027381,167500578039616293506353412195017465271,4745490389537649727306528219981519616773072703164409120777191892983225,4421878881276632050259178044066363143366997707615305108213900658351547,19180029382984576458630490180784390855607098813,204715715834671364975213941032007900606,26611719850481367213785215750380993,285804709508811731431063030512051756482,1916637791401333031565042201907934002159043,1053718575729995875105113833959558941624897860394655173,980554908393378670689491459528,21294430418506025786934206514259845263562551551954648928951753,35421784130494945861068,271179956122050645967460099145922780622,271179956122053063819099328404272192975,1388519558588885531109070606419069215612371,167497494330895010509609956180260986325,30506011840787713996916020431527382,20446481443539504272839624808144343,341258444614200913996833975057638725687079334980984280,26936109643867417779956117622103514,20690553716193300346929986720898523,2896563935018070012396556569889821294665180,170161874014185425327182174070356450781,2297891165050778758643886169568,20446570511142031293219598322638306,36541956938209240966662420811063165305217582472675,22068044119972070678404813124017637,20447045878908191852312442534665703,2221506862812869284183179805149048393702888,1372162074978206872122237439665054342192617,128626952999588363535025632936630347485101756390891,61873882743089940253562600614913976302104633642550142645149164,22392612131991751801903781918121453,4516285765835347066117178301934,976597614131741025079726408430225816450458943449641507029451656697273670275777088060526375791738639490550,2482867650606821742330695057738719195176439,46824844551707494402117172391976842120727403744054483960667743518062288380,20447006377269432804943400586812925,10397204109159583087217598538934373354086947756913292910079]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 119728566450600858920144445984526629360996297109735429951107906314416646430878424752687048533428311566689364558863148451914786646693316456203661234760734215819485753070983842313617302461984104284118028620825060847353767632601762906591126465430268730857261162467657513378295020608665583305087666124191374570317031764974180965142046057952836017074279438481296813605844714099652175066771637743389292153744937077732701717488029729906604526382811841179737388832134442503422680391736766379723549952258072718969017829400615425461657201544560009904135626745645259510533568832956418422254884291762326674907348869885944198802407849856630037304182103411545644157298277771193334441669176036031473599809385729985984587592569518861542341209348545267117367489503271077964282729125720643715295709915945084773005709031694393314840546548389982895335903672795487733507453357407975255176825258701375135437291271359426164618913339149697289175667832645037357228418737428981434729257575673279937896194700759251255904612740688644373144007751614367545645798335504551340501110832702230671925837969148975803571502812659587072993982668248330359615225155354629497353037603657434623997639005441898666219503561222499372651135413903874458972237441520765803087420755944166961636112164141578739461677556735979145621543837222726414228989731638325192390568053922144853259920221442198654442690146286769908356331933231639538434842832642549851917847917579836944511634796389798010194803081568404152030057815824686968177772095995190619122093641034375784857732299878323370759488737077809391452157986461390506053352363852143890095804108198854182201430442542359998611307736504701723824747808364506940548755985094947250273340527969195950191965250848654988101191409251624186195674321315678948817630533813489049758939772829090086793642769607635296378139375927427529008498648668297076580935953137065518385382687278076681797913004475505714952912159902843244496670013328419409354084285690933190406074843153292580240727754020458754589885214405867423239624270106142333217191471290378551432672858978923451112142632470678366861146597107234062384383041622343511626808889280170087609970476701823879665317723533653420809416487516635000108353286803011287844519367050450215720301982393136443194403610284244331258977761270834394378496709727185211622995127775992458618556790320185065840980431063358752131563750559184546751400696835676866840076151786887973275518819674088929692333910260869902939768364175144210987195133794434621094611585321041143918523643890740959704242067120851641381031505357312202681638753661071739675240938946236668694087719112658606299405530822894122033129417326417071406094790850033290112022050318191053938125436101237773901537989143835298410916426501485340138671566480065887705752503064165925273388463144274715506017547584724213123160171649347535398530784790901460532163604959585545747628933552604186928946420514833385264154125845341986821904169498784110769735155728537216889187619554953571017425342340244887393001454422949736077127997460156141290157546409644028820083891480028935342622474653758300097321091597617438808027223597228526382985888227626194334663819786381690128567879277804912641040)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [27830968992707748700677897986557723273743853436239308785630834200734080515,20446461626826878259526276436401668,1372185340687458679909501791967379961814535,92084862730672714473234492934998247078600806112776,6179716502973148128996944130289533824690419005526610288139,3142362124841840992333125392465560129388754236911237492010107644978532175493996054,11374752229944840654428026110720823367454563863,50624335767863306734774185807247300947433340549907778145361433,36347989618887069809970804823989788,50624630054906777037324305849548130152488860830755391996829215,2515536753296095595983769663841590441287200,167499523017553687471768715447384874530,10544838511112314267191227426947101565667147467668728487460,92083792109775619449484133564120690581584955743786,227991739699970469047195930276437036672779911332056849426348324315309950770741,50624482917374825577117021308207761986391107170219983211208260,20892646864586795759316194190902671780450075600534528195665480,167500901736077409064681137526066945610,15300266652652583921858817313898538207345538600968055661750822263512299677918573993556,5427378199135581428834023611989,304682365342318160425295446,16415090826825213277970149656391896107605073497,25742230526704361476592831289172379356853680472309421258447791929938110085614481612383,36347989618888102827630134586547809,1125538956478426860066255356510684084807165360603274852,137394892148245466316869732586806952464659808132710,11240795298959860601965833549194421863846911591,28559851265248772635991076624146025,1287202963437326636231403270948787185835954454936428138,4040897443360881755720910544492,285804709201811064316636008327815831149,167499441600669652384740437931504213615,29694695637511465467954251117862513,5051103673118555361937637219955,40891873370475058129219214572822132,167501876242597248203610436286852505205,6228353280430229548010373537948634637496832002826939568554638815010426,100625282376975095561206984605380154038160022135702378663412333305561722771407180440798002158520868488,2015865205591647052364411136091317628068429446899275917414993097274631425255120524,15687817141741446141644034003107562465776874256603849799800919226549113392660013331053483865677463,212690516020836410021160787351937490584,447606166437992490392351740450328299844841674001001433064397708955,36663600013810268202193022739620569511224959097976106096450075137488821918,546329209269126762632302446688593689638892361587204096438724304546,7185372117009398029274453119819309335642628121213823821926423788101284,180794480610035944865509005965834886825,3169243775968500065764688535211,289791906777763158809924318839562706605,2608766836630899708342923866929583995637346894387911409245724759376355614055833267,281815158925738261788119698571143192244,4199313873395037688543782936245,204715715527662235232439632857025093302,2991094064392451385357204004535,110282303054674073728208742436676383730898846442141692676447930,25962742157029450015573799938825915,271182714549602470915340732974861393596,13462195183948603480510405288869733206942519471265655692990,285804709439495551859429021114890133184,3142503248659157804064983534516905661668686381889744121451937421875589046770343624,2983765290179128640206728925108150864846538,233962301564917944548541147577282633419,290370052970161854091564477485846026588871671232437965,1916629816032457064239782031522884505050831,447606166437974528901801482594923707482724822594568421091072646867,6179746449874856632365214262033743581371514826703150915284,180786690857339584946068513693184007893,167499604147192101635728553459038297815,46825518616197769787402682613264893222407204594816258304284017645601562328,137812416081094702737498698170850398983303429064249628252737139836107591038603051059522981267056467679,2341300876746955265890076960502016124559073,11240533927537431327429139416030420004724842213,230707384002578052126010949256161697163530926053967852767661825303411148562178,50623943398118648619766433751685508776887655056103008203742986,763346700789925958163979805747791005317737565034946326,6253336155330020725697034381665012506965641248728045625144,265862475864977976021049838185816268602,212696925896097681695812272852315840315,2373977294165677076859676287085832415354684,11240871501604177053724975597413895127828963133,6253336163735171721724225203005284430624088867643848040296,21371373725824522494926580266962631133649178872356023410763487682337571782849751785326,1889954889749119458968258660974459905003419194681614085091923945770569264040877967,8511600137221181245820382046523538114738616160102940539390678528853868724258547372737340182208471,126832725662308651891654450796157186364993133490314669305482690567051822435055286005899252,108851776841586739588218027431113649554037549869373541687013971283582340561535464516508286940786808727756175486101107430900214368626554695747143509057535]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 434250060692037222204777280145498307396660899740854357900436730508381189002038971497108287413125280985573918256956076919141178662906313787096189903283559511927475108954919590548801258251027735977188657705647099169331026199563436551392153684335314913267433915312419973767277695504234108390467713728535529708810695422020048931340649324736426649641748205376327373430890552817168436674098294163754699862612432443691060079599987431758959768805294194948142705937608644929473360060809148991826527432929274348604645549733260779882791833213964427312509243030177236807167041733818183906260611058543088102484266797676045569813950868642480073484019502659859322375822780648417850710392801171398872143653042625823330918098583723243555687847555237279653671666283130044200116839131334843488489204319330011282954190655273068774727689377400212812463606988510049568287009759040630504420761769357121450770687218599850413428190543453800210055440652718070889096506738908246657794312571035955121466263949537998818808839952955659169356599369063253881321351073543086187261272116240565604977885365209407932258791101099123884846955234497878441809716442662732821605347588838497331996560421585000193339889261823542997643992061112970078428902342922853724326072898823782274230475972378358919630494026928712648192480171294582431435980658581753908971093637669900989374844086893633916835839192261071866586294853056028108879130516459675918598158193143390368436344664555136841738514866088439801082319494195526943376390076602018040206492067152805625060125142602252884888123690644629773264242268444455401668649914036371843717516076108620415928950889329264655333873588888331002069492639572540818589950705399655514802623136384014361333774284230447469067152973790062457500357643157120739521446661052329250919424351854480467201915644067582555142223829070116110795368418596613546653215184294205035890478976157104144069051766080844776991445663308618307807546187070649219628424298711691117788641972455895609300007504073914006841488679960209933465624891627193363793658191578901405004221838683152721549004376848360919106271470425513774143370468654151710568872645828314571462331036730936151411676241018380660718846950579357082825414962264455364315147262174075720553999183378069048405306063883279323211941462139141935394427163353221231855830936776942188005332225110212741499215616683572648573489237481345957459705174077834205907031204385621968380006498517265214811116959714444290575178385939845912197176547401454160577280310767060460653434017107641456181168175707085743554345680012019447711146443624397523186701509195258606969837166115716715703101691776046124137433350758326545267588431072792447594032559092877714837507380232647781969106718666252642728607262556555794815270433105057350768762732271378421654634191347871542668147068090270056326871216972314070744287456561921460760951446862674382220625558756310316132594909075102699446288337824680752401263914120205544089383027038764798182828114041896832738846695360286468066334615811405827386821685702676141924930492901169732498375440727779047195821263552713)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [230707384002578056143454274321937139782076785750742791779022943483224595210628,51227329895210277855454498861839509743736464210124652381872629,10680974193293176044420645039891757557799546052665974169103035217730709948998075841873180639732223]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 900963129687752446528597272320901229536729673802259819266036867905322193177161271136056105379134570995006076716523389012753550081442338133790972197532250554832564111080311714382061299318558078816138647815655219725508736178968899126526177142249408914976370719186360173390132106663995095859618433173449713899523623450868987829752522173847763407665599203963525837201227920557477422051805488800920114587638439009687997584380929165740461149385205021349829896664609328010449500326392887056257627462090278344305192835977040104078584478361108008911646469428941842035337948041846048737869549768921778359618374037208181647526204946817104511686704441128727614442231592080327145662534415955565761354903216648272428283188852172117682256290615893045071753077119445766695507958045560577690731675762558036413405970849584903794737314119879352782133990959474240238585853847124804347540233982791735868736194442742906657821020110800744484623505958605880385838624964273497186753563054230464373928682074385871169247266974605947591902987366296243247943947802753008700613882029423678977935214906829682265118107608430998282360149880139838231368565385055489411019046838213512371973784001401602345207541211586161541533718041811286287959046261676735564204387425234661105880347282830174855143353062762938297363498929999084711454095882907686999994339752440401981994278678962036871448404886649426711174769339556790777936459936684195744741661706975757166746756245609880160457139610714030043108967098333789839997280599619555379948993107951139306682940293683046993880802747559084942071538338153503290510536484850713842640884093348746909432425645379368511040102459854939846285016762470097238903674269116759491978322530643767107951709437865591803312604294904421714781736042204844206352588098502515563121055001923442737106268459071134984190825147570784403765378035139676774444975515263507000374119250854861316156634459319103779776925991921381308236743964630773321114441101893245505272599275363960615464939576701165169933332482850265491161193879375440067176750544241885891064852345637636426379265475874523212244777350196159683913988608819874454437348711158616760828868901901378385438339633551675903089254626501992169647478745993744532694179887163291580538912992786834576655905722141088351259846318099980224860527715039228377963849149462639548828067473521361770291663297925221249885288352987098041660187695103790408849810833576283280170163749170676570083195189076010850290745406156852972825201684709919903306207755588941586993894486875350129729886047141091410636003331488892080600317253905190604252594112663429156211213216327612510319484431603977753903855142815921227643884209033902684101596545561518695869664300497078370441769210645827394230836980)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20446719120773491859907853075096070,230707384002582998884011159443650922414727565624262824760156445131136877830822,1372133493330755384754370782726895832408871,8511600137221363496992727569930603890560367566765200269073387115966731915344704398647408042550088,6179539898402645667370493875167265753759794401651940696945,8511600137221363496992727569930603890560367566765200269073387115966731915344704398647410458469311,19263444502224639617093291769546897977323097732336992620156741497362013542492620428939281982275515142556633249499784195267615014063809535]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 703336113887994682297802885298412739462937986879557019811444291656798143638246352423274210093349081265138261281873828358063954439710387824530918258443200643109963592500816681757915995950384380345571979570048064320151238060239404247715337350576032328038741849802292056853282163288206436467333307557835255609969235325183573629195690565789038887176863109633618174729935387947834453273848497866852825865306860439908715308032294732548434362427638428273252780332474136818791583178229039131308466099429360190821796487155645858237412567473018539662311365327484449041824369275432592644585671678291620960620785949993611372371605595249219180123137249963540336369186499989264024482079007920846727746677286273787452380621423592350143536514039859682746783469231167197949935352050363061808979827616744156071008468043405576826329970582675685512177039403428943536162075185755275463485851772760168976750553363342610481419029457359988575353913947496701122002784727305282167956526033101878751877399154761022609463743708624711814238290200363254050119618439818104904845747282970870308765770915040214464790809850896812879809739886863004131086041933176390755517025613093144682824623083091205082181260824975650493809197759936318168618402014181580068770041889637969751889419913157645805605616867675112488525652990388197000870098637908219429750608801930691481752980788150291361200535072829016667340060203041871182643066403108598955490716123126025970637098568854768341985286585704873172715061801119025822334343852650720282745488411239694382739097712960461147298880612271740018212681206315226867238242756917563381702035440479291380131261540653573203689116480680879695400322796001585271408011955479158309582021869541925002758132466209596555004864275254588479249753353513715509983865715318676031957672625553434631102409363047146283376332353603568864505710018986161135418991303486929621304597523473027732127093671791492485658169553550060594093428470013903305198186662056389453490716784339025757063814670339595336637145525775049253884795290398003165821794281703022230774255141907922728386097451523595991035407845413986143185881112902477176731821526055679378184264257619335638044407495098608352854683891447654079115969019904501085374044580381505051235448974938008614489119627909761483402838473885963967038204961242543431957970295603259411511375430821153135210598956058580848971820227048981035952949778191700123500944115465793067115883419835942557345396174508674734554766002734771275270696386430093396302937700153947213370838294361675063866134396085971946287439068577716702718668982200486171946389157972759174788811230525619486202207047390345469048025931777974734502509739022802805119683597385776464210015991224463934169419556158353907879800888306469727338765948)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1039013688625654723753995064688794420234419868989892610970872450679532704509851611163013522450,126832725662311367645751350670018850126270495117511981889233999673240093650050091963229204,244591987771101040273813874835413443605,754361387608398638003027989007692024501114316438643739,754362116976473088528154916051268385427877008852296746,1039013688625654723756093249521149552003534983294646094003008397327168071459055909614123066421,6179596773835880880502200382317711018911386261353485313096,126832725662311367646020956721520923617770123005919710203596205357977968568232246998312011,1372167391971408781881393198326639046992973,1916637791401273610443156503676729076753486,1388519559319270177257035541252322456806484,169497016518414819530261226265267119192,169497016518490991154974862515525002330,40242826352383154955397185897145435,20447055838044407076484926832911454,737271215576013437888336702024194085085946406544580937151900197983,1481076355251289177892093994417493494735968,1388519559319052290140781153099302191932514,126832725662311367645751350671224102765178771169251558837606100479193955091055656162141286,6253336172871073449272011489942936749498331874692919895148,11374752229944921635489456453188479085824091250,304680594454834308824081523,181245383058420263670296488156393959781990374220920,1287148887118345812890629037037155993951612608900932730,417973296122733561428490798124326078522433736650595630026361892033377635411068,168818248102473925724553592955303521828180588897405,1882448043872020863415217632229657457489521542444100199680204016926563153411611617421615998096,2341312181432545344976454013933783950501009,6253336152041642041715795744820539701867100724397835822241,1372146124080126891841717163160482995414179,273216176219428579887158182430895334496711638258636005041971976090892082717862,246077295604449103071827531261147171395071953967196767262424663485279992128679,100624214383431769860365087620512890435651319064660423218862617910174435695724810993412609837363209384,3397335072475158561183889900098981277863192435972958266580055852721332,4314006180498458947740163124303196106388007708763955552213541195883701,6179716497127007753402136879788707477527142059642062906552,28162522453028097032122171910826725855405809424324723822216087764630250689,6179767404520046193370437362386562219719573523649543546055,50624458391457667068781228614618184356499229787107560736695502,34400779250852296246439084160197839,304682365342300566089934032,167499036239714737350724959970678809809,126832725647494503683832090955006236120596780299929218554756852692204928221827027002303786,754366137845357644764852339677296691993060234520175920,754359923921097698252039823886558436269257056853599541,50624654526926673926495833812394922529166820264638209227924805,50624654568848754541857032639069213353999316512196665080718681,167502281781742983899423580904552146271,1039013688625751065491749967510521901093658058467614879377522344386971243386573876806803367329,51227329904208379845260071551552846391819974952013436243715508,69727028324128351061068629771447431269749071295768119449879727801201753145726555497266516570442671596,167494411364960720381014771497918309870,125340088019847124392023958454238855876215973052022377242761032085369828558017388818212351]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 123524807301375968994094574554206327117546760583869790315202068170711076179569148217427304014653731309568140005816955058154140996038079111668078916242331779160652975081805735050246136398659909188278552749020983365976206366924740995846843101589993807875175059984043609544407060904253485399183912034790067920014291905436102213890399181441467516627663829939808263137773655210419254798986740768456497994102680190921247628999930288076685542286244017907270664190568736447632683439926768176835841197583813544715029615881053151713807370926974223654065751939824262850561999177717986407349685783345334962428602834461607404648332911097342535147677067153776633983087447497359719651219340906694762073261304174834368868975314135194281817106888811345016771380697186008346816037784524091693623015241455596076578272892063515943811174695704345804258462236210625115547041979905571067421634130122135959335687683820912384001852691944835252217961837272435680786043843834652213795032618578481024266934192200357808913769357641367599949602081726960099671681634115603042958621258996933728646822154015306223684038950690504551410872566616325888672379936485552588262619405655984721966826969779456095888814486598027980081548867809041483611398672283852654187437697483557242267736154626761868263159501749721545397048969349216341983457100188968914043660591442317105882517967695562795713869503490555910002905765631287132890078229454020337341148624729681512255322090050350707158842095908357486531060022533304847098082107078937030644307822508518577374807444013851373149784953767747941701458033322717156408683467708957266905554699068879320084256542621612256337870660020388033185186252121055229878499226054703630734340097601935064959747791163448756554760642497996403234627222522831562701902102012861888578013562156751495502121453643245516132727255662816865845026513549002080930606553987684156001361893769636265361562453335979505097727673626519804814073080156270844003331826270384912928511633059873220185942383310566683337854480213336762931364085125322484442171055881032699980152050243771235751051876786709058151285724861967227163598784677862745000301940436939275720968049324982515065588758866307119143680191074066087355961416508671910875446732057672067602256086212859945672592870390696875415925961051896361565094149360644462704404977018578942298470526634835403421145830959247796687668486235785018293514391520775542033656018173763667282160205050301037635152016743893853241569550700091050611036207265722611572701886920428430924829082982009506207967359732526350625910975629805230587892538834875109601983456616766250894485575517683054686901373569931751971964556081461323005328683677742150384458082919731103672212059765202773508334604282485127835828146913044287915729772681412328074706859820277693084045137670556499516808249812058988829878254815834975971928786966911079268199003133612388563870800991043109366307015680741129834220179950844)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [126832725662311367646236636294857981610561186143699385827007604370375929245524009326585414,3397335077497036123895551091223986118973808329169232672811922290517710,230707384002582998884697729423695598691447158509170218287950720664259461752651,3666789717468756055522738831482660338468373546708605955142391515162482,1889954889749159926857819418162388356421448217592176049892647612726457287577806800,169497016241128339988622322350080174044,15482510456825118120819256673586285415804726811427560276212632666969884214624428075005,1484759985806756966457134766449595123874602081509091327]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 24303540672494415557837405776293841818351684305345724336993877101594113092820298565107717155683755935478084853818628920526761319738056128687212001261043668911331494741734544257442380344852040824517457083585632291894124499405574157454726660550062389697041529989310944677345501831239001947032351201244697515625425175238136758412497574610889742293989999252294894610069603782997300913964322370221677347897475329032322530422992529800163527331606068456662025574283284549032438699228987286979385869489945118257431491670936580183300863834947487617443711654098777565427008229575974555747685380204768337253600955234382522714575564933268866612939006106986072517319153872915010193080778141487424846274256378460346968882532425081194180180394430631351774856559765076955285903547282466130097793338328555741243013402835584585167228236996083077283214955582183979920437612666656972515207515249563787684277344763207933602419795221187685951101276761648044379305014955694937259571220800993205019644996218536590834934438539283702107121413050176938145525419680014243863267028805902026808432282555177077241572500230924449514244910631363166736111441818385329412853015623167988372009017057295757490034526353197678237804490836135097510777785185299449027261789532436481246193247891436508682208055042065517895936613064856017795853958811323174956198096479861978885966594020568395680595876486065015761819692863736148035158652694807368797211662535096529490924543164425767664620055160778056864465333447100641028941927616450561186918862769826799024628540251718367806897770173176301444084046799672744955853692353706571592664506207538143324200262970888589948173176147658029180921779694722836458577367864826566617017738335981728775205571057848413516432783731150203845274857518543260196004710868335498842598997204839218233900582424660481571983563036393889142673809765006592364123356797784437589289920129803036423429547693666837330016255876143138717513221202995621273842851051457769806992118977416165831666862237127525883741199853521497560398723477245936392266948210488084251223328413001072571400105815257729720158457497298633400169930944062031296937785883488029930891103484867957711974938480154841570488858393796737691554228596883199081995241698963204625966625343162933947856798849479163859175917555699063818957530230008421828199214963903427906960313495661406957239083934351697048640456222946085436508351282409828967562982790611115866201308258086966223842119202516660187869004493253762997152343295906781548105117380083152838951260474067351964744910410883574414885389059672872519573056813459486771556063611261590161576017974542967086599390235189353114083581501160117642681891254317326511593354213141338935286173071032293684116376434500832126143109257029873879719547309748991323524)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1889954889749159926857819418162388356421475440848090854029862386104722194167867437,230707384002592873318750116183950371378089178284830614786399242447463286679868,1889954889749159926857819418162388356421448217592176049892648941216294168030194174,212690516020814649356497802616409958911]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 312872098309715882975763471374975202674168428401116014330564700152020416643602047315388618416428175438574293233840904003027569499220926544521041039764221025535001003014088221211000833213090180809648996236976541688774055308700992948468376068218188789528191529041775532634719068073807701222275230618798715692714052326671043183503259363501364635077213396872075662689808906101981752863434486354197976252740654242451234691016814646248102511746727428799193095346739797272881718358622304739247505517149258329871114137092730248414738666896206439251185085259958046107418667396162917663652400079205727355102587440755299156187408862480261178059847785699089214569112238410239049513076490957493487056311719270399771708621728666343958262820402279583474185521424667449691698562677209477470872344172788768894343884794826482307890367338691014831598344758527375748670176142478606634902035263462463358320801055679412704976636856686120328969568387669736848910988052983051347851391133419303170882462149982570057395609488546501044313181615111163899639438306305004811984807332425266778561950553148689520276217060253314916513006049226952759482837411872816900317002506395756747856357231943060776602646062722847869241665599234207077553217290178453699008743871912547120111068938857891264189443042880923483478673507043021700654088149418521412053673689567888131325085396076956198984330469763486047535103920489326959132180248210595206297526812334018801339645128643821930336115709510464175234366808944007492108008108603627154305035998668851605083362165910836490829574226337942210648489319654374632209645264576616524339877503741657416859199974295775599578754457513763421549811779208854201783791259213888792634060166297223206546230519521327406335869433175134896506031170889185103531504559071877087930061629150986727826167760612021691667930504778490689228189000583691816436263134367870149627851115712227931058862134256579278136663479646157193013934215941258500503318017375740269502952832819506232980364686103049921773212877101889898908131639834793885065830180840818708390433863835967656190126892545877051947123231893258435017103688812812755984951900239387454989979713813871080531759802309178840784072789825934498576922068483712398203825445385907554358543511578786176688821796996829192894204305180373240090053955639739723660457520978814599471581194218593794709903007002794678289906290173591337636179053489279160743825966670062347125448835336418340698192274831243051250661086354983103915163340359101927048798177027788373544737263387080545186476927861575648164548048955693205393717056242778590027976571273748840562021430940727739457517277103882313079845824313368871702601357874876029136615979771791265830188448026858898590708791281158512697673117)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20690553783892260729569485698837318,34400779250852296318503275804764999,92809696371537385252465391826952038285651376685542272642067274,1287211732447286754534100815122849225521768033678699340,167498630591542007573440535197550259021,28162522461252807480958393486773794240079048538091417148050909979784358736,126832725662311367645751350670018850126270495117490196506023438005509805435350253981248378,126832725662311367646128796508189379051382518083351313950615432678440545408825258349276067,126832725662311367645751350670018850165184072382331205174750270524647255202700408442170282,126832725662311367645751350670018850126270495117490196505374371174331168749681427141995435,1372184011459036967445538650791485512330160,1372184011215578702170010124965872944982964,4679301660928077450273363013923131140610533123063069041098730650264048877297798353751568754133115828395158470,212696925797057638865386816407518751687,1039013688625817761735150176353461038849538772011512153699369580481877250897969218904182074350,734159327721374153767749015522510740628112345408056795928651008595194518326946924711537964225294094813358094022410476010375640353053649676203750385311132671]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 295200025271968252907283779514568543503774532896119463082172460739017689865464175158622392820745268415799624847429198315688696062911144934042911371737861350510693626124298708356436197013890471810035743457394598103613054761433393049987986101740661361296804297218754837923625276120413035364575349876402849776504442308633233610814354564451359719716592273845491007977361266625060179747990434348512034149586206357662090281470236658560635583072044696130834630677040771846829582817198488926294784702991423859919034411099168443179247466638622418956987730324124106554007368677975493440226870017278586795877775833573996752571147661478816159488151856531564410633659487399691460770738573239335891280060187729174593728757039037764869585448729191232130517328435252164574175927727388109910629347165900990854159380900988811833140901941327580337641877729088086718824859490477074848641117766203279036520260650679724090158163688678924947053162311329823518772981670839880057240952178374749175678364752405720854394562680535671038143373735165654295252976890957861183386721541883277864845745130907370548692637532242337488317026126603402404390721028977592512715437434322348056281144931054201757279097222622114653100574817882737508311218617038436329049481398282953922407388725660299343840912702313974130101969809496335559918840863801497977472762116398140222452334021207695216506088744715056387143408575328060165060442476576002519626577292831735488378939317109275259466277285658227072956818628184412172724960485580063281981440276457679640479092304325343483931170612016559733567120368842717635132693908338065984949256068027926587000240049503643443838963346613331056299028917377195084297802992389823971442677135490733121969310260298970825941047813939893724422085752572738075552903965834081745448050493389005783931558756884532527895943006359663445092184166210491320369598423673784139717088761757891215261884251425508648141667993529281496129626268608143808445192284994735590310865745150760436639398484001231136416246942443457471716564275368300582689805139949240526483638257904486293333122187080150384616144569600560251475946007680067182134344330424106218120123569780165727059425553930965035698459540039073886392971078263690376315016753751781400293846821328818865132216506830932717671785948644980542619497296024523987234614562230776442480435709755772143422794199778454810681927797708556492058662952997510910731238137826849447342234540396265352949004439522808497048903613455990459328761348936833237614038358747420924826924447271763522817512049363721239381418039937619684826347459500209443461513963682319167889786953994032602922874382853098147920257943823310379598376830753931782640803231396555151433489494120386354793550347997299421966819450009454830614349681887175562980524789245368621855896955522912)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [754348597194183614253615063335924184254266730131500069,55661398720640275072593564197908128119096978136757013705613703505496517683,1388519558913225821401839806050888799268027,1889954889749159926857819418162388356421448217592987366100763845061225790939704535,126832725662331269743060324261897099468937838380311542199629867751561995916083448470678758,231612340997085417337039957347292590581363771867451929770619136960866619534585,227993175546393725352801163068703641105826905813244487959029941509535522237699,70273941133791480769607824584463765222386124874088114544538982451165118093710220171604147746008837625,25743327327466683512994093861275186073408939721591914301447529087672622246859115081215]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 237907248007678981230553160977686795808353048392533295069476732028605523883840806311608671539158111019854477875554820294258921064688114055806399353736676414803900460539428189702377249893021505048269763573932238285147852882186414783735842114592477420745533327915778201890710567060200924617716133036547423169772216123304979526720143954231477555605720366487277042450164179239653767148435773444218744830988793660826963826749520252176413899675519707912777246561577240253223458202543861960264622465059201716613532141429351964776865397092001808481866088636085505514349661663021318896721505036057143012430977715642623229462766844415096784974284931077542506250470882623609739638162189841754080420959638281261261967392494245838779542995195472611114831734118566374742940356926469755052208896881810310930856355817180186721292012419646195141604914152767525968582445177065139459617583310093257008144372076102976250995285320388136794679082488684057129637482183146258881679563689807663880572780758056842114562286736660996586225455221592417308937680616893447467607902241384915347249900229245920539310338688442119207974300285448645986721245096000433593325932159326978063517822986670791839748512374184620156496834926817435031451629651564617221884275674122789611744804804726583751072781770050982252207902137272408849515216649672581620655437073129612327307959767144430388801613187744255384257013740679870816187099787419182203842966760311843518258320343374368416690054400268499601312961523907372948611178279867690587988320550903134489313224858158676907912050667336640482860790467749790051059845614231407386158362173076921349749179447792247802970321355636524973535531127431098692511395625610452479788472567504070799683911700954535412217736137142942667098690458347972919914346892254980672896686067868115011505090602495501709526419462257759273583357422323551605081018624447107940447378982653446409705361304299594670429766797418983800769434178007321352618467804100933649557011254570399001368700147782919950988345979088096607908230013488444038355952762206211900065974512709091266713424785207305992797576729237261645615601642356125171900254357706895182309107768449881125382301942470607437265619165296284753861415301877977413022414509360737991280183604395227211372675392241014771620987120694295202400459760553885237205007559972373488116327084292026555522819532142133359788292397752055001545439829256378163196173897714211957288082079733601914451715766996266587800473153506552931309311666127204595805872366857060394322252422631110905887163054893155179843559654345981497554286287369540259352774778504334606964600125539654595063088399485660782669262190951275685288118555074699583390786547835326841929516860728153678735067672180901069129266784753237512578849883039206128748132)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8578361954808530367383767649470621807267834065932448122408419503966391639487209474736118848138771,777482346053462772870441745993492354649208457789721405338576322534400163722336637372504613332274471326400969337389202261721298892750213150256699,15300363011574693969949136240483228934584169279375154270040756472316218524811258146427,38332839206322810305753176434718302617893877832004839781071226779523573961484397830356957438709913529400578551449,167498305587648146373233352948524789503,15482510456827547576057175318585920497439933334418398050082893944400808469584716869513,15482510456825780728992396934256337199939190415902570566186018325442686863383424249773,754345674636945645123698025137962347345010823683026867,20446659721412270914717983061847989,3397321914666271530911861934283602808680979950024126735299911289974714,1026783514503113995158389494818376519099812737727295750449833074854208781459547435484677156815,1383004395630731652652708394952970642346234852852248529,314022618778160626108855176482859112389367957404262824912694141275735724694026238864461572533730943145949941421158371,15769215402265059665386400899952863575705467538883562345802325992016061050959927651000669888565108951421992122979591533317486355440786366994095795146698123884047831645143805951]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 496970083365951551187806821609226356209837851202206790189036871899136933520373837920471555349669815431262823848098883608823256966368202825542652280043810480737850195382611806576502766849033345958729480143514263983377428044628600412350282812525654380763607895544849161308613377039557217276343776508698911063147320134617856627651827595307026527519415175056341997147902594653136539338910491071172019459240333784694056371504354703115620885200022599617532423803289767717585521056556745321504595718777396499992487442219322254443406300484794408521592076221040558212877302786492479396246294109585316239656262969369640443321025905557734161406781124480522403521551755061403002982865848106647334353480186545272285927672364552804532237284883041177177536066649330043476175266197526727836793388820875650151303469722287076057433860356900954922472640952560932892685727309287170465192396935188036776170101262127874632832053225970567788136457189987396534332415057777199297708259292656463063351870531511308804724299280018978485205299021793638991396028534002986755062117077312476321872732929436092294110907103773948429394400155522025493632344121986621949146163329671933715457771619234304137653974447693803731138660457712750603496802608798124812412121088545590550025735829881300478546201566993204385047770621027973778854166105092405871788378542135145151162874255315372098371232471916281430517080187826034362317196662044024338606297270466688712768290727070572543934603863145571633316457089209993353355574443980784455544575455404199905064162689226858388693375414931155842289849427369679116966735163187537896756907260399535897266050163577837662781428984852412096669776262613760609085185640050640478700946536814002369505212546587271692525286672558325140817807189058323641031050097687259140298841409799030640304765826114265937430184352174294855568007067940317833781348459023410779588697058810116599399720302712789011360280673284372105398492878627509486059768049537238953167840894858369484586569793592107341549120639190324324055266628066987947905263654482159124771006081225349137789628083129062990528703656122833330982847485086776784264945897484036037849484533637659286670403435322510405462680110247884598009548721020357577224910573842873379817542918563920680779210074148163512251979123685073198401881781126054419638381982981291943487666988086110657782944108235749491913728703172585828174897946360177272728256235148017691691947184220373618334197454031129164880839841092156638440144908171846620137758263787507165220986762084390629786259728388339328880020755273086321443272753464639205932721741521417902756799885669871170161203190495944112558342371642306082061236874910229333988904596283521095990053934989771620748359499445149422373517925513198662550984595861138652606280678983754432)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [167499523294823238952699866193611599896,169497016043063978923076016991050281038,571203816031194266741031496736881514357208215960891381428989833444915416959495458598178721958044761174111,297767842768886324823052407042049749088,43162166088271974506668072732373089,329669233399483758267769845741233025122,10397213095934221454370966133112934170216327683986927431781,115937906357635151364314779035327869451746593073715768921207198112668157675206077717800910388992946287,3437807917633521959344298949091534008837452532883770036044997089210538,21073701216508630136549320207664309609813523550082450733782032171987875056878916551555006603445088966140036567095437340815570,227990414025472954929557814033808114489856759878016260583242260154746455994652,15482510456826664233409566056337407734023532303322473471393697144166658850064020123996,1889954889749335171457913921970348794197819473830202338077280278059872016666833303,1039013688625699190635771299377311776703700133162728490436897283867065850213219771138757997033,1039013688625699190635771636389809353510629402052003737735394491088179510302050933418590581247]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 539786114384102766996265882677524858627453773954486517417813291925609000238087598477096641058590770456276412011269737085653610310485929204121031204685556155446070290873883273989696257267487441556162458567188091745122922220669298074596757070060245565803667294013034173623780124741201177281153651154776006246799223991165566366589739189090766563859104481006886028186555069685941075070057309808932217185353492213524491004642918711239755373951864659853656875705371180177180183739063240714704709626108274597370554639569990203398378935408375773631065939879587786114202311507902765567583590624048012349734750765836324989022298797195751417196712780672926246822100858078076503246476642716971255016946639391279995131301941684946759525471726794558715060159443701481182311128952733066609583153593420845104305456661678103524932340160224972487022792353959694802093333857299854407201563417689821920612765136283218195970740660692592540368222470872604604283999180759556733069502969014077305458189202258718000189096803393847119047315876365053930078821615057275617393338385010055571341485977655275387108752551732809751318659047332813228626546161539172752613658777065644663504592344039745180469503783202348487137893460864036286754787409643360653841421236191692476533245094469166984095206826975375823200966210052724748886225598801156834321525682695103104005768355185581129385057849262659050985159855607238879484940801397871110917252278205706492426412840966074271206140743319675008788515367334121039649568558977031197774703649468889462729454460720213446842368638875873147232726008231533308827518280676769969197723410951582950389247775653719868991301156263892426554654756994597317927044723892020905591490221743733160531789564840885414426568661794912364319822157717153991952389500286989434607236760461913746386876112119611558918882558272824511221867887149557671238805984691639942157107953216076586060136991457117338111643814042928188215204099672003609255308117371270291740227007631250797280220336365676755330537925385686403698511239411771732340121272837608804466470080958639801089094072113883102450711975124483199240876638735347497290914028368490128988970353678326070712983464405206046444314115971955078005255416251734490467855839021012643607392898814533113143201136651794130956253727790551955462745425067393585387234888275575466770955234924367189813171696034433294851636840036137542437262138077843798531962061615402342792409747068068309941641645692196589908201765712580677523060773862528775749699650399995527632965532921835862329338703962429845641081038407719970245885061364091836264123569024031316939828927453467532815030742718839136568462992443847300988411735502400771057707462934952882128701011749429800248363428166006607870409385963224033525790648710286087264448060720958585963756)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6253336146195635492406808176395093609787273657136713216534,1727609440097328251637061392238976478270211502156646978923118612581367822203234190485986226750,230707384002582998884011159443650922490955468193687742908148820775043237786541,571203816031169820815949228415660724532289092925518679998337019994432156325002339188459317588382961480690,226794878313319536370497767136866235384147228410973939054834217300075308655061953410413567]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1070794224704447835166212356217764900506379575727738059755521135667967896397171880189506516026251138407692937432119513591415749025105587934207925121467308834789416340322519826085870207750473193821728554080529786906355731767431690781688284761748072826154178689274186450545075649378942336437359140687728377229189212323676098969591274147370879059401439111593621112820289562150086866170400622056378545909763242930087167022673958574119110315331404577288466182760229042970463110512158974946101539532541220776139034049563998375976230968646992287479827620474221742954870260940504699865296845091116806881067863421731931566225816286351026597386888432907865468589950058399254313833580260385033464960186403903757095290002616451648330695510656832925474671045680865767209994123310055306582344845682301087470548031229047421167299815729890494254560078998079936061005818657392095084837298715885969661180096939427351091890925246728810900904022373458523597805754753690845986265797525033459293798913265257590246636746839835653461314008723372241592950705363707774705543838054904379965905442374678839026278693960558576318479564291260240138049871007691750750778826637709839465746868424113827018704000557814816409836766181479477793251813971676399903482948828931650284635637949957411227119628895524094593996880340639707923952702143272706560452810787985119744542426986860734411096507337652376464075546669212002347104953500331687054790601145893850506616482321269543430967700945474773267109284798530339659119919463424383539975435056967604000723724703711143142212587989531683690722485874645161029962029529220595822715283128898525280993588975977173917426856402889513268730421539396517774872536588035727508129605760729087234898837841508981216145788960569143620323080727208921986341713473090489536543410436816153191570834317327304651272694809883108001250185852604334600378705578996467312062203758280414213124307931939078822375323246276203754566937893497563870896448794059387623126287381504166580555702739193265930562212473886400593668652596851076274956178615593446034252622356884369464593655965932814175769365371525887562906510929057457337455079166072802004687886640357640487665370614536519057989610894539181734483344486427641701711615939787016294703867884860112380826279995841736768138928689729966638871653294668224383452036881702455979095190296723369182961103377960339041068937335852219397655161489931563271195234058733793026934625220559945321511423596179083641715985554265079021426214323725446015750051038697787908808656907973853291159564429389064490229706493702459145015791570106127803506098129205400364934677065984810966906850478497971427700995855007094427377318308955758380729184902100961463907220128180285873736230456644116843042606631535162196759955943225922209700)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [15482510456825118120819256673586285420920071772289770527360884646097311944691649983887,1889954889749159926857819418162388357045907195442689772023691849986788235885524416,126832725662311367645751350670018850168177227913996309761943285954228027910057599107708395,4192112293713166851220508263863799451505965971800280867449305981700590326793295442042074854991622431982688367032331631890298313948746385728335866737405988170502780800910989676880219490283962856753237966379398655]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 5623129294302581225595028196741843169206519020627657539312931071511609599700089899590354453197848503456913044018654141656137309503736495012113999177715261166103022087272722240332890100143297340252980265710045833671248172796455975431489030219254643320961261213616850069584996912541457203633170666597825098879954064434519627622284189765432159128660248751136086405950590989495461352474963165420221256967635950336837268750563959344391881033255814442861769647619915183581259608348038249637722566183684446684393819970550411424702028956176201803032861849778594385290405038474374255893941959505987209837026332372635037583838819408184487355334051424568209261311109880908113088754534424890736392082007838326667313967205646496539560549550158130165521655613409272415868938317998280433575762351401452659724489987669523967206374802182307542461175985419080377467092793043413120899328981023304181864091182988904144622000136078522294996021706412250958517744182107230234246437568308644687308485365608629401085531697897592986140423038400080224069460469306155341782870989022441937829704190608770758701749920387008718218889006904163099893088827126423725450619459823794515076771999274859016184271575447545834642565382230339658778800903511663662330673542144860384429017675950043179907492938415922338795198932540827232627752742502125374987743757793534962256005027447793361212276876911720232445726541940904026269760132746047198006048001165492603004622001866792975220267253075082057927117318506576973740868214125425569784148453554022439647547139200894400715681013455011075269363053514721138037373285572659027602723481011254389066590447127373858019941054084253800956022477442497575232440429695411495853827914755482737096752917048117152186477279694328972430092814193966258365164136202991311199947420207368120448533773038926003676464175882700528549010249220631277696185816906936111425385545680783179430213866869882031717118274473780254583085410979116263445200864554177791188118269875077079843012820047158511155443440652441315406305857402880095762617073432225959129745045763191683462432383126475948911440387102567445984285628729874482726992498709551862507529268413552944722576138905742116970404164865133395539654135890546063003153854065148871608324671984829582184897178418509321760066897376658436871544937441959383758582908541945161904119068104121243768148041114324022031994337548925802366051227080923370656580309986030453289657029641451862945989299807567150793952193227748734343933344641542026058011423533294388339922185699032569383908233272827361065234497884141235776878764091341623194569012286741731123538729552132440997661212489000163420629419430315266794200649225119274190101793314875618000092549293379463709722542530253810554574259495400749358446841933166225036733521069784)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1388519559724928290988993433960505783564123,3437807917633399350702928892428441680833033743406649176833204500412252,353584464723875827563219691251489126237,121319354978374359577964099074269142554329829455711,1882396319826653470605209405593210705833020316997566830301772520036562683921010955245330904930,25962742157029449979518614372366179,14273849073183516232534613645560281786156595044,11374752198039474186290287024874881699234101096,12947426302347021149758566930220602114127468806088006383465,126832725662331269743060342363251042327288964311188090104647809777082512758208796949591924,126832725662331269743060342363251042327288964311188090104647809742023220943239020844005247,230707384002582998884697729423695598691451810888522790815868739654170001389443,28162522461252807480958393486773794240079048538091419509792637351356381064,22124647882016342932517726162787234240634730378,8578361954808530204341263033901796504621719755484436437414323235875355314352374586318440812885934,1727533340657306532425385004166172077448251080141984142471386965140608815060527513524284536831]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 20235066024984225322900496348545301523534777822356991533638365284714413124155656603165910861935562424461037641588592930070103437199953598182886038089531386439584691111524832556538523360899452824869955125494366275342732022259938734878870478002799078770970356552139772852204516666857288285950885880249332508384187703541422336911671329652465101547561487732692956658824818469007711947762557037531506281677277195679763999647092765122229727817998800414201314188594785206100571642893601600199533953998696238094490525696435094968940757374663900566000362179854068461385576201768931524412410656674548355181375854052737045392391000422104689133929648095146468694430243860164628201635670731116747875107247205167364615454330339920756456190061224164406177157065535230787976473218272123312553829575079117393535494142969963957694356428121913359767577931260887294569880679763815721091853973666108774848091597811465191002607760139248618346659663712235017027185240914435817194046140048763386175059378157020584156858309903302059771754217062082654480436254579249674509543352820266419289814191249331531822425099604236843139128941482118929811559676304754509899475477141442145113920263785323730300241104531685656285478818764943012420894081081375552787632560349018275601183747313173872120903289755931082750889429543452127315626336906192299447541533197439891924174384024554704953856010676019776411123847078567056447877648022571272567550093855136080463295439900937148897244619233230084359876622294860510231880006743853012051465886594938203800736826710945733170048013987171183741661717845782878058919301526461683153927727733159517505765269971309233838040649037401786812790497794357475762457337041843046162100300420538129320048818833035873816751415490856739209970667846455360086766494965464249591769855166023794660769398497413557307533417629730119477753572600304129733621197234911745574106553982964846859348118310636911067250294957788856133763729993354108066686766082618388544005371493955353584139085514994687118084578599696582912453619623172112138174090934885550211385602540295330146001236566265553988366253025981402619680228135214466533072497104863816463918766406283127386786984549049975617325421941809724065876554615310133762581046570482366952607030724280264111105405481771173092343736667218097177418691961077060197432986571763061947413037876660585163403286195748443486504824818380691065789163257752225023029808506177142858821201347847767204425788638739342452930218425460581265243360278103975208227521814508499565595067091059544720183075269756843082429756807786878166428420124035416045367841320442287562205078763904102100287581223610097559456959140534989026151575646317514395905745636052732661285734962226178198874842289794817717671333438582881484139866104399937205793372245100)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [22124647882016342932517724539401662975784171631,875470296023690603337077613609163003635685504832145675377007278195,180786691055414826935007816193742944485,230707384002582998884011159443650922414727565624163772627034121273543330216224,69727028324123875151940926313031180998458545533965794562978855114253151462791659734470935906089023999]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 327294159200635003162230165891308938593033574322765871640954940924907094083225676867910132397732952597071449078761771552389790933566587546573379341241126496416472337350771631175359822628536688222166328750015176123093575798711020815463113946586073836584783291924971434951925869266413435660194460315650587489245656032896984127177258422887566375347202970396295491304624779777157863840303037047749658947641784472817504247671887857488102245445580214507582920508237258046620953371927358106351253607679789060967418931201757948855276773862443912008963142879210174913133794929706607807275513968746011161819809156485130664002888043820827512887546812165350263983654207879059125411642536612730384021160349099530884401739906983366415339917777118154661188670661825807730945762793911506797371671096756630059893484272274672706826520223417418660896294866400342680605648547459060668745189174209994456409020800934901709899314273981765034369718839624552936687272824587429990663345146494631560135693875774924298920426575280669262795778442238883806109760654844568756148138338631296965108605383032813993717795392804119684554327227890137176764042317653646962568965218261170025858073821721671199670727072630152376141668359297981944949691009116933734315626244740361992721677954645472801566227481470405105992694473265913444394057967103895768785974198438016451458679276769487321202251529251604906597226199504198030986954669027336847107271153670242308292301018841559805583988576507346954314548251789571297552067128303881272264762550909822313379647971134333509926000701524858312695280627624833477759727538192249419500573884746726605329270813409215567292514851479277043684291793055527466905290635963893118389187680571805925356793224008822744499455247596742680569946082642140835033018115542632906588712064865857232513040633854305812886939884637447765339697576009802043184232910759846356310983837856767991971807519334524561444966317821172055077769700914594516256773219112309485911529536965106049643660914496987520534756585907808186488313442371457350227073378824426992382028060042083139454425085753393684731287156612363352856397041641442844221057778193871750036027169569165756145848944404916384985164512776549526343198008740972676958331321410007663131285959407195698515375653196955834434872001557519326710537311945820624595551160454645230662883240840305936824030073939503621733905488074912637400642918918071653386572542803209180963606066784265433331378469065589719387390976067532635915461768576418966966751235834169679036889448634454772196867801159077881320138665044653676962936819590081524281580693134059905498330249465237436296851774369557110376882910454121419258659588102961266220303348778058130355005559116251487092037271637533392457436412)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [34401432941222658986463332766333451,28162522461252807480958393486773794240079048538105929275761001132023987008,230707384002582998884011159443650922441954807357072604169423237632422028884962,28162522461252807480958393486773794240079048538091417148050923174460767205,230707384002602745542551308852361458749754155428509899970678325788113478204403,291105253868496337023005529169549258779427457911779083590302644250750374125384684969655301133365144325805628502324079868292217855]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2652303141097668789761288713835730269117390878943599898189610803484299566090125790610877074649892559005614677333861099487171675643755057128656635035989979238175183468458049503236035463106323239266281620921818841312804809837422049237299136651551315573508527771200328423569496422055406246927765924026648018651340557707805086341383397058859007066814818908584997715157832695078322850754205328602375901844659908721066362013173640966905880228609776505526214288921600942658350944154926288661287193435290775196620922705388411201793706866515602434690321212468869848900684599014206669935626984923182662949437238328212745777125092393776587824944921272653838986479211313665458893896379419336588573181437009578278477538169004542428438663907660398882065730268355125371985559863684862330956771965537528623426726293704655765979830743754276770193143430022717351035742850063183835037688508688369272659908501830025110334593788933989933328140578398969879018323948209439777967244692831487271583296277210585326472606260092151037570415233339885524736050318433776103846513546614929926628532636071519830110789286139854360405169374066150107183807976642306220223180581792050348989926055962166909235484074027667393510333234249462009456632804232605243430741370052615434474559191640661531505424437513918465004589768431149170965523917217128831394327430052962176086104497174339228396501184781362685103683962306766139475537016394526716106081098041245626399902034787792898539377130513490375832732023942850433261448695662946734582966409665048544265053732442350077595317059015958717578658145414129323940253418492318440594924582764250833814897701686103021728196649686127251124862761326962821267360569555485436631676269406548933172957130865714945216145752419223773508358068373131646962895803469381472875115307641948420626271220534606319188724788676861403324593248077368076795094116122370320661917263584621928733483983595270429376352387219807362738312853601049588291795748937592550101614978841519687484795308378158556032271641622780843255463727887724168056345988257148671784749864694498898874787746662852221226363877523326780860825031406613283983731900595344886650178954167924757110169388661223234886525629312024899183340298486312126588399238521102897721952115633821938005279219438445566158316097548079423164147565689642458003444543260794428073087565684021436896840838206358334787834546314840636101449376410497817703310968121200333600371615093034861442617238848550674756357203606346959631163137591341101944557684252267541789436575013249177053781705462005356151171246742879091754917475927990126066693295304258903798482368212039923626153967213644711307054632635994449408926944833832067925909356782220963369652091221277848080095758942707547555593299977415914675929521572907598098644297869110019229)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3437807917633399350702928892428441679697149479747487444830433346436446,1889954889749456496155234540544043456784148717579702403164712346481545378451799404,15543241092695581875567206501604681093804979662206657381065804227970782501419796774260,230707384002592872515207381616108528934658811650008463154143821189351741701598,1889954889749443011244582499997621071645877632266921608741915237476790945548713453,1727533340657306531520759306961794905521129536761917357817777713574253883057295462705871830527]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 24521790433315240500885339124556276595058048972829664567811179568537657412809217654567716923495793280753971933863209855053122034878078890406134167401572308855681930357812505352206562231235358718150209162950851088762942021001768039287793846165421603957319012557362972123469159024156654968219690645830612179336255997401852674850549004334736337412204878338539711081204610160558986293794156549587619291159401420439875734545098477187479593264152865989293002953045947006814630805322869759583360497857829202667245284464356038959838182355044750858891485235242164454651591152713638558532311113688170744447184151447958008338907897416571678479642300754009082340568919787287474092004399966878739877393534978815164812759708317975724321900581922872686542439437070894777698278271534803344329627684260067565269944146533812033456685773298450660172164317321826335551780235503786231997619900431695318312696351023603463885010984011861316432201083147882965253117273572992689823824295208821072069650311500091706611182824330229156214308322528519538920986051700708682720575012486026476155225242113365064403165716711912503506662385004060400287039245866410822667232336724568438068714044953697761801790564783479322680757812228570014010588774028467478006416169811677323103142219336074164897458215715862072931468384535824217187655645303791647235271725669914602178629112360626206588572640352642824877921045237190770448571107220271288801270137362612621962950698799362542492855897206960819189872232910295599639091650928329704006495802524393062332756862272317802877049521229373961132975038471048665326053516932772460440103521715402803256599637063189279882998978979369604904889150279620633633616477892473502803985711556395731444055470525208325532049471024334432409743663696690812268287680071998629375976660097830161063645749953503220988365332304005357382466125468782044110409659513735931181624859081772578081554581171303470652256513913499780980550343978805159751905918098439885999737655455930169432449041338465322554660580555021843416495374768741699441493897611558834573415113423587980500233093277024222433264812412620352756996295918505609132225403122036578968514346614082477917598064881534237767576254793630384451987044223975316528174061172073003911311572151892728026925102630842166764638820034192011214708136792996501632375136615643516196869308481204907729313285608435051374935263137146374392857371439121293876201108863261802078569069713328146315007035839593107775914742001085620063588121498220811023589175359662629079436131835690804144583132109403522954195756203660710605384932401973657932152197238442313401701828016765003162484982490082449219238793324654715567584481381403880045174490534309819518268616859222374108342531000188674133486113636206229286223736702454752121019714393881500296119592681693)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28162522461252807480958393486773794240079373066577617193254027842126200501,1889954889749456491217916075317518405153421139423721207053748066471961668788272935,28162522461257226634292547710668782598580519206300999626157358940908797752,230707384002619200588124619688371791882422672404388149205276442316974464286566,15543241092695581727282559903860854554655596249381570399576031336719371327325119561576,89998927832279153514802654580208126174364758590139085050167146,126832725662331269743060324261897099468937838380311544858978562683625216896562366328717222,297767842768886324823052404841415884751,1039013688625817761735150176353461239765900013668449164126013335688778907454879878216998305778,172635760365648549782688324096904457126409892736080902459746063863735428933387277289301423744299957243819667067483491579549990911]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 491850639803591779168925422137783313549662066009102182912871527990730341581140929299116853442730502489303736461618401890200448316025210915734537874776253651329160289783921303661437062980270617285732222563924468485390146387846789949011388790204616293656964402459524807618612306117835451938434922021234397196721846087843761149838442630395975257265894093458116461591105992861011586585669038983423071133587809928989007412283843503874404487125043130229291884425608032910504777299176362115622587592963456147947958868416448769319546443183496228575258050493308940808708418085361759999526725334094330600181976633716551952122023036171890953515935436526340420235578787307290907243554120428981609685803303581353198408879647280519902467481334839887223661112045863712910498324446441639240805587315249223892626744297408169349660137106393138763719932676146169802873675407529310671144181067637435941736503998090397124760281519321152599321634105223699692807311820809585019089304097614969063194664612294209588621570353722685263582487802591637624430854917598644014402602488721403402732029627637144594879977524612449864213175411917699511623717715485939001139366327012381372804205621344595485333360886745178716635728248054777881237968689599681541568418279843923922335474254554085115831059850148117876054539893383172648104487975726837829538598373594281781312283929701400941309473497093455753751264150507909962261183058141017389037854550984084934652146997617519041809586760118233307818622558919394949612195071750889338155153386636425468611785435290204229848681124089972367862141025399367101956639628960288649774611627126546478698748243014180648536249920040333173642510125337139239129625873588866632693756041730610785196301549799740875187909121293736392302562678269206777164526800752208178905116991246452707280601340432401659882532017829490344115427256494657950324752690973178677405745796519444414586073074140205308170955285963545974288664804371028553042665183325215503800054496630252131689780676990624175431386645795082569254423080713465749375705309322751121882461737705992653743802826441528206824577453341543784414985655825670567833858055831370057890246206848937195798777790402056940067582539759071612900192336684077804371346786292783775794506608336615774221710600944241117413477985453291356636126242454183180009274889633446514313049475589251375937862794535286032196190586634412078017816013220774347120347286194503720565144207827935247247459635806244362401465176234040304925787431279972696557572476381146452916347411352602859247002940031845840810134535828008946163769859859137306387028014870718020284389579592917883772480575380166692682685726398345585343384669867736974519962599975650013220184048768800374546671171565081185467412919471430923852554048580012505404804189)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [419654286820483319177603624564018759728655942351988169494979789292]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 493 s24 16384 (Replay.Compact.unpack 493 16384 33331530959288039368469011546073339283966635346310430826791820975333132412643597488476842278046389947346941599199912178187307225002829625526400800655357105575155470134425307785894574323267145547409634570112249248568000162577198452371834143482908360362279836796047653230265569702908394523167472886162096855099743393130657096797348745715992383789591506364510235057862931856591067830571959620612025563403056312011458228886095666963578467442690945288231133036668715628664151272388196301960043332752418135621195205046847162131191643577366094512771325605662377501642794163199927027970723693413356841351978216740684521351863393037619061359710292573234471201945355659858496600919729353963808042243088848879799075099940146538097656812136709632950878488848339136543233157442888913719557997061342242115670948569893044211523010668404246046244113349204727398947238099808803507396869705295228561161434424489653345416932083823779517719305923259767630852777301981885169044001080744255929992887010266883844534589227547182172008207561873006424973063389053795387545391816993767453185951464532696351966143647289978739209983362252487255313509847138640178325867596521407769403481232753423220811472753204874239031022398821688247499509333375780509065975163369959227396159663528171419028559104834596842938572549893496900735997800542941977559265000027377208577064743778568740749167042437382166584180091420008328260734416864725987049900896093031254618448962802321484674793183911137743241182262884464141650191028293220222095077713729659733293112390491045328394418348205143162323403435953922762928774874361154493110202088078830271265278031988876235870832518380934412859033736256786165313699003181473456306500702433268740953198954615322728655422389324165438785481240353547007425663322588135268237864250504223205558279049230731714564321634188527980545612121993366097870260796245258495663805338487239423910169106411597919310803897033352570450053790676772506275285117188030514015761780468953833575902410765989893789281983243029047432343790609033237577051695133217612887269435488370042280503398608254133052471764470657633126198218921440936675148807527826082217034931200653584429006214585763315702782037092905124642696443863806700082034476882392071508899002662133741814740937218381304974387927348198691570316264147587669095315344041514493144671940943480720487855303013768003348271112826530541880116865992809830923334344432878087766248388244549837669418002034257229870056920463879128371899813151373478526869003930197810201684247857746563822773804196114286186230179637560795914121126887016329298482989575904888010637175982938296194166165488790130556526585080008979129567332)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 68751553227296011037101043221878922309697128305973671091369278690156808765448 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))) 16876
  rw [show get s25 16876 = 68751553227296011037101043221878922309697128305973671091369278690156808765448 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 68751553227296011037101043221878922309697128305973671091369278690156808765448)
    (b1 : f 1 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b126 : f 126 = false)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 68751553227296011037101043221878922309697128305973671091369278690156808765448 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (68751553227296011037101043221878922309697128305973671091369278690156808765448 : Nat).testBit z.val → z.val=3 ∨ z.val=27 ∨ z.val=45 ∨ z.val=99 ∨ z.val=123 ∨ z.val=124 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=252 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b13,b22,b49,b61,b62,b65,b76,b77,b84,b86,b112,b113,b125,b126,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5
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
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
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
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j5.mpr trivial)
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
  have b126 : total t p u 126 = false := by
    have eq : total t p u 126 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b13 b22 b49 b61 b62 b65 b76 b77 b84 b86 b112 b113 b125 b126 b127
