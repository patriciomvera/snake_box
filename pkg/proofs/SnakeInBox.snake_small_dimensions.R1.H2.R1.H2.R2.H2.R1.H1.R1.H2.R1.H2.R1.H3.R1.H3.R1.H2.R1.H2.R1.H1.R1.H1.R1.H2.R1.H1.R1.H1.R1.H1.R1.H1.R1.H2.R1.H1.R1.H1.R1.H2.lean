import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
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
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


namespace CertH5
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
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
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

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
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
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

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
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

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
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertH5.near at edge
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

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed33Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,false,true),(3,true,false),(7,true,true),(48,true,true),(7,false,false),(31,true,true),(26,true,true),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,false,false),(3,true,false),(7,true,true),(48,true,true),(7,false,false),(31,true,true),(26,true,true),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0


namespace Packed33Bank.R1

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(27,true,true),(31,false,true),(3,true,false),(7,true,true),(48,true,true),(7,false,false),(31,true,true),(26,true,true),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(27,true,false),(31,false,true),(3,true,false),(7,true,true),(48,true,true),(7,false,false),(31,true,true),(26,true,true),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (27 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1


namespace Packed33Bank.R2

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(61,false,true),(27,true,false),(31,false,true),(3,true,false),(7,true,true),(48,true,true),(7,false,false),(31,true,true),(26,true,true),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(61,false,false),(27,true,false),(31,false,true),(3,true,false),(7,true,true),(48,true,true),(7,false,false),(31,true,true),(26,true,true),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R2

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 4292891)) (.fork (leaf 4301323) (.fork (leaf 4276483) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 12080144436)) (.fork (leaf 26) (.fork (leaf 2) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 131177380490088539141456018)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4473269) (leaf 4473267)))) (.fork (.fork (leaf 4473219) (leaf 130)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 69826572574767) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 123318403422882320981590152)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 4473241) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 68723839311925) (leaf 89464347826477860678565896)) (.fork (leaf 66528037642281) (.fork (leaf 111225344864161882050265136) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4227405) (.fork (leaf 4235779) (leaf 4211023)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 4497955) (leaf 62129722662989))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 121506572230805) (leaf 4342019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4358499)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4407707) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 4260209)) (.fork (leaf 4268551) (.fork (leaf 4211031) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 100949364644900102929465358)) (.fork (leaf 43433863553039) (.fork (leaf 62129856700463) (leaf 117108257235077)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 111225898279995991730552880) (leaf 70927023743041))) (.fork (leaf 68727060930661) (.fork (leaf 70926889525313) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 122)) (.fork (leaf 8255332411) (.fork (leaf 1193447346517305449837751713954) (leaf 136905641205973)))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 141304224555201)) (.fork (leaf 4489697) (.fork (leaf 82209907429036952849055752) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 82209907429036952849072136)) (.fork (leaf 25840603766799) (.fork (leaf 35736342749201) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 123708011454623) (leaf 154))) (.fork (leaf 15033172027) (.fork (leaf 97) (leaf 62129856897071)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4276579)) (.fork (leaf 4342043) (.fork (leaf 4210971) (leaf 4292987)))) (.fork (.fork (leaf 4210947) (leaf 25839664226311)) (.fork (leaf 67627415068771) (.fork (leaf 67627280851043) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4465183) (leaf 89464347826477860678582280)) (.fork (leaf 25841275035655) (.fork (leaf 942091) (leaf 2348900355)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 62129722466349) (leaf 102762974726246480931749908))) (.fork (leaf 51132995575837) (.fork (leaf 8657575999) (leaf 8255332459)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 4358513)) (.fork (leaf 4211067) (.fork (leaf 4211043) (leaf 4210991)))) (.fork (.fork (leaf 4210987) (leaf 4342033)) (.fork (leaf 4227345) (.fork (leaf 125132013540254747425161358) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 4309291)) (.fork (leaf 4260143) (.fork (leaf 4334095) (leaf 4325755)))) (.fork (.fork (leaf 4243835) (.fork (leaf 152334099125939478508273848) (leaf 134706081079523))) (.fork (leaf 130307766132963) (.fork (leaf 226) (leaf 12080021523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 4424161)) (.fork (leaf 42333143965709) (.fork (leaf 82209907429028706310520840) (leaf 14844413698051)))) (.fork (.fork (leaf 14844279480323) (leaf 100344827885064449117683724)) (.fork (leaf 55530505183301) (.fork (leaf 39033669476355) (leaf 140244250453817950360633488))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 152334099125940578825207992)) (.fork (leaf 4473337) (.fork (leaf 4473315) (leaf 4424129)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 140204578693311) (leaf 4358441))) (.fork (leaf 4342089) (.fork (leaf 99135754527527676485877768) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 4489665)) (.fork (leaf 4489627) (.fork (leaf 250) (leaf 4292977)))) (.fork (.fork (leaf 4276521) (leaf 4276553)) (.fork (leaf 139103322218701) (.fork (leaf 122109330011298504329281668) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 139104127393965)) (.fork (leaf 139105067245805) (.fork (leaf 4243797) (leaf 4210999)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 102762974726248130400518164))) (.fork (leaf 4292881) (.fork (leaf 4276505) (leaf 62127843385361))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 113643749955257345633878072)) (.fork (leaf 68727597867093) (.fork (leaf 4276601) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 140848787191138354948751506)) (.fork (leaf 62129453998121) (.fork (leaf 134705544192197) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4309321)) (.fork (leaf 4227401) (.fork (leaf 66526426865737) (leaf 136351119769646)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 16643981331) (leaf 16643981419))) (.fork (leaf 16643981371) (.fork (leaf 16643981347) (leaf 16643981427)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16643981379)) (.fork (leaf 130307497681093) (.fork (leaf 35736342732825) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 4227353) (leaf 68727597867109)) (.fork (leaf 4358521) (.fork (leaf 4342041) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 69827109511271)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 35736342749209) (leaf 59927477723179)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 4243811) (leaf 83418980840616371454885892))) (.fork (leaf 66528306044981) (.fork (leaf 69827243729007) (leaf 17044242358287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 65428391780451)) (.fork (leaf 17044108140551) (.fork (leaf 34636696870935) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 91277957880799342247591950)) (.fork (leaf 65427854876711) (.fork (leaf 56628003282983) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 4362592317)) (.fork (leaf 35738356146207) (.fork (leaf 4260169) (leaf 61027123585063)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 68727732084797) (leaf 88255274414894044026257412))) (.fork (leaf 68723839311917) (.fork (leaf 4243749) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 21441483431939)) (.fork (leaf 4227369) (.fork (leaf 112434676543674628493180980) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 64328209031205)) (.fork (leaf 4309289) (.fork (leaf 4325657) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4211047)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 59930162520133) (leaf 64328209031237)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 37934023614467) (leaf 37934560485379))) (.fork (leaf 942099) (.fork (leaf 876563) (leaf 14844950634499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 2348965891)) (.fork (leaf 67623924883483) (.fork (leaf 67624193450011) (leaf 4227349)))) (.fork (.fork (leaf 4243789) (leaf 62127843418185)) (.fork (leaf 62129722662957) (.fork (leaf 124527476834463938610626700) (leaf 4243813))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 141452438435198677238186132)) (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4260113)))) (.fork (.fork (leaf 4260215) (.fork (leaf 1946378251) (leaf 23641312026627))) (.fork (leaf 30238247673863) (.fork (leaf 6778806307) (leaf 6778806339)))))) (.fork (.fork (.fork (.fork (leaf 7718346851) (leaf 7181475939)) (.fork (leaf 6913040483) (.fork (leaf 100949364581849158054887438) (leaf 54430859288579)))) (.fork (.fork (leaf 54430590853123) (leaf 15944730714125)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 68727732084829) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 4227445)) (.fork (leaf 33537051025429) (.fork (leaf 95509714816837451367415836) (leaf 33538124898341)))) (.fork (.fork (leaf 64325524299797) (.fork (leaf 4243773) (leaf 68727732019261))) (.fork (leaf 4292929) (.fork (leaf 68727060930637) (leaf 4260161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 62127843434573)) (.fork (leaf 876611) (.fork (leaf 68727597867061) (leaf 876555)))) (.fork (.fork (leaf 4496384003) (leaf 4227393)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 4227389) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4424117)) (.fork (leaf 4243837) (.fork (leaf 876579) (leaf 286731)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54428443107331) (leaf 54428308889603))) (.fork (leaf 64327135043605) (.fork (leaf 54430456635395) (leaf 4496351235)))))) (.fork (.fork (.fork (.fork (leaf 2348867587) (leaf 12645390409731)) (.fork (leaf 68727060930605) (.fork (leaf 52228882915351) (leaf 4211071)))) (.fork (.fork (leaf 4243757) (leaf 90673421238059478307602444)) (.fork (leaf 20342374440963) (.fork (leaf 11545744547843) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 15944596496389)) (.fork (leaf 6913024067) (.fork (leaf 4496334851) (leaf 738254851)))) (.fork (.fork (leaf 738238467) (.fork (leaf 7181492323) (leaf 67627146567723))) (.fork (leaf 6913024035) (.fork (leaf 2348851203) (leaf 4243739)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 4227373)) (.fork (leaf 4227365) (.fork (leaf 4362575905) (leaf 4362592289)))) (.fork (.fork (leaf 55528894341157) (leaf 123709890928797)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 105181121531399715726983196) (leaf 4243805))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 102762974708232082422267924)) (.fork (leaf 4407735) (.fork (leaf 4424089) (leaf 99516339658901)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4227429) (leaf 100615985504407))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 139105067245789)))))) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4530727)) (.fork (leaf 4506057) (.fork (leaf 4424137) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 123709622395033) (leaf 147497805479605312215908520)) (.fork (leaf 4424185) (.fork (leaf 4424169) (leaf 1974385))))) (.fork (.fork (.fork (leaf 4555257) (leaf 4506089)) (.fork (leaf 4563499) (.fork (leaf 4538777) (leaf 136904298930329)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 140204578824415) (leaf 43435608825863))) (.fork (leaf 47830433718279) (.fork (leaf 47830836387863) (leaf 131781917195880447467733140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322675) (leaf 46734412161093)) (.fork (leaf 42336097181701) (.fork (leaf 4473271) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 136905775308983) (leaf 14362632278)) (.fork (leaf 124806583574659) (.fork (leaf 124805778268291) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 128108474425541)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 122713866609000723063652486) (leaf 4407703)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 136904298930377) (leaf 4456857))) (.fork (leaf 10939990040) (.fork (leaf 139104933028021) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 4456929)) (.fork (leaf 139103322218653) (.fork (leaf 42334217707533) (leaf 43432789811215)))) (.fork (.fork (leaf 11543207980) (leaf 131781917195880447467618452)) (.fork (leaf 125906229436549) (.fork (leaf 62129454227497) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 4473321)) (.fork (leaf 4473289) (.fork (leaf 13087653934) (leaf 13423370312)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 4522489) (leaf 13087637548))) (.fork (leaf 62127843418129) (.fork (leaf 13087473688) (leaf 62126769446929)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15369789635)) (.fork (leaf 1597555) (.fork (leaf 1597547) (leaf 1597499)))) (.fork (.fork (leaf 1597475) (leaf 1597459)) (.fork (leaf 1597451) (.fork (leaf 124807926014083) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 1597507) (leaf 1253401)) (.fork (leaf 1761367) (.fork (leaf 149311710749391465442230478) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 120295719821861886777966726) (leaf 4489711))) (.fork (leaf 4489647) (.fork (leaf 4489615) (leaf 4473239)))))) (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 142057860602721072089546950)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1908841) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 11678277678) (leaf 4424189)) (.fork (leaf 4489725) (.fork (leaf 99516339626117) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 4456953) (leaf 15369789603)) (.fork (leaf 4489695) (.fork (leaf 140204444672183) (leaf 11543085075)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 4440477) (leaf 130572843752768134553338000))) (.fork (leaf 4489649) (.fork (leaf 15504007331) (leaf 1335411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 1335363)) (.fork (leaf 1335355) (.fork (leaf 1335315) (leaf 1335307)))) (.fork (.fork (leaf 124806046703747) (leaf 1335331)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 130306155323533) (leaf 130304007577765))))) (.fork (.fork (.fork (leaf 4440557) (leaf 43433863667727)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 127550160255335989672951942) (leaf 4407719))) (.fork (leaf 4407775) (.fork (leaf 137826103698205960868233352) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 1417261)) (.fork (leaf 15235309731) (.fork (leaf 62126769446953) (leaf 1712209)))) (.fork (.fork (leaf 139035177109789777520525452) (leaf 138430640403999518663131274)) (.fork (leaf 11677425710) (.fork (leaf 116559910174766) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14227767315) (leaf 17043571204103)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 62129454243913) (leaf 62129454227529)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 55531042054213) (leaf 61029808365639))) (.fork (leaf 47833655336967) (.fork (leaf 46734143692805) (leaf 42332338626565))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 103366625961301253300994070)) (.fork (leaf 52228882915343) (.fork (leaf 99135164195684672269221896) (leaf 14362001475)))) (.fork (.fork (leaf 13422362691) (leaf 10201096216)) (.fork (leaf 548923) (.fork (leaf 548883) (leaf 548875))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 24741763391493)) (.fork (leaf 62129454243881) (.fork (leaf 136905775440055) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 11543085091) (leaf 39035280089091))) (.fork (leaf 24740957921293) (.fork (leaf 30239321546759) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 93694038668630720082395158)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 4210995) (leaf 4260151)))) (.fork (.fork (leaf 13422649416) (leaf 13422362643)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 67627683438643) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 90673421238059478307651620)) (.fork (leaf 55528357437477) (.fork (leaf 4555235) (leaf 4538755)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 20341837570051) (leaf 7181459523))) (.fork (leaf 59930162520101) (.fork (leaf 61029808365607) (leaf 33537051025421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 99135754491495030974873608)) (.fork (leaf 35738356211743) (.fork (leaf 4407779) (leaf 69823350956087)))) (.fork (.fork (leaf 4243715) (leaf 8657575969)) (.fork (leaf 70926621089857) (.fork (leaf 67624059232283) (leaf 134804600693310393056346270))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4440475)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 90719709601923) (leaf 122609976533143)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 108311895646339) (leaf 117661166649416))) (.fork (leaf 66526426882133) (.fork (leaf 116561655005256) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 66528440148023) (leaf 66528440279127)))) (.fork (.fork (leaf 96217938911367) (leaf 87421443301511)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 69827109511255) (leaf 14227955796))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 90671650296583557193433100)) (.fork (leaf 35738221912093) (.fork (leaf 139103322218709) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 4227381) (leaf 11677319203))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 83022725570691) (leaf 91819355463811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 93091568007182266614972436)) (.fork (leaf 66528305913909) (.fork (leaf 69826572574799) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 47834058006599) (leaf 4260137)) (.fork (leaf 86321931657349) (.fork (leaf 123709622509721) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 139101174472877)) (.fork (leaf 4260121) (.fork (leaf 69827243663423) (leaf 34636696870927)))) (.fork (.fork (leaf 1564735) (.fork (leaf 131407143526567) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 131177380490087439629828242) (leaf 93089501971846011145191444)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 123710025162911)) (.fork (leaf 123709622509769) (.fork (leaf 123709622509781) (leaf 28039358603267)))) (.fork (.fork (leaf 65424633159703) (leaf 56628540153895)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 65425170161703) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 59928820162629)) (.fork (leaf 59929625501773) (.fork (leaf 18144022454295) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 139101174472861) (.fork (leaf 90068884532267569981440010) (leaf 117661971955796))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 66528037642343)) (.fork (leaf 66528037642341) (.fork (leaf 14227767363) (leaf 4407791)))) (.fork (.fork (leaf 4407727) (leaf 128759233702948603344208010)) (.fork (leaf 136350985551916) (.fork (leaf 11543666732) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 98967589650476)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 69826975031351) (leaf 47832447049751)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 86322065875085) (leaf 4440493))) (.fork (leaf 4424109) (.fork (leaf 119691183116071077963448452) (leaf 123709890928845)))))) (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 140204578889951)) (.fork (leaf 138005287166179) (.fork (leaf 139105067245757) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 114912724033677) (leaf 108311358775427)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 146893563953245979992965286) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 127005338427527)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 127005875298439) (leaf 147498100659037338227769512)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 129968307114532419996565670) (leaf 122606218076303))) (.fork (leaf 140202833862815) (.fork (leaf 138004750229731) (leaf 86441664369572614550765582))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 56630151028807)) (.fork (leaf 69827243728991) (.fork (leaf 100344827939109294114947084) (leaf 41233498071043)))) (.fork (.fork (leaf 66528440279095) (leaf 8523849851)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 69826975162423) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 65427854778423)) (.fork (leaf 117110136316053) (.fork (leaf 136902151184537) (leaf 134705812644067)))) (.fork (.fork (leaf 1826911) (leaf 2072701)) (.fork (leaf 56630687948871) (.fork (leaf 93696104703966975552176150) (leaf 136902151184565)))))) (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 117108525703317)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 30238650327047) (leaf 35738356211759)))) (.fork (.fork (leaf 103914386186389) (leaf 37935634227203)) (.fork (leaf 17114833147) (.fork (leaf 106115557138605) (leaf 4456927))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 4407767)) (.fork (leaf 4407763) (.fork (leaf 129968307051481475121987726) (leaf 68727329169461)))) (.fork (.fork (leaf 69825364353055) (.fork (leaf 69823350956063) (leaf 121508719730843))) (.fork (leaf 131407277777123) (.fork (leaf 4407743) (leaf 43432789794823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 55528894275589)) (.fork (leaf 65426781003847) (.fork (leaf 65427317907539) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 4211027) (leaf 55531042086981)) (.fork (leaf 64328208916533) (.fork (leaf 4325685) (leaf 4309349))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 62127843434513)) (.fork (leaf 136353669906516) (.fork (leaf 136351522422836) (leaf 12080078900)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 67623924949019) (leaf 116560312827956))) (.fork (leaf 14227767331) (.fork (leaf 54429248413699) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 59929625468997)) (.fork (leaf 51132727140421) (.fork (leaf 4362575921) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 14228021332) (leaf 67627683438675)) (.fork (leaf 67627817787491) (.fork (leaf 15033172035) (leaf 15033327712))))) (.fork (.fork (.fork (leaf 15033262176) (leaf 1892455)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1941613) (leaf 2007157)))) (.fork (.fork (leaf 1155085) (.fork (leaf 1744981) (leaf 55530505150469))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 118210990497927) (leaf 1105927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 95118293049477)) (.fork (leaf 136354475212896) (.fork (leaf 130303739076749) (leaf 1351717)))) (.fork (.fork (leaf 876603) (leaf 942147)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 139105067180253) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 123156980039726)) (.fork (leaf 139103053717661) (.fork (leaf 123157382692916) (leaf 942115)))) (.fork (.fork (leaf 483363) (.fork (leaf 4440533) (leaf 4407731))) (.fork (leaf 139104127590573) (.fork (leaf 123158724870216) (leaf 135805190037703)))))) (.fork (.fork (.fork (.fork (leaf 136905775554793) (leaf 139104933028069)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 139104933028053) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 4440517) (leaf 4407783)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 123159664394326) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 4407799) (leaf 136905775440087)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 4522451) (leaf 4456919)))) (.fork (.fork (leaf 4505987) (.fork (leaf 1957999) (leaf 29140078370853))) (.fork (leaf 35738221977645) (.fork (leaf 123156845821996) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 140204578889919)) (.fork (leaf 15504023779) (.fork (leaf 4489643) (leaf 4456951)))) (.fork (.fork (leaf 4456879) (leaf 4424101)) (.fork (leaf 4440547) (.fork (leaf 15033172003) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 135805726941411)) (.fork (leaf 4407723) (.fork (leaf 4473335) (leaf 4473253)))) (.fork (.fork (leaf 286739) (.fork (leaf 127008023044231) (leaf 69827243663455))) (.fork (leaf 4227413) (.fork (leaf 117659824472116) (leaf 42334217674757)))))) (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 109963242962996)) (.fork (leaf 13422362683) (.fork (leaf 14362001467) (leaf 4342101)))) (.fork (.fork (leaf 4358453) (leaf 69825364418639)) (.fork (leaf 14362001427) (.fork (leaf 45631544647683) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 14362239062)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 52232641437727) (leaf 13422714952)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 14362001419) (leaf 11543085067))) (.fork (leaf 12080021515) (.fork (leaf 13422362635) (leaf 3959644171))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 4489681)) (.fork (leaf 48934106603593) (.fork (leaf 4424145) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4424133) (.fork (leaf 14362173526) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4506065) (leaf 1646665)) (.fork (leaf 123709085556937) (.fork (leaf 483339) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4243717) (leaf 4227333))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 140200686117039) (leaf 4440453)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 142057860602721072089448598)) (.fork (leaf 127008023060679) (.fork (leaf 140204310323415) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 62126769446959) (leaf 1876069)) (.fork (leaf 139104127590605) (.fork (leaf 151124878140404171691163828) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 7181459491)) (.fork (leaf 103972048137830297584074776) (.fork (leaf 103971162662587912732344344) (leaf 4276569)))) (.fork (.fork (leaf 1613893) (.fork (leaf 4424181) (leaf 4227417))) (.fork (leaf 112711552966797) (.fork (leaf 139104664330421) (leaf 139104664461525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130305886822541) (leaf 122609976631495)) (.fork (leaf 130307497681061) (.fork (leaf 139104664461493) (leaf 109412615250051)))) (.fork (.fork (leaf 109411004637315) (leaf 111225898279995991999184976)) (.fork (leaf 4440525) (.fork (leaf 4407755) (leaf 4407687))))) (.fork (.fork (.fork (leaf 135804653068499) (leaf 4342105)) (.fork (leaf 135804653068439) (.fork (leaf 151729562424653919393988790) (leaf 135804116066455)))) (.fork (.fork (leaf 140244250521373594172883088) (.fork (leaf 117111747322053) (leaf 142056975131983386175389846))) (.fork (leaf 117111478853765) (.fork (leaf 56628540203047) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 135805189939383) (leaf 126945623549545180858433668)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 135802505322663) (leaf 109962840309806)))) (.fork (.fork (leaf 135804653068487) (leaf 127550160291364786691915910)) (.fork (leaf 9060786307) (.fork (leaf 4440565) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4407695) (leaf 11677491246)) (.fork (leaf 122609976631447) (.fork (leaf 116559775957036) (leaf 117659287601196)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 136353804124246) (leaf 14362001443))) (.fork (leaf 66526426882121) (.fork (leaf 1679437) (leaf 11677319179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 106115557138589)) (.fork (leaf 12953575613) (.fork (leaf 4260127) (leaf 70926084202605)))) (.fork (.fork (leaf 105785658228184424664186910) (leaf 4260191)) (.fork (leaf 4260175) (.fork (leaf 2080595979) (leaf 47830836371463))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 8657575985)) (.fork (leaf 8657575997) (.fork (leaf 1286173) (leaf 10671595675)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 128759233702949702855835786) (leaf 106115691307167))) (.fork (leaf 106115691372703) (.fork (leaf 125908377215173) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 11677818926)) (.fork (leaf 67627146567755) (.fork (leaf 1810525) (leaf 1302559)))) (.fork (.fork (leaf 4440469) (leaf 4440461)) (.fork (leaf 105015642841239) (.fork (leaf 4506027) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4522395)) (.fork (leaf 4456943) (.fork (leaf 4456847) (leaf 87421577519247)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 59929625468941) (leaf 137221566992417901034094726))) (.fork (leaf 121510330671253) (.fork (leaf 56628540137479) (leaf 4473287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 11677319187)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 4407751) (leaf 4407711)))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 55531981545509)) (.fork (leaf 42334217805837) (.fork (leaf 4243781) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 4506059) (leaf 30239724216359)) (.fork (leaf 46732801155093) (.fork (leaf 47832447000599) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 61028331806791) (.fork (leaf 123708011454617) (leaf 1318945))) (.fork (leaf 110511187370117) (.fork (leaf 110511187370119) (leaf 106115288703129)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 12953526433)) (.fork (leaf 127007083520135) (.fork (leaf 134705007206549) (leaf 141303956119745)))) (.fork (.fork (leaf 68727329300533) (leaf 12953575601)) (.fork (leaf 68727329300565) (.fork (leaf 2039929) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 4473301)) (.fork (leaf 69827243728959) (.fork (leaf 103972048137830297584173080) (leaf 4210975)))) (.fork (.fork (leaf 4292907) (.fork (leaf 48934106505241) (leaf 48933972287513))) (.fork (leaf 66526426767385) (.fork (leaf 10200743947) (leaf 56629748359175)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 2105473)) (.fork (leaf 1275109379) (.fork (leaf 1990675) (leaf 1925139)))) (.fork (.fork (leaf 1794067) (leaf 1531923)) (.fork (leaf 1138707) (.fork (leaf 1204243) (leaf 89464347790445215167578120))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 136349643374616)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 68727731888189) (leaf 52231030431771)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 69827243532351) (leaf 68725718491165))) (.fork (leaf 51131384569883) (.fork (leaf 64325524299813) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 1777753)) (.fork (leaf 48934106603545) (.fork (leaf 34638307680295) (leaf 118482109776551452888604806)))) (.fork (.fork (leaf 118482109776551452888604804) (leaf 103972048137830297584173128)) (.fork (leaf 90718904295555) (.fork (leaf 131407143526599) (leaf 1368103))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 1171471)) (.fork (leaf 12953559225) (.fork (leaf 12953575609) (leaf 12953526449)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125907840344261) (leaf 4473225))) (.fork (leaf 125908377247941) (.fork (leaf 59926403915789) (leaf 59927477723149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59926403964941) (leaf 145080544100153216969933008)) (.fork (leaf 138003676356763) (.fork (leaf 138003542139035) (leaf 4424073)))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 108311090339971)) (.fork (leaf 127005875364007) (.fork (leaf 123318403422882320981606548) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 109410601984131)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 4243829) (leaf 10201423896)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 942139) (leaf 483347))) (.fork (leaf 4489631) (.fork (leaf 4489629) (leaf 4325715)))))) (.fork (.fork (.fork (.fork (leaf 4309251) (leaf 3959660571)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 59928551661581) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 61028197556239) (leaf 4227421)) (.fork (leaf 8389615731) (.fork (leaf 123709890863261) (leaf 61026049777679))))) (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 1433647)) (.fork (leaf 4456903) (.fork (leaf 66526426865689) (leaf 1946378259)))) (.fork (.fork (leaf 103972048137830297449857048) (.fork (leaf 469803011) (leaf 11677884462))) (.fork (leaf 61028197556295) (.fork (leaf 1499191) (leaf 7718363235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 8523833403)) (.fork (leaf 3959676955) (.fork (leaf 4473303) (leaf 16644530296)))) (.fork (.fork (leaf 14362828886) (leaf 1532019)) (.fork (leaf 1532011) (.fork (leaf 1925235) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1925227)) (.fork (leaf 123710025212113) (.fork (leaf 77524764762243) (leaf 118482109776547054372307076)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 84122774184073))) (.fork (leaf 4325721) (.fork (leaf 135804116164759) (leaf 7718396003)))))) (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 1531939)) (.fork (leaf 1531963) (.fork (leaf 14698266670) (leaf 1794163)))) (.fork (.fork (leaf 1794155) (leaf 16308879406)) (.fork (leaf 1990763) (.fork (leaf 1990723) (leaf 1990771))))) (.fork (.fork (.fork (leaf 4276535) (leaf 16309092424)) (.fork (leaf 16644989048) (.fork (leaf 122108149311589196837830788) (leaf 81922811273347)))) (.fork (.fork (leaf 123709890896033) (.fork (leaf 122712686017380005652349062) (leaf 4473237))) (.fork (leaf 4506061) (.fork (leaf 4522397) (leaf 4424093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522493) (leaf 1630279)) (.fork (leaf 4456913) (.fork (leaf 4506029) (leaf 118209782145159)))) (.fork (.fork (leaf 8389615675) (leaf 14228283476)) (.fork (leaf 10201751576) (.fork (leaf 13422977096) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1204291)) (.fork (leaf 1204283) (.fork (leaf 116008879808643) (leaf 85222285795459)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 4292911) (leaf 4506083))) (.fork (leaf 1812094987) (.fork (leaf 4325659) (leaf 64325524299827)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 1335443)) (.fork (leaf 34638307581975) (.fork (leaf 1204259) (leaf 1204235)))) (.fork (.fork (leaf 17248559281) (leaf 1925187)) (.fork (leaf 1794115) (.fork (leaf 1531971) (leaf 1138755))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 66526426882073)) (.fork (leaf 59930430972003) (.fork (leaf 57731273482279) (leaf 1990715)))) (.fork (.fork (leaf 1990667) (.fork (leaf 123709622493337) (leaf 1138747))) (.fork (leaf 1138699) (.fork (leaf 14228611156) (leaf 12550602776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 1597627)) (.fork (leaf 1532067) (.fork (leaf 1532051) (leaf 1532043)))) (.fork (.fork (leaf 1794107) (leaf 1794059)) (.fork (leaf 1138795) (.fork (leaf 1138803) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1794083)) (.fork (leaf 1138723) (.fork (leaf 17114816755) (leaf 138005152948451)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 16309313731) (leaf 16644595832))) (.fork (leaf 4243755) (.fork (leaf 59928551710733) (leaf 98531217821732469624815622)))))) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4496580611)) (.fork (leaf 16644333688) (.fork (leaf 4210967) (leaf 4522419)))) (.fork (.fork (leaf 114912455614601) (leaf 128107132035209)) (.fork (leaf 70926084153425) (.fork (leaf 117657945423896) (leaf 4211039))))) (.fork (.fork (.fork (leaf 65426915254343) (leaf 65427317923927)) (.fork (leaf 8523833451) (.fork (leaf 4342095) (leaf 4358447)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 4243741) (leaf 61029271330887))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 46734412128261) (leaf 70926084202601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 4210951)) (.fork (leaf 8523833459) (.fork (leaf 125905692565637) (leaf 114912455598217)))) (.fork (.fork (leaf 141304224751809) (leaf 4276533)) (.fork (leaf 4342093) (.fork (leaf 4358445) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 114912455614661) (leaf 152334099125940578825339096)) (.fork (leaf 4473317) (.fork (leaf 12953559201) (leaf 17248559265)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 1450033) (leaf 61029271330831))) (.fork (leaf 1275158531) (.fork (leaf 1531915) (leaf 12953559217)))))) (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 51133264076821)) (.fork (leaf 70926084186217) (.fork (leaf 33538661720085) (leaf 4456887)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 141304358772929)) (.fork (leaf 4407803) (.fork (leaf 4260167) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4538779)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 134200063987519584241811612) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 140202833862871) (leaf 148707174052606756505026764))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 4456863) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 140204578889967)) (.fork (leaf 140204444672231) (.fork (leaf 129363770354696766184784012) (leaf 4473333)))) (.fork (.fork (leaf 4473255) (leaf 117111747289221)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 4440509) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 2080595987)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 149311194236051052899713198) (leaf 134705007206611)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 4440541) (leaf 95669054717996))) (.fork (leaf 1482805) (.fork (leaf 125909316706469) (leaf 140204578824383)))))) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 121510330736797)) (.fork (leaf 30239724199943) (.fork (leaf 134705544192165) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 139035177109791426989342860) (leaf 144474900589715786290544798)) (.fork (leaf 62126769446957) (.fork (leaf 52229017165851) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 4424157) (leaf 151729341059218685667492022)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 134702859460773) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 121510330785989) (.fork (leaf 121510330785941) (leaf 140204310192311))) (.fork (leaf 120295719893919480815894662) (.fork (leaf 128107132035271) (leaf 130304812884109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915460059277) (leaf 4440549)) (.fork (leaf 66528440393817) (.fork (leaf 4424173) (leaf 4555197)))) (.fork (.fork (leaf 4538845) (leaf 4489661)) (.fork (leaf 4424125) (.fork (leaf 4456871) (leaf 4506093))))) (.fork (.fork (.fork (leaf 4505997) (leaf 4456905)) (.fork (leaf 4522461) (.fork (leaf 4489693) (leaf 4489727)))) (.fork (.fork (leaf 4456959) (.fork (leaf 140203773452463) (leaf 135805190037671))) (.fork (leaf 68725718556701) (.fork (leaf 4489645) (leaf 4489613)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 130304812884139)) (.fork (leaf 2080612379) (.fork (leaf 103367511432038939215151174) (leaf 4489709)))) (.fork (.fork (leaf 17248559289) (leaf 15772319828)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 134704470319253) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 4522491) (leaf 34638307680279)) (.fork (leaf 118209782210711) (.fork (leaf 123155503644696) (leaf 15033917536)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 4227453) (leaf 4473319))) (.fork (leaf 108312969388163) (.fork (leaf 136905775554745) (leaf 192)))))))))))) (leaf 35737953558569))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩

set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog :=
  (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4310e2040a4e1c0206010418800c43fa200c107e881f440525031386c0830840445030f810f8086c0617022301e84066e1c021bd105e880f4403360ec08183c77441ba20303840880bfe03560340817dc16440ba203e106c08274205ef01d1009087b4205e70ed106d081b44124102ef86c08134205d708110173c2b44150102e386c080a4205bf02d10e688334205b704d1054040b5e11a21c408169c7c041e021c110f40803441b020da1061087d4404461c808167c2044048203e10165c3604054102c78ee080d84022e0c408161c23041ea203a10fa081d4405021b50815fc23041842042106c0801043d0203e1001087044102202bb878082d443e8102b781a88700205671dc1028081384170203008157c7544124102ab832083542054f0ac101b040a8e0ec200410db082a02045f022f0e5040a7e0c02055104a88700402a21e50814dc7f04052e03e106c0872841ca20a50814bc23040b22081103288264414a21ca102d0836040c82027b01d08084a042f08c10110830041b02040101f0809ec384202168149c089c04a1028f8147821440b2203e103488360400820c21074880a2a051f021f010d80a2e04461c908143c7d0413221c508141c31443901027f8100811443801027b8f4080f843822085102c8409de1182026b0e088214400a205910139c7d0407c2026f86c08128204d708c10f40873841b0204010250830443e82099102c84099e3f2203208131c230404420c0106c0810043d0203e10e108704404bf0591012dc3e443e8102578fa080104004102538f8083c040495024f8f0881e443721024b8190872840b420d81032087a0407c20b910e088091e102202438f4881102047f08c10f4882a443e821f0107808704404770321011bc7a0404670d810e50408be1b021e8106a080e441681020b8460830841002042106c08100400821e8101f0820840042020a8115c76440481022780ff87f04043708c1014883f841d220d8102008010409421ce103488086a044706010648836443801021f84608308408420d81002087a0407c20021010dc7044042f0591040882644042701910fa0407fe052201b70748807fc00821e91034882042041f08c10110830043f020d810200801043d0203e10e108210404170811022087a44152202078e088080e1e021f4080ffc230405220fe10748836040802004106508128439c2069102208704410220f0100fdc2a443e8101f7830080a4407c21c910408832443c221c0102208200403e7040104104076e1f42049100ed407be0c2206810188407ae112200910f8883c440e221b11058880c44038e1d1080f3c068c39c101e38688879040a22091106c0836841942011100efc11043c22081080edc384403c101d786c080884040101d3802082a82039f0e01060080b84039700c701004071e3fc200ae80e1c3284088101bf8308802ba01570a110108402be015e00ab0059806ee0d420aa106c080104194204a104508034a036f044100d9c3604194101af8e08806ae02760c1080d3c1044102101a3820083f82033f00110ff08270203370fe100cbc10040fc101938df08063e02fe0be080c5c360407c1018781f08060e1b021de080bfc19041bc1017b82f08338202ef09e100f0405ce0802016f81708248202d704e10ee04059e17020c8080b1c00bc110209010f7083b8202bf0c4104c0821840dc2078080adc2d0402af0f6100a9c738408020ae080a7c360408020ca10e708052e00de044080a3c2a0402870341009fc0b84027704010e704012e00961dc0809bc6f0419c204e1047081b04021e1dc10160803843ec203608099c3d84025f09210095c1d8400821b608093c360405421ca10091c09040641011f808582e04021d011b85b080d82022f09810eb04044e170206c08087c1b04158207808085c3e841ac2056106608041e12c2016105d04040e3cc20780807fc38040c0202010e00839841b8209c0807dc198414c100f787008180404c21c610630403ce0c0208c10fa0800840082042102308700201df064102d08710201d7082102008708201cf098104304038e00c21fa08011c23040442002300554037e11820c2100578008e1b020e2103108008a01b70fa103d086e841741004f8f80871020177007305a0802ec1e4203a10ed0819041b4205a104d08013a01a70073005f4033e03421ea107504000e1c02000303004032e118206a1055083604008202a10e5083284094208a100398032c019e00a10f908034c1e42008e806bc1c84364100d3806982c840482054106a080c8201a70d4107404033e1a8200ba8065c38043a420d21005f4031e0a4209208061c04843c4100bf8460802ec0c4200a7003b87d02017708c1074082d041c4200b787a087d02014f08c103108029a01670e010300802cc04020a2104e08025c03821c008055c230404420c010fc083604080200410f4087084108200aa8059c1804012600970e00402be11820c210400810841b020401002087a04104200210055c01cc3e820f41003b82d04014f1fc102204028e0c020fc103e087002013f054104e04026e37820bc101e08770200ff0601003f82302012f0dc102e082702012701c10f6083b02011f0d4105a04022e19020b8103608021e158202c08041c73041981007f82608700200f706010460803043e81007787a081d04068100738da083c041681006f8dc080d0200d70481044080e0400cf1d4102804018e1a82054107408250400bf1e8106c08760200b701410f204015e1b020e408029c19041481004f8120871020097098106204011e0882004381008210400821f80801fc3e040f01003b8dc083a02006f098105c08060419020033828080e040901002f858080c041902050100408120200571d8106c081602004f098100c04008e3d020e80800fc1a041501001b814087202002f0b010180832040902088100408004e020205008007c7c041e0207008005c2c0406021d01068081404120201010f004001e1c02060105008000e04021c010600810041001) (ReplayFast.packedGroup 6 0x1e21028083c240e121e008167c6c243b8102fb852080d020417031f01a04081e02620b090f18836040c8204a105208081a052f0af1020080c2202d71d0900b5406be0c0201c106e08700204cf0d0904c081422071f008b02404089e1c0208c10e5083284088200a70df880b5e05ae03208149c23041c4206210e0840a6e3c22090881cbc0424150103878e708068c04a102738118878241c1206088193c28243b81034783c880824068d015780ab80d020497005701f040bce05e6025081b7c360401df04d1049040dee1c020601046080dec38120c09007780dbc04e202610e3086cc438e203f1012580c9c09621e9103a0809ca064f08c101918360407c2081100c880c9a0497024b019183604081204d1040487a0407c200090e088204401d60c7101c34092e0962024a81b7c088c1842042106c0801043d0203e10010820441182036f0710806443e8208710039403be1c020b7101b8875c404460d41007787fc206f70e0101bd83fc401e20f3103f880e5a06f708c101bd80a6c05260227031086fc411620bf10e0880e3c3d021ce106c0810041fc21c9101e8827c404cd029387008180438c21b310e3880fc43be2029301cb87f04035e0296814dc38040c0208c107108089c38c21b3101f8877c40526029b01cb40dee1c020f7106f887dc43e6205f101bd4089e1c0202270e4880f44041609f1014980e3c3f8202170100807c43de208f1017d82644059e02d306c08728406fe0a508169c230407c2081100c880dda06ff08c1015081284048202bf827887d02059f1c110e7081004039d020b870082304041602cf015f80dfc05a61f41014f82a4407060ef10378809ec05420ca101208029c04570af10e088080e00a602f0815fc0afc0c0102cf846080b3c04061bb10ec8808ac05420d81073880f841b6203b104084080e0c0208c101bf8080c1b020c2101508728419421cf10e0080904088200a702a887e4419e204f1038087d040ca21c508105c082c0716037f01018360404ce074101294080e11820a7101f08720410221f01010940e2e1c0208c10dd88094c1b0209b101f08204407621e910668803ac05a2038f010b80a5c041f08f1010040e3e071e020e8129c180411820c2102508099c38021f41025887e4404a5020b83008082c057f02bf015b4082e1182037f016987d04053e0a910133809ee1b020a71013d872040aa2020a8133c180418421ca1065087004014e0551013340a7e102203e105f0830441b0206410200830840ae207b1014f87202071f0e010460803c43ee2038f07108188438221ce1020083f840715038f811380e2e0e621c9081cbc3804072e0f7101c58083c16e2037106b880e3c0406032a81c5c38040c0208c10e908718436621c71059881104044e025306508208407a20d810200870c407c21c21040887d040ee2038a8195c38041182020f0db882dc406e20d7101c780cac3e0202bb01d18204403221f41013780dda074708c101f080e7e1b0204a101cdc3ec43e810397870080dec36e20b7101b8875c41ae2038f010180cac3e02039706c080b6a072f06010460812843e820397040882f840636064100a8815c4055d03978460806440577036701b740a9e12e21e2104c08048418820171004d80a9a06571c810538836043942032a8101c18041182095102d8879c407a20203014840e3e0c02038f040880f840d220d8100208308439420e910e00872440aa21f91033840e3e0c0208c101c780f4405220fe106c08100418421ca1025081ec4380205510e2080aec3901038f846080e0c071e095101d880e5c04070d810e508128404061c4081cbc180411820291073887a0439220db101cb87d04074200210320801040b420421033887e4438010397878080e4e16421c1081c7c230406fe1f410f8083c0439021c410119829c206ff06010250800841b02004105388108406fd038384608104416a20c7101c186e4206f70e0103008230406f602710e3086cc438e20b3102208089c04a60ca1041080f441b0204010e1880f84384208110fa08104407170c710dc840dee06f6020f870082304040202210107836041c4206210f408704206f70e010e58811c410e2037a81c3c6d44150103838300870c400e20d810320830843f62037f8e0081544390102af87d88794206f708c101bd8204407c20c1100888360408020da1025081ec439c206d101a082d0400e61f410dd880abc3901037b830082304047e037b01bf8360405221e810e48801cc3e820021002081084056d037f83008230418421ca10250870043e8205510780801cc14821ce100688190408020da105d883f8405c21f510e4880f4439021f9101d880c8415021db106d840dee0c0208c101bb8360409421f410f80801cc39c200d10200836841fc21f5101e8816c4390103778148826c407a201b10f5883342047f08c107588064406820a410320808c40d61037383008738411420401002083f84154203d1055883b0203ff0e0100118080200bf0e010158872c41a82054105a08017c196102938258822c401621f31079880a4c03fe020f0e4880f440e620e0103008080438c21b3105988094c06e607910f08808fc372204a106c0870c206e708c1040880f8418220d8102008128439c21f4103a080dba010f018104c082184010d036f86a08704204e708110129809ca06d7026f0fa040d9e39c20363820080d7e05c20a8081adc1904066103578768836840da20a8081a9c3b04069f02310320874c201570c4102708260417020d310298802aa06970c4102708260417020d31029882844126103478408804c417c203438320878c2067f004104504074e03a608a0819dc38c43b8102cf8f48818c4059d020b83008082c38010337851886e0406671e4100a9c054c0681032f8320808c206570d410e204092e1a82024a8127c70c407c2024f040840c9e01d602970125403ae11820f010053803ac3e8103238e5083284014e0320818fc36043d01031b81f081a441b020041061083a44061503178300823041862)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e810e1082104150203cf028fc11040f3203408233c38041942084106c0801040d421f81023383b020a370e01028983b043fd20201028bc088418021f8106c08100400821e810e1082104079e014a8289c1a8407ee0d810dc08070a0a1f0e01046086e641c420621074087a0439c208a106c08100400820221017082a840a170201054082e641d810507831083a020837091901cc8106c150105038490804fc1d01025387d08766404a604ff82c48746406320d990660413ee0b320998827bc0664088104f387c887c6209df0b210275c21c4068104cf82678138a09cf0c210e004138e11821e99074c81a6209bf1d890de0806040602098105c08342409c2010f026dc220409af0f810ee04094e0302030104c082e040d12025300874134e0c220a988267c0dbc3bc104cb830880a62098f1de10e4c836040c8204d105c880eac1241028b8110830041b020401014882004051504c3864c8778409320898825fc13243b8104bb804c87c62044f02270700408ce046604d0825bc2e04021504b3810083c64124104af8de08043c0f020b810430823243a02098100908240418820ba90169877041d520e308207c36040e32040e8255c065c05c104a78d8c80802094703d101d981b42093f0e010db880dc4089e0b18824dc3e841692078101298125e06321d1906604124e3b12010104404089e0442022701004123e1842080106c08100409a20c010063c24841c020e5100638122e0882039701004121e1a320cc081d7c724407a20f8901d740eae0a3203aa8241c010410820440823fc24640401047b8460838840c4201c881ddc30841da203bb0e48411de1c02060107b880ac402321e19070c81864143202190e0c800441832051105708360408020c21072081f84380209c107c481064103104738148806cc08a5019f87608067c08df00190233411ae3d2203408233c7fa4040100438700879041ec2045707f481fa40085046385708228408bf1e4107b082d041ba21be90220402ce0c220023806f8008c1d0201d300594116e015e03e702294115e3c820f6105f480fa4088104538ef4837a408810417821987282089f0b21066483b040bd2044f0e9840f5e13d21c00821dc332400220ec081f1c07a43dd200af0774410ae1a8206e881fbc1a8415420d81002081284114203f68201c2ba405d103f381f9873a419d20b0107d08100c02521e290714813a40c520a290114870a4185204290414800a408560fc901f1810ec379103c7842480f1c3c8201a381e7809bc0a2103df86c083082084f1cc904e040f9e19420821042083604080200410350820043f0200b281f1c23a407c60da9012480f9c06c21d610074826040b1207690fb4806fe0992042281f3c0f241b9203e70264806fc3b920f6906448172413020b8103b48109a07cf0ca901f340f8e07c6068900d4815841302012105c086da40a121e210fa48238406c203c906e482da4002203690eb48150407be09c106b481f8403460568820dc0b84032e0ec081f3c180407920dc9006f8700412d20551004b83504024e06a08215c742411021b4906408048417020ba90f10805a43e9208e101b0810ac07bf0f490264807843cd20ac88215c7a241e9204c900f0838c41cd206688201c100c09920b0107d0810ac14d20e4901348192438d20c690234821a400d21fa907d480f7c125203e705c081ea411c20361020d87a2407ae1ba88215c2c040856068900d4826040242018105d4878840a020ea9020b410ae1e92042a8227c190405e1044b84908111e3e820443813781342087f03a90ed4810ee00220406821bc0c7c1841043386c081a82085f0b8106b0410ae0216096105c0836a4049205a90213c1b040847038901944100e1f4209a900648100c099204228201c2c040d1201a904c08048403021e21028083aa408050423858083e84174200db0f548107c0a020ea9056483404170206a900f04107e0302098105548078207c70f4904b04106e16020fa10f24839240c9203e705c08238406c203c901548106c0d120981028480f8c04921c48820dc106c049203e307a48260412e21ee0820dc72a4195200ae820bc38c41e120f4905644104e1b02040f835083b02081704a9045440e8e3d120e3100548798207cf1f290624815243892024906a440f5e19c21e89079481ca40d821b29059480ca43a520b89069440fce16021bc107d080fcc1c92064901eb80f7c0a52092901f340fce16020fa101f9804a43c520e290314828a404521c290614810a4105200290fe480e8c1f92001103e48102c080e1bc88205c102c0ac20bc905c08222411c2048901b08722407921dc900df8372208171e8907a4813241742010f05c08172413921c8905444101e16420cc9076081a8415420d81002083284094208a101e78072406821ec901d5c3b24088103a381d180eaa080706c9056440fee0592001101fd40ffe39921c0081fdc2c841992035381a98182207ef03cf01a040fce0992010f03c080fcc170208c9006481584024200db0fa48078207e7010f01f7c2e041e92010a81efc1d243a12088101ef8030e01861b4881f5c76241692034881f3c0f8c130209710430800fc07bd03e38ea4814241a92054881efc2c041f421e4903248780207b7094900a440f5e16021bc107d0879241c9206490524809243892050906248260417020971008783e043c0103d3822480802079f08c10da0802da07970d810e7840f1e14620b21042480cca07870451010040efe12c200490fc440eee1f121c0081dbc06c407a103b386d083b42075f078901688000a074f1b89010040b3e1712038881d5c6f043b1203ab016787a241902008906c482e0411120589008782624031203a681d5c7a2418820981043083a240d12078101d3c2a2404a503a38de080a2439120c8902448260411120c41004480b3e110204810e8480b3a05770b2101a040cae16421ce101a04094e19c21f0905d040e2e0802027b860881642070704a1057880a7e1b02080881bfc0604130209708169c2c0403a2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb410dc0813da0e3f0c79003c808620e2f07170dac41c6e08f20879022041bee0df603a8838bc1b0c00f21fb88389c3ee4001103c3870080c6c392204e70e6880f0a0e1f01210fa441c2e10c207808383c060c3e3106b383dc81aca0e070d81025081bfe18721f40837bc23040dee1f410250870841b02040101f0820840bbe0590837bc230400a20f91022081bdc0b2104ef8ddc82a0209d70bb9010041bae07721e508369c2304194204a1036941b9e1c0206010018872e43b71061784088185c3b7102078103823020dc70c5904c083a220def018b065040a0e0c020db901414086e1d22021b0020821440d220590836fc16e4137201b88121c230405220fe1074883604080200410650873840d22024302c841b5e118206d7036f878641c320471037b87ae404460c21021083604008203e1001081644027206e28251c128c150106f7867481bdc0dce0810837bc1804118206f7037581b9c0b220eb9015c813ac3e8204a106c080a441ce20a710f4081ae4390205b10277836c209d708c100c882d4439021f5106d08034409d506eb809c81baa0def0637000f41b7e0dbe08110088836840da206f6837dc38040c0200310fe881ae20def0ce9000f41bce0c6205e8836fc33a40dbd06e38fa0821c40c9d06df855c81b7c002206e28377c0b040f0204bf845c812fa0dc706e30375c16440dcf011106d081b44003d06e3815c804e403f60d810337407ee11820ca10250807ea0dbf02930e708100405c2001e836dc38040c0200310e5c87ce20c370791030d41b5e0c8e0ce90eec804fc052506d3835d87d020d9f00e70620418de118204d10368836041b4204a10088820440c6e05908365c33a43bb1024387c88264404861c108363c230403220a9102ef870420d870cb9025c83d620c6f0c71031b415fe0afe08b9004341afe11820801021081004008208210010807ee03f60440835dc20440b22079104c8811020d6f0d81032081a7c007200b90f5887ce20d6704c900f041abe02720590834fc180418421de1034f41aae3a020c49079c871220d4f09810eb080d820d47004b0eb04097e11820c2102108360400821e8101f08008404be0b408327c193c11810303846086ec416a20302834fc152c3801069b82c881a5e03560b408349c1ce436720b39069441a3e0672063a82f5c74e41a7205ea8345c3e44168106878300823040d420a710f40827041d821c8105a0874e41a7200f28027c2304394204a1002741a0e09421f40833fc2c840ce5067b818f82d020cef01610660419ce0682020304cc4139e0c0203e1018d836043d6204e68337c0a443921066b86c08199e0d4209c08331c23041842042106c08010407c200210408816440822065f876c87d020cb70641029c4195e11c20653849c80d820c8f0ce903234193e3d0203e101a0806441021064784388191a0c9704c900874191e3bb2064384608134405c206d106c0810041b4204a10e70804441682063f81a0820440b220f910109418ee11821de1025081a640c6f01390fa04187e1ad21d09030f878e20c670b01071c815fc0a02062f831c813240b1d062b8320828e20c4f08c1011c870e40a220ae106c08100409421ce10fa08188e18720b40830fc10e40c370811041c8185e17c206138320800e20c1f0b010fec83f640fb1060b87d880d02011f1bd903e48023a0c0f0d8105ec4180e18e2028101ec4013e009e1f408047c023c39c20401017087762009f0f0100274004e16020481044082b64002505ff8070817ee378208d90240832040bef0b8102f9c1b040bdf0dd90194417ae0c0208c1027887d040942002106c080104101204210e0081c640bb209d882f3c230403b21c7107e880a4c3db21ce102db810041fd205e385708790204f71ce102eb810041db2027a82efc2144088105bb870080f841822011106c0810041b4205ba82dbc38043d021ce10450836040802004101108308415c20aa102db4176e3d520cc082ebc23043d021ce106c08100409420c1100d387d020ba71ce1020082b84008505cf80d7827020b970aa1036c4171e15b202d90750416ae0b5605910408873643c2205c38220816fe19420d8102888010a0b770221061081f84122205b78100806bc0b670f610730827020b5f0cd902c8416ae07c2011106c08368419420911022b40f8e1a2203e282d3c6f04026e05a385c083204090204d9046c80b0406c2059f8fb48162401d1059b846c80d820b2f0fa10e44803643eb1058782c382c020b270f5903ac86d6209af1bc100c080c0413020b8106848218409c20881026b81e020b1f088100b38043a0b170b01014482204090202c105ac80d643ab21c8882c3c1c241ab2055882c1c33841882095904c0804843ac2086100ac80d8405820b610f2c415fe3782030105c081384097e010e82bdc131c113104af8300823041cb20711032c8720209bf0b010de08762409be04af0280415de036603aa8257c124c095e0d0904c083104097d0143866482c8409660919020d82a0414b201428259c38040ad60ec1052c80d043d0204b30e704126e1a120c8106c48260417020589062c81b040312049a82b9c38040c22041b02b583b041382071902b78360409a20921078c80804081e025901a8811640c821c990f8c415be1c02060101108308407af03d70100415ae1c0206a103f0812ce1b020401011080b84096501978700808841942020101d582884039e019704e04159e199205638590800220abf06a103f082a841b020401002083284094202e1045080f3c0ab703ab054080fdc16820557849081e641f32044082a9c71643e81054f8644817240912098105c08222418b206c105e48126a0a970351022c822620a8f0611042c4150e3fc20218829fc0804003209c0829dc3324001105378610820041b02040102688208407560a808207c3804040200030207808820a671c2101e7414be0d42005906c08368409421f5101e78720204b7025b05a0414ae3f321c808293c3e64168105238110830043f020d8102008010409a2) (ReplayFast.packedGroup 6 0x1bc101c0821ba11470b010de0833841126089f828082b6407021dc1044dc3e04050a032901b08225e16c203888443c3624110e0589018c80624395108938de08338411020481031c8770411b204d90447c0d8411171f6101944221e1f420d0906c4826040b120c5900c4833043a321ca882efc128438420d81020087a04104205df05a04220e1f4201810ecc826040b12068906cc8125c3951087f86bc8381410cd087b85a0805ce02e61ce0843bc1584106e03190e54421ce390a07008437c14040342086b831c8770210cf08c1022080d6c19420f91033d4218e190a0459026140d6e0882048501ad82e4210bf1bc100c080c0413020b81068481384110204810442806843b81085b8ff4802120fdf07ef044c420fe1c0206010fe8872e4107d021381d48084c10060851032882d043d021ce106c0810043bc20fe1041d4200e08820ca106c080a4404a10213818182c443e0a1fa101098110419420b9106c08190405221c99040187c62042708c1055c83c143bc21c9906c08190405220bd90f4080e840df6034105a08302400a202130edc40c0e060602ff02c84215e0f6605908429c08140f7f07bf0460420fe10460b410f40836043bc20ca1025081104107e084f855c83c121097070500824211e0f7203608421c0e040a01083f870282304160a1f40841dc200c113101138e6c8206416220305041b8044c0581083787d0835840ac208338660820be39521d0504b0420ae1982082784c08316209ef0011036c4208e104603410f4083604194204f68411c30e410461c2102008208409ed082381cd823020fff07ff040fc11041942082106c0810043d021c2103edc1f6c068102f3868280ea4157202f283ffc1ffc100a0156840dc2ae40ba1081780308141412c2088100c4816241b11081381c0806840c661dc08407c24140209080b800887812100f0113019441ffe11820fb100cc82d043d020d810ef0812840ffe1f408401c70240df507ff8e2c83814157206048181c23040c86030303dfc091c140a07be8181c230404d6030302788064410220be106088190408020f51001c873843b720b410da883e643bb101ab80d581abe048e07b3035741fee1bb201e080d5c12c404d60fb101a08738408020c110102816420f970e01030081f2c04c21c610e02871c40122065900d5812c40ff603410520873840c8204010118830441182026b040883ac4180907fb8460809ac032207f783d982042035701ab01a087a0439c20d81020087604182208c10123816441f22040504a0406ae370204410650836043d020b41032781bda048f024700d541fce38421f4081e9c38040f86074305a0879041ec21e810dc48360404020ca100a0811020f970e01046081f2c1c420621074087a0439c20d8102008088415c21e4107b086e2407a505b78700806bc0b6e0bd1076041fbe08b21c0083f5c128438420d810200814443d020821022f41f9e3c2201308299c088418020d81020087a040a66034083f1c70841082077683efc144415c207c306c081004194204a10e7081dda0fb70b41046081f5e1f6206fe83a1c08840e860c0083d1c13dc1d0107cb83e581e8c0fae03cf01a08055c3d02080500db41f5e09421c2106c0810040a22082107b081f4e100a044083d1c1e8c079e04a106c0814440cc21e4081d3c0504074d07cb83e581f4a0f6f074106e887a443c8207b703e141f4e1f621b81022081f4c1942082103a1c360408021e810e1081d0a0fa708c103e7c11041042039f8200870840dfd07cb846081f2c00a21be907b080e7c0a2107cb83e181f1e100a0f6083e1c144415c20d8102008128439c2074381e782d0204d7026b03a141efe088206f7033d83282035708c10fa08193c1b020ca100fd81104102201ab003b4091e09421c2106c0810043d0203e104108091c068107b784608144412220d8106d08128402221f4107c8800120f770199061c8104a067f1ff90e004104e02961f40802dc38043c82005b05e88104c1941005b8700879041ec2005b05e8811041d821be9055080cfc168105bb82dd81eec1b020c2100d781eda0f7705110f408193c00b6074283dbc2304194207b70f2082b841222040106d08738402220b4102c8820441f22085100fd41ede1c02030705e8811041d8207e105508100400820ae1045083d8437d20b4082ddc23040b7605b7040880d04168201910f4881bda0f6703e1060881ebe1b02040106508128439c2077a83d5c0664168107a78dc081e8e0cc2033280a5c128438420d81020087a041042014a83cfc2c041f420ce102808183c3fb20fd907fc86ce412720a7883cdc7a240f2507978f4481a4c0f270793019441a4e37820fa10f4481fe437f20657053c81a4a0f271f790f3041e3e0e720bf901fc82ca20f170b0107d087a240a020cc1079c877e40f161e5906fc817e20f1709f900fc87be41df10783858083e840df20931070881e0c0f0f0e31057c80be439f10783867c833820eff0441002882d020ef70b4103bbc2304187201990fa0801dc08810773855c811020edf1bc1003387704188209810430837640f01004b81c080e220ec71bc1034481d8c0095076b87d0833841742096100b0813e411f200f88033c2c0406020c8102408220415b2006683b3c11841d8107638de08158403120b8102c481b041b1202c1026c812020ebf0e010158804ea0eb7060b0fa041d5e01f2096083a9c2c040e120ee10fbc83de20e9f1bc103bc86de413020121062086d2402e21dc102cdc166c0901003f801f822020e971bc105bc80de41102078103a3c044c1901013b84248068c38720f410570804ec0e8d01a3811c8068a0c4f06010460870e40a220d8106108390409421c010fa0875e41af2057880d1c068c0c4d074783058189a034701a30e1c41d0e0dee0b40839fc38040c020af104cc809841f71073b84bc805e43cf20e79033c821c4087206590395820420e6f01f3022041cce14f202790e3c81a4a0e5f012100e841cae07c20c110393c360408020ca10e7081c8e0682)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa81029b80b84380201af0200873240fc209c082dfc16fc088204570095813ba13270fa10660822940ba6098b006d80784083e0aa90fa481aa41302012105c083104034a1b4900178263e090208a7007c4262e1602068900c4826040b12018100d2836240a02048101c08020401f105d3858083e841f8208370419822ac12c20b81024081404179206a901c087a94111201db00f083a9409120dc503d083da4068205d307924261e098e06a484c1c0c6439520ef9034482604154907a787d083f0411020d090da4802241b1209810090822240b120c5905d480a943e92048900c481e9c39d20a3107928221c12de0cc10f9280584394907a7858281e9a090f0fa10443825bc090d07a7867081e9c3e1209610103c009411c507a7858083e841c6207a70443825bc19821f2500b08729417420f6901038329412ff0af90252425be114a1d1905d04081e1f4202f9073480784114a00a506608258e3e4a0f6883d3c3f041e4a07a701058238a04e7072500f04254e1e9203bf8fc480efc12010933849d822041a121b4906408260402420b8100c086c940b0a098503b48316417521e21059287d2411c206c1049980d8204070b2101a08080c0011032f859080d04065e0c048499c3804126601c38db882dc4064a0d710e928191c1e21093387e0824cc038601c50f6281f041d8a0ce90438833841f820953069282c14124e030701398258c0a4a1f0904928049415921e110dc087094040d0273871880f1404e5096386708789412021f090fc44259e19c20e2503124070e12261ce906748380403860f710e58878641c32061902388289412cd01c384608070c0d8a04c1069081f44102203e106088360408020c2103f08258a038701c304b74117e08be034080e1c180411820e5902188089409920e310395820443b8a01c300f08751415921c250612825ee0cfe02c884b7c180412de09778e3883f44052609738f40822841b020041061082a84380201af0213425be09920e3101e282c14124e03070139c3f04370203410520819040f6602310f04820440c121e110704424ce1c020b01067083f04162207110f8886c44084a009104488244c39d21fc9045f823ec09920e310194824cc078a082505b080e24160a0025010581404070207bb0dc087f141f8a0b4103a1808040f8a0a410de2812a40c820bc501394259e09920601071880f14160a025f0e00825ac1b8a01e10ee282044035e096684b5c0d0414c2032f81978290212cf0c11020081f8411e5096382648257e1c6203c503fbc06bc1d8101c387d0877140872079100f080d141b8a05c501a08076c3d020cc106c0827140385028784608328409421cf101438110212a70fc100e287b140f820ec50fe48253c182204010e7080d0437020b0504934253e1022059103c88082a129703e106088360408020c2103d8806bc3901093b86b487424110a093a813bc0a0404ee05b904dc86f820c3f060b0493424ee1c02093b030f8252c129e095303fb83dc402320c7904adc10e412af081100c78242212a708c1036282b141d3202c5040882f84182206410200800e41bc21ce10edc82424398a0cc50262823140681094f8f6c810e410220c110200873843f92029284a5c03143e8a0a0103fb4187e1c021b7107a28187c0e8907f784388185c0fee0ce9042bc082c10ad07f786748251c0f2207f684a3c6d143c2207f6830bc180411820e5905a280d143a8a0439030b4250e0f960f590dac809ec00dd093b858881c443e221b1107888024411220d4502a28251419d2093a849bc04c4028a1e4506d08391212770e010300824ec0c8a1b810522824dc0a6603410f40829041b020641061087604048a0de10f188700437c20909009880ee4388a0c450222821140f7600450fc280802126f1b81047180d04050209370375424fe0c820570849dc082c11c6028107d881bac068209378029815c211c70601046081eec16821e8106c08308409421cf10e008238c3e8109338460823840d820361019482c140672030503dd824be168203cb0495c0dac3d0107bb83dd82302120f05a704834249e04d607be8491c33840b36059f0f8482582123f035902404246e09920328802dc06bc00b509178580802043fb20d850f2c4244e19020b81032541cbe16021bc107d08338411020481031c83e040a02078100878020410c20b8104c087ca40ac208370620809e41f0a1ca903c281cbc0d0a1e588487c6f0411c200e905c08162419021f69001f4240e1216013705c08240a12171bc1014286e140b1d09078de0833843b820763062082584130208610f8481e0212070ce102b0833e412c108ff870082d040e861ce10100810041e32016e847dc18040cf20b2101fb80d0419921e8106c08308411ef1c0100d7823ce399206d882cfc6f0411de0b8106408120411b204d901b08167c065108ef8de0823840d820361007080ca20b371bc102b080624170205890470836240b3508e385c28238a11d71bc10344815840312098105c08162403020c4103b481b041b120881024083e0411cf08a702114238e070a1c508375c76140dd5072f858082204090208a703978237c1fb20d84846fc2c043fb2035881e5c2d0438a203cb0f404236e03020c4100098770211af0b01046b86f02041705df01054235e034203810ee08310409c2098105c0834240602049302804234e378204810684826041882058504c287704095208b900c24233e13020121043087a140845086b8440821ac090108cb8009874243b81086b8de0821ac005d08c7874287b8211871c01022c8006a04cf04810133817e2041708670105422fe0f960310845dc33840d0a01be8105c214c041508b7807380b0210cf08510328821ea0417020b0433422ce1c021e41054282a02115f08810453812020e5f0b010de08770406b206390f6881cbc0a01083387d0834241b12098102c483164031208328455c3e8403021d9904c0816240d120d990419421ae3612086a8105c230410fe09050fa0811041f62020b06504229e1602) (ReplayFast.packedGroup 6 0xbe5022b83d9213cf1ee9022b86d12139f09cf0de04278e058a041504f24277e068a041506724012e16021e890f3083054022a09810444806040ed21e1502808012c065109db80c08233c03a109d7870a810543db109d3859083804068205330e70808040802091901af4273e0302030104c082e041a120615050a8085411021c1505bc8100a13970981060a87982040f031901034271e1c020201039780e5c018a1f450220426ee04320c79020a870620e5f0e01010082ee4150109af854c807a4082a06e483d3c180411821c0105a281864044a1d45002d87ce21267093303d3833a4135d062f831781cba135f09af031c822041a121b490640836241302012105c0816240ed20c5905d487d24102a06c100c4826ec122509c38f4487982137f0e01030080984380a032f0df2426ee1f42099f8264826dc133e0cc084dbc229401b601e084cfc22ec134a088701d1406fe1f420d190e54800540bf109af8397873a4123e0993047382714105e1d6904d78096e3a4a025a84d7c38040c0208c104d7809c404c21c610d9887f9438e20d2100df83f94063208eb0e548052c0a26002504d281b6417ca1c09058281eec05561f4080dfc2c0437820ce100df80e0403ca05010095806040fca09810684829940ef20689044080194020e0b7902f087e9437ca07a504cf406fe17ca08eb0083808e402760ca50f74426be118209af01f281b143d320ac5074c813040fa2060100df87794063208eb0e5483464134a012b04f280bdc018a1fc504d98360418420e410e00837940bc909b383508134415020bb9000183704084d01bf8580806fc13ca038102808060410be09810162834243ac2088101b0835a406721f190ef083604109207650484406fe047201050720836040a220f6084d7c26bc005e01e505c0816a4037d09af8460804ac160a09af00ec83f44088f02930115c7a0439c20d8102008308405c2050f80d7824841e32050e84d7c38040c0209af0f72800c439720ee50060820fc3f421bb9011582a64063208eb0e5481eec0296002504d2801ec0dca03c78e2c80aae15ca03ca8115c08ac11d601068115c7714194a083900f480b9417d200410e7282422135f06010460826bc1cb20c3105a2810c40c321d45011580bdc19ca1fc5002d80aac09ca03190475872a405b60025038340aae11d60107011c8771407b20039015583d8204570b010de0833840702050100c0826041a120a6503bc81a2411020065008382de40bc21fa501648267e374a067e84d7c3804160209af07b880ac40232099f04d280e040a02018104418217c13020219063c834240d121c3904408041c1aa20d690ee28269e0c820de104844267e133e088106b482214134d0107808383e8207a7050101948039c030109af858086f0419c209af0fe28140405ee0181042f82694130208830684829940ef2068904408019412c20d6905bc877140bc21fa501e983d6411ca00e50dd281e94164208e3010582914126d03d383dd80f4a135f0b010de083384135e09a501c0814040302085f0441826041a120a6503bc81a241102006504b082de40bc21fa5011580f1c00b608c101e982a041872044681e3c6d14078e09788115c239400b60e01058086f0419c209a501c0872a412c20501018c81784030208e504c080e7c1a120a6503bc808041102006505bc87e9401ca07bb0fb281e941642022a8095c742411020d090da48260402421b250f10824041e921f8884d7c26bc133e08810e8483d9400b6012b0dac80c6411d602078103872a2135f08c100a587d041af208e2817bc2c040a0202f701ac426ae18721c5084d3c38041ee202b1008c831e438320627010c80c6411d61ca905d0800943b8a010504848390413470d8103b24189e11821c390313814440f861b6501b54267e1a120c8104c082e040ed201bf8360806fa00b70e010ddc82ee4008d012b87008148c0a6e0a810100804ac00b5082f8580812041a120c8106c4826041702058900c081614130a07690360806240a0204c9019480e2400a709a50029825840ba70ca502544014e134a0b6503e24096e1c0208c10db882dc41e8a1d7101b280c941ae207ef0eb48120419020b81047080d84160a03390eec8134405c20d8102008778409421ce1012d81a620fdf06010eec813441b020c210ef081fba11cf0fa10660831640cca0d6106cc813241302012105c0816241a1208610f42813843b3208810473812020bcf1b9902f380a62123f0fa102328264c114a04c904c7823ac12c1098f84c58036c03c2041f055487d240d520981009082e04188201a50da4821ac131e088084c9c1a1419c1072f858086f041f420ce103a58243c09ae036102808244c110204810e8483e041fb2008101c08043c0f020b810430823243aca0d6106b28260402420565013c83e1436f2072f04cdc1194106e0865007c41cbe1f420ce106608042c00ca05e10fd281a1414f2091704b281cba0f4f0b010de083f04038a1ec500b2879941cca07c10762833a40f4e03610eb08238413020b8100c08316419020881031c874241f020885028083494024a1fc503e4833840d0a099b04c941e9e16021bc107e081e9c1ad206390e8483e04110a0b79069280494123e0c590332835841b320981009082e040b120d09053281de40d12026500ac8719409c20c650ecc812040a0208a70fe283f640102094507d08338400a6046502e982194105d05d3807c822940ba5005386708014c10ca00f904cdc271408ad00538670825843b8a068502f083f0400ca1fa507d2829e40f4a1ba5048b80514174a0039002982d02123f0ce104a281a14132609c5048f8266a0b7f02670f2c4266e16020fa107e08266c063200d90792816fc1d4a099700e880e94024208890ed287a141b4a04a902d2822a213370b010e5481a241302018104cbc265c0a01091f858083464134a099702808060403a209810090834243da2091e84cbc7f1408ad08f7830081f84100208f681cfc23041802039f03a14115e1c0206010291808041772)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98f05b28095438aa0cc10694836143cb20267079c8315403c20455056441e2e0f06085501a181e2c1f2a05c500f08015439f1034380ed87e540b89093787ca87e2214171e8903ca879820e970fc1048a83f14131e089505e2822140a4a0d95071886e543b2a0d8102008128439c208c10fa0833a40b4a074b0e748188a13ff0b010de083f040702050100c080c0410be098105c082c141a120c89043082e541552088106b4874241f0209ff00e287b1402ca1e65073281f041d8a042500928282c1a4909ef84608177c392a03e1060883604080204a104f7873843e821b6505a04282e19d20a0a80bbc3e841f82039500ed833041d2a09c5020f805dc1b8a0fa50dd281e94126e01450220806cc17b10a0b83e48282c37021bb9052280d040fce034305204282e11c605df8460804e40bbe1f4084ffc3e841f820329008780c143ab21ce904ff8245414060cc1074a827140d660ce906e280d043d020a410e70836040c820401061087604194204a1001c80b843b2a0c1106ca816540dfe0a0f05098282c132a1c7107e88143a142708c1036287a6439290a0f8300823041cb20b450ea2810e43b710a0b8700823043e820a0b05b883d140d1d0a0b822087844140f01390e4a41bfe1c0208c10158872c40c320471051281bfc03290a0387d08076c1ed21d0503d081aca13ff09f30025827ec13fe089103e7c31e41a22021884ffc27fc1e2207ce84ffc13bc0f9f0ce903e7413be0e8a0d110f4a427ee3e2202c50688877920097071101a28344409c907cf83e783a540d660dc501a087a0414821ce106c081904080209ef001c80b840096017704fd813bc1eb208e5007287844041207a500a2413be1a2204ef0da2427ee09de0d4484fbc29140fcd07cf854a81f3a13e71b11014c834443db107cf8460827bc1b021e8105a0806640f9d09ef84608328409421cf1022087d0400a21c510143821fa00a70695020140f6e1f420ce101ed8219419820a950029400de16021d61001b8238200a70b0106708014c09020d090640826041702018102c28261411c206c1028080d841e2a0b6100c28225409520fc504f582824065109eb87e08121e038a1ec500b2879941cca07c10762824941e4a01c7814a8071a00a70b010de083f040702050100c08217c1302005306848758410c21d59044080d843a120f81078a80ca4124a01c50f62839940f820ec50212804941a4a0295021c83504128a07b305a0872543d02020500db40f6e16021bc107e08325407b6005305b2812540a02018104c08342410c20881024083e043ab203290212804941a220f248029c2c0419c2098f04c0834243ac2048101b080e0416c20207028040f6e16020ce104428217c1102050106848320407020b6504c082e04130a08e1008d8225211cf0ce107e08239c038a1ec500b2879941cca07c10762833a407b6005302438279c0066068504f54081e03a203a5042f8048411121da506d28102a13d70fa104c5872a412c21d0504f58330200670b010344806241302058900c083624006509eb8de083e8419c20fc10083872a4194a05e107a480364131e09810684829940ef20881003282de4128a1fa500a183e92131f0b0100c081614130a0501025480e040f89098b87d0826941316098f06604279e18b20d6106cc82604170205890684813843b3208ae8243c2c041f820ea504c982c14090e09c504f381a240312098102c4806041b120501044087f143a120d2504a28115a13cf0fc1008383294024a0415079280c643952002504a28238a090f0b010de083e8419c20fc102438263c19820c590332836641302012102c48342414ca07790e3287664110204810280835a43a120b790fe2802041a4a00f904b0877140bc200650fd283e94374a07a500a28274e17b2003906c08190404420a3903974263e114a098f04b04121e16020fa107e081a2403520bc904c582604024208890419822ac18b21f490244822040902050106608076c110a1ea504528049403c2041503d083da41e490053858086f041f820f8101bc822041a121b490640836241302012105c0816240302058504c283164034a1b790470806240a0203610fe28014c090e0ea48029c3e8419c20fc101c087c241c4a005305d08330412de1ea9079287e94146209d307d240f6e19c20095031c822041a121b4906c48260402420589062c87c54175201890415838c43e120fa105d08041c07b60cc08415c3f04078a082507d281f241642034101fb87a041b02056f06304121e19c20fc102438267e10ca0f15044382494038e0f248243c33841f8205250f848049412c20107020a803e4090e0f2481edc7aa407b508e787d0818bc39d208e7031c822041a121b490640836241302012105c0816240ed20c5905d487d24102a06c100c48267a11cf091f04c982c1409920ce9047341fde0e2a1b15058a836040c820c210e9881fda105f0fa10240820bc10560d08812dc3d94082a1b448473c239c1c020601046083384138a082f012d823ac3ad201070652817841e9209cf04f380ac402321e19070c8186408e20a2504dd8706406321ca900128276c1b021e8105a0830e43e8203a1001081904008203150210827aa13b7060106108390413d71c0106f28745213cf09e704f54273e160209a501c0872a40a02031904e78012a13d70b0103008230413d61e99074c813041a4207d100628276c0a021fc504d98360418421de104cbc7004078f04590f8c427ae0c0209eb006083f44135e06e5018c872a40f76014b001280f1c00f509eb858081804118209eb04cb830c4168a0d150ea281394063209db0e5481404004a1fc5002d87c64030602da84cbc265c040d09eb8580871c405261f450f40873841b02040104ed8088405c205010fe281cba040f0e01030082304040e02610e3083f9417ca031900a58144c39521f41036c81eec15ca00250e0480f2a040f020700254265e1602051504e783f940532099704724279e1602091500258273c0a021fc501c0826bc13ae09df04f18279c082a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8904c080484170205890d928788411c2018904a980d8203b7072f0490800d415021bb90220424ce0f720932847bc38040c021c050df287f541642006283c5c6e540f5e1d9483c7c1e3c160105bf8708820ae12920ba08497c1cac129d09ff87e8806ac1621058f870086dc4011d01778dea86d6419ca09e5037281f2a11cf1e8907ea87982126709330473805dc0b1e09fe82c9c164c17aa1b59068887ee20b2705930188810540a89059383ea8164a0b1f058f03c1819dc126e092f041586f5438320ce504f2816fa125f07110f8883c44112205bf84a287f24378205bf07c08220419020b810470824ba0b7f0ce102df80d843ac200e904c0816240ed21f69019481a140711082b83ac81d14068a0c79016287f24128a082a822bc1ecc3929082b8582827ba125f036102dfc0ce40b7d09ef84608238c39b20ed902094163e110a058f0440416fe0b1e08810240818e43a12088503c1819dc0b7e02f70fe2827bc126f00910f7481d6417c909ef84f782f54160a014f84608238c1af209050209427be160a09ef066c8238a0fcf1ca50e4482524094909ef8fdc83d94087209ef025883804148a1b81028b80d0404020a410422819043c6207e682dfc00bc170205a902df4163e1a120c8104c082e040ed205bf8360822ea0cef1b11070a81d643db107838588807a40eb206e481e9c0b4c0c66075901ea80e8c3ba906338e8880e8c0cf102d386ea83ba407470541006f80e8a13ff0fc100e287b1402ca1e65073281f041d8a04250752821c43f920cd905828238a02ef0fc102948279c02ee038100f28264c006e0361019c827fc038a1ec500b2879941cca07c107628109419d208710169427fe13fe0639044086d241902012105c082ea4164a06c104898132416020e31019482be40aaa05d50498818ca13ff03db04ff8132407a502d385828230411c6013901028104a006f08e1001b82e040c720c81044040e8e035e03a284c9c3054102a098105c08060418820c8104538220207470b21066480e8a0c670633028a8264c3d1209ff0264818e411020d090da48320401120981009082e0411121b2505d4805a41daa1f4903608122412020e3101948209405a61d590501819a41d2a01e08047c2dc4011d005f802f82752074703f7036c4244e122604c901d1405de3d120481068486d241902008904c0804841702088900c08795403aa1b6902b2809e4364a050907c281614130a07690e3c8069417521ed50f1080a94164a0ed50fa482384102a06c1024480d84067201770489873a40f06099304ff813240c720e3100548798416020fa104ff813240daa06390594838c415f208250784829e40cee07c5050183da409520cc102e2800540f0a0f9506c283ce40b7d067787d087a24092a0cc10694819dc3cb20b6902fc83ce418aa0ac8833bc789415aa0d8483c1c2c041f420ce10f448009410ca0b05026480ca4060a0155016a81e0c0c720e31005482be43cc20f690501819da0f070b01028081e0c122a058e83c1c23040f06004b04f9827ec029e1d09049b83a5403c20dc50674824bc068207030f40424de1f42046506aa878940686029506a0824be125e08c081a1c3ba439aa0d110e884053e1f420e3105058053c08ca0d550f128335409aa01f880a7c3e843d120cc1006a8240411aa1e010f3083a541cd201e083c1c22140f050177858083e841f8201c50f62805943cca0e6503e083b14084a0177079283444024a088500a7814941c62034306608271401aa0901049b833a41a4a082b028087f14072204568415c02541055014f87e08053c038f0f1500e382492029f09ff02928025410560e3080bbc245402ee014f01ed827fa029f0ce1004a818e4029e074b844a82d840b49068f80d781b62029f0e0107d08230419c20fc1024a83304152a014f0051c7d541e2a0b61049280614052a04a905e283654372a095506c08010404420c2102508089c0d220201005187d04040a0f550e4a831c410c5014f82d2806140952052501a1405de19c20fc1001282194160a0177031c8053c0952068f024a8355410e208e30f1280a541249068f82d286d5210571fc904154053e1f42052501a181d541982049500a741c3e1a12048080bbc2c041f421e8900bb812041a121b490640802241302012105c0822240302058504c281da4164a08150244814041f8a05a50daa812a4110a052501a18330402c20f690e5282d5406a90177858086f041f420fc101c0807943aaa050100c08074410be09810090804941a120615064482e5438ca088106aa835a43a120f810232805841a4a0f69021c805dc0949058f82648163c07a604810da481c3c0d1d03d3858080e040aaa03d28347c2c041f420d090da480224122609810090822240a2a01810152812240a020fc5050183304094a014f80b083da20b1f0fc105e2822141b2a088102c78765412aa1b490640873a408020041009082e040d220ba9059281b041c62032901e280554029e06f90ee28725213ff0b0107e0827fc09020d090da48320401120981009082e04111201810f2a8159404f21b25028483e141caa098503b482a9438f20ba90f1080a940caa0b250fa4820540d82048904c481404160a068f03a5813240f160329048a83f14060a098f05e2822141b2a0e310dca87654078a0d81020087604094208f683a5c3f043d8a0ec503a58109211ef08c10489873a40dfe014f03a5813041a4207d1047b4053e162207110048823de3f9208f68347c23041f820e210310807141226078b0e74824541f8a0a5504c787384178a04010eca836520e970e0107e081d2c16e20f450192839940f16091507e28263c178a0d950dca836040d1d074b87d083f040e9607c102648244c0f161ce9048a83f141406098f066082f14138a1fc906ca86e54029e1d9483a5c3e841f82074b03c583c941a22012504428149406860cc105b2816941129078b87d087a2409920913019481e2c1c62088504c782d94198201db0029879820f170b010de083e843d120b790505829e40f16) (ReplayFast.packedGroup 6 0x8d4839dc3384086a091f0167c1e3c059e032880d1c23043f920a33051d8068c016a093904a380a9c12ce0a23032c81cec12a71bf10101879e214471b11031940a9e19c204230fb08201a08471bc10ee08310412b209810090821843d0a04228403c6f0409b20807003341cee3782073b0ee08310412b209810090821843d0a0423016980f4c123e05f7819480e243eaa024702eb81eaa08470ce10342837640845073b8de0813640e7605f7003341cee05a603d30f9a82c140e7501a38de0833840e9e01a301b080a9c3ac2017104708260402420b81062081594364a0ab5015a87b543b82086b059a8167c146e0901058287c24196a0a2304b380cbc128e095280d1c6f0411b21dc1062082564136a0981009082224036a1eb50532825c410c201590f4283ad4166a089701948288c128e0dd904b38068a128f06010460839640862071101648196404050897844b8338203470ce1065a87c2414460685058280cbc3cb206b500d14259e0c021fe50e38802443dd21fd505f2824dc0cb20d41013d82d02147f1bc106708342436920c8104c08048417020c4102b2809e4364a058504c28316438f201a5055a80ad43daa1b790f1082c9411c206c10ee0872d4068e1fc9051f80d840b3e1b35065a83894166a0967051d8251c14870091032c826fa147f0435048f80ca4060a0693049c823dc128e0a3b8788819640b1d034780d0822e406520dd90670812a411a6091f0daa80d840d0a049502fdc1cd41aa90947850887f24111e0ce1059a828cc128e059f065a8389412ce05fb0197c2304096a1b110f3c819641992032e84a3c02d4086a094701a3428de1bb2059e8519c22440cb2005e81a3c1804118205fb0513c38840c4208b507408037c0a8208a10e00806bc0082046102e54223e19c21b3503498223a0bf705fb005a810d4128e0a27048f80ca40d26093903194289e0cb20a27048f80ca40d260b05049c87cd4068d091f8fb083382139f08c102a9c7d040942014b06c087a040f550a2787d083384160a0cf90fb080ca404220305079a83304138a0a2704608052c0aa50a2784608052c3e82013903dd80f2a128f06010460810c40e22065901018195c0591020386648080a0bf71bc1067080d840b3e0b05019c81cd401c205fb0d9a87c241c4a0901059a8259c128e03450388833940cb205c383ac8244a128f01a3031980f4c3f12065904a34259e16020967019a83c241ef1094783008249c04be09470e008253c0172094a8489c1cac0b5d01a385118254e12a606328511c259c0b0f058707bc4254e0cb2095302c380404068f03d3016981cee124e073b01838251c0c62034684a9c3de41dc209670f7080f4c11aa0a950493424ce0c021bc10460874d41a6a09330da083d040cb20f21029a824d414b2087104a98288c12ff0b11038887c44362200910fa08128400420d81002081a840842097e8451c6f04050a1b85009a8228a1447090b04b18226c11760a2300d18244c0b860a2706908273c3bc905c38eb88273c3d2909138f0c8273c04310a27830086f041f4208c105138239409ca0fe50fa0812843842002106c081004008204d105ec83004104204210e008244c3b8a05c30440818e4110a028507ac8247c067f0645019f4244e37820fa1051586d64006e091306b4818e4050a0145048f828be3772033f86608271408810a2b8700837941456033f010081bc41501033f8f1a80cfa14570e0100a282ee43af20201019fc7e14067d0a2787008180411820fc104e7803ee04c21c610e0287f941c6a1f41025080e8438420d810320810040b020635051a8208401f609410658808e4046900fb80cc870d401f6044080d1c380410621ee503e8801ec3f4204a10e108360408020bd904108068a14471d09044083d240b8501a38de083e840db606e70ee282b44088209c506608170c1102063901428247a0b871b4906c4804840b121f4900c48170a139f09cf00d18287e11020c81050dc2e04142f081504734099e3b720bd9001c836040c8202210650828e403b505c387d08041c198200db03594068e0c021bc107d0823041ad206390e8482214050a091f066082714105e01a30021c2d14064a06190ea280d1419ca09df0021819140b8500438edc800e40c820d5100214068e11820ce1041787d0409421c2106c08100409a20bd906008208404b609bb0ee28041c0d0a08ea812dc78e414020f650da28096c08820be900d1426ee1c0201450db8826ec03b5082f846081b14158a0e99006280b1413c61db901728010439ca084904844273e37820fa10670800dc1226063907c082214050a091f001983304020e05e103428273c105d033f8300823043e8203a100108190400820c35021080cfa12270881068486d2419020d8904c0804841702058900c082ea43e9208150360806240f720361026482c0419c2032905b0826dc122608430417422ee0c0208c107108188403b21c7107e883a043d0208a106c0801041842098b8550825fe084e1c008451c22043692012105d48189e0f720e30844dc6f0419c20c5903328279c1302012106848758410c21e85044d8220213770e0107b880ac40c3209bb03138706212c7051504b1831640cca0d6106cc8260402420b8102c4834243ac208610f42813843b32088104518120212c70963068486d241902008906c48221c1302012105c0822240b12076905d480a9411c206c10244806240f72036104bf818e437820ce107c080a14065208f904c5822ea12c71bc107d0822040902063907c082214050a091f0317c33040632062f04c0818541912068902528258c3951062f85808338403020c4103b48229c0a021fd90f52818bc0652038905c4823e41305062f846481b0402420b81015281724094a0f688485c242c0c5d095387e0807143d8a01650f32839940f820ec5021280f3c09421c2106c08100409a20c0104108254c00a701db0692425fe16020fa10670810d412de0cc1008387c9406320ca50f8483da412fe0e3084a9c7424106a0881068486d241902))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9057883ee414b6059f052fc32d40c120a85053a809d214b708c1047282c141bb202090fa080ca401d61f01076c80c14079501938ef281f5413c905c3814c81f541c29006b803582c02088f02fb0674818fc088e022502e14111e088e07cb87e881f2c053104478223827fe13fe092f0472418fe1c0208c107b880ac40c320471010c870e40f8605110570824441b02040106d08128439c20111031f4170e1faa0b010de08170c12271dc106208138413020b81068480c04110204810ea0814040702091306724170e3d12006705c0820543cc20136852bc225c06c109ff84ff81f2a1497069301944111e378205050440834241902098105c083104102a01370ee08167c0fdf1f7904e14167e3e6a059e817dc230407ca06c50f4c834840fa21de5000280f8402220d8106d0808840da209110700833a40d2f08b304908080436320f608209c23040356041301a3c1b143d321de50162827ec000a011106d0824440c3f08490f204104e1c02041304a1c6dc416e2032506b8813bc0c8d041386748104a0cbf098102fd4104e1c0208c100f18104c02ef059300bb83dc405620471010c831e438321c39013d814441222034106c083684094201110408816440322065e80bbc05dc0f960f59014c809ec1286061e8341c3ec4124d0413870082c04378205fb04c0834241102048106b48068407021dc1027082e0406020501004a804040826095b87b88046404320c7905008344412b50413870082304111609f30209834443dd21b45058281ecc0f76039f05a0808043d021b8906c08328413a204a102c587d040882013903c887252082708e507ac810e40f661c95009c8081411820b0502094222e0f9608e5014c824ba0bf705fb0de04078e378206190112813940096034500f18222c09020d0904c0817ee18821c7502fd8770211170b010de08068407021dc106208138413020b81068480c041102050106b4804040c2d01e380bb81cac109205910e6c8078a0bf70b0107d0806841172048104698342413020c7502c282614034a04a90daa87c940bf60255023a417ee1d4200cf02fd406ae1c020601041887b9401820fd103e882a6403d20d110674806aa147f0e01030082454147e08310f7287f44397200c107e881f441622065904a28222c03d21fc903d986f040ca606830240834241902098105c0831040b0a098500d2823840d8203470ee041a0e16021bc104608068407021dc106208138413020b81068480c04110205010582804040f761fa105a0810e43d021c9506c0804e40d050653837281e0c0b5d088b858086f04178a1fc903c58222c1702030106408019c110204810ee08750418820959028082604024203810eb0821843d0a08f3043a8245c0ca6073a8445c6f0419c204e1063281ca40d821b290ee0828dc086a08f3043a81a4c111508f387e0835040a821c8505a087a041b021ca10ef0821cc3e320651066c804e41b2a0246851fc2304147e073381f28028409820d210f8881964128a1fc90507c284c07c20c1100888360408020da10110830840fc206d100d78142a02bf06cf04214142e1c020921078c8142a147f0b010de0828fc026e0b81018087ca4190200750fda817241102048103858057a03470b41018f80a1a0b17020507da817420e170b010de08750400ce05010ee087a9418821c8904c081ed40e15015f83f381b3c0a020ad900af877020fcf06cf058083e840a021ea503f341b3e160206d505ac8165c39121bb500d080794114e06cf02c5428fe1c020b010de0873a40a2a0a3f0440812041ad21d6900d1814a4034203810ee08310409c2098105c081de406020501004a875040e120d590080833a4160a0a0f038886c441e220091044880e7c04020f1901b781eec10f50a0f8700823040cb20a0f039983dc402321e190238831e414020439047987d0402720c39034b8725211e706010250800841b020041035081d943d0204210d9080d04035e072105da823cc38010a0f81a28251c141e0939001c87e940c820dc5017d41cce1c0207330db882dc41e8a1d710f1c8247c017207ee8399c1ccc38e204468399c1ccc0962026b05298081408ae043905254294e1f82016383c583652149707e503dd823fa0e6708c1039987ba40fca014b03d9810e4140e1f408399c38041182051700a5808043e820f19009c87164130d01a38de083e8419c201a3039d81ccc1272074f01638292c02020ce90527826043d6a09710eb08218406c20339046c8770405ee0959027087f1402420b810f42874041ac20897019482c143e120cb500b187094076a0cc104e28294c029f0659052c81c4436220f110048822440a350a53852981c4436220f1100488224417aa014f02898295a14a7038b04718294c064a0ce502e180d1214a70e01052982dc437aa074503ac8191a11c7024b063c40e2e1c2a0293033b8738419b2038a8529c294c3f720cd904e781eec05550a538529804e411c607bf02c887844060e01928471c24dc0a2608e3052bc1eec012608fe8529c104c11810a4f846d86f0214970b010de083384148e08d9056c8167c06c20e250eb0805c41302012100c082ad4056a050103a9835643f4902c78de086c243c4a02c681b7c0f3c06de04a08523c2c0437821dc1062082564130201210f5a87b441dc206d501ac4092e1c0202b1008c870640eb20cd902d78092c020907338399824e4146d07338de0877041882095904c0804843ac208610f428245c0ca5091f870086dc416e20f450f1c81b2c3e7202a78309828e20e771bc1039d80a9c146e1dc1062082564130201210eb0821843d0a0361048bc225c0bdd073b8de083e8419c21e89039d8136411b21db5048b8247c0652073304304245e1f420ce10f4480d843ac207338342826040aca0732839dc2c0437820fa1067087a243b820c4104ac81384136a0981009082e0411121eb50532825c43ac2086106da87b4404ca01590f42816d43a020eb5053c81cec06c21e25078a8225c06b20329036a83f64122e1f0900b1834a408ca) (ReplayFast.packedGroup 6 0xafb854c80e4415e60441065082e4410420d810320810043d021c990e1080d0416820fb1057bc01ec1f220d390f8c42bce152a010b0ee2801843f421bb9041c80a9c150100e381d48094405220ed106c083684194206d1022082a04152a1bb900718042a0df71b7505ba823d4013603a9008f81bec09c20291074882e041b0200410251832840d220441054a86ee415a21fa1040882c4400c2010a856dc271415b60aeb8dba82dd411ea009b008f81bec09c20291010d82e041b020b11041b8778415a50adb87d082b6c15860b810180832040b920d6102b08330415d602f3817982c4415bf0ab9010283c14030e05908575c2bac15be090385888240c15320aef8555822040902088503854240e07220643049083e6401ea0902856fc2b1c15320adf0293c360409a21e81029341dbe1102088503b74149e072205268575c0ea415ce025101488086c1b020adf058842b9e15320251010d82c4439820057853d82e8215870dd9008742b1e1556049a856dc1964079e011f058880e841a0a06410e4c80c5415b50a9b854d829dc0dbe0ac7032c80f3c162203a10e10834140c8204010e4c80c541042044104e282b6e15b6084b842581b9215b70adb0de042b1e158e063705618271400ae0391056782c4415be0ae386c0813443d02052782938248215bf1bc10ef083904022606e5056dc2b4c106e0ad785c0813840d82010f025f80b0215a7002504274044e07d201128567c2304124e06430502824840bae0526802bc2a641556008702bf8094c07270305037282c4439b20393002b81792158704410650836040a22061f054c82aac04a60abb855d82c420c3f0391030f42b1e158e0ac30565c2a64072207fe8089c044c02090ac7868287dd4107e0277858887e840872081101f082f841b0206410650800e41bc20441013b876e21587049b00d3c2c4415760945013581ecc034d049b8de08126c0a9e0a9f044081204170204e103608043c157f02c107c0813643b810637868287dd416221fa1021c818dc1022092101f082ae4036d0abb843881efa0dbf06df01d440e4e081204d101f0820440b2204390328821440d9603930da842ade0272007a814dc21c40425011f852c82acc079d02e38171812820dbf02510148814e41fc20ed106c08190408020da10650812841bc21ce1036881104079e092107cc870440dbe0b40853bc6dd416ea03a9037d80a440a720ed106c0819041b420ca106f081b4414ed0a9b854a82a6c0dca09a702bf82914023e0a5901e780a6c156704a1017181bea023f018f058880b9c04a203a906828047c1bc20641051c8290415021bb903cc87e8406820a31054c8126c155f0aab0440812043a1208d68555c2a9c16010a9b84d382914160202e7012880ea40536018f0588834141536011f06f08190414720a41054081e6406820a31054c8094c154f0f7503ba81402031f1e1100c78204215370d05008f837840c820a39052082a04377207990fd080d0415360aa38ff082a621537049b02a78220415360a7f8e8482e040ec60d61053f40b9e0a720ed10320836841bc206d1017382422134f1b7505ba80ea40df604a3029c829d415a209a6854fc35840ac20a7e854dc1b04021e0a978160832d4060a01b903b2837841b020641072082904370208190e0880dd406810a9386b082a3e17020a8b83708043a0537065901e782c4409420d0506c081d94023f01b90484832d43b8a011e80c7c063c0535084b83828212c02270025008940e4e3d0203928543c3c6404010a83826881d9412420a81055c8110415a20a750eba40ebe118201d90e3883f440526043701114122e1c0206010460830c4168a0d1506ba8724405220ed106c08368404421de1065081b443e320899048283c64091503b781db80eba03af0e0102ba80f440946029105dc8075a14ff0fa1053d821dc17421ca50fac87c941c220cc08439c350412ea0872853dc125c1f410a77825182484157204410568829d412110a7381cf83ec40a650a6f845283302050f02d101004111e00221c9083cfc1a043e21079783408224212470ce1049181a143e1207968481c1f0c1ec105a78de081d8c026e0b81064083594090205a706708240c14b601a10d8481a1419f207978083803e214b71bc10670877041882095904c08048410c21e8501608155411f2038882ffc28fc128a05fe82d3c0d840b4e06a282ffc2c0437820413058881c443e221b110788802441122031102ff8296c0cbe1dc1062081384136a098105c0822241a1207790eb082854182a08610180805d41102048101c0814040e120b5906ac81e5c086a0ce9067087a24028606790fd28389413c2010283cbc0d8419c21e890fb0879d40f0204030f304197e03420481032f834220bff0bd502ff822fe0b260ce9045f417fe16021bc102ff81e5c3b820c4104ac81384136a0981009082e0411120d090eb08099406020eb504408120406c21d41028087f1419d2079f048bc744403fe0449011c835040f86085883cbc019c17020c650394820540d821b29009b87f240f2e01ea82ffc6f040bfe1bc10ee08310412b209810090821843d0a09168209c196408260bc5052d8111c064a04e5014383392088f0e010223828de36e20b7106b8874943d2a1bd503ea8191a088f04470535833a4146d0a6b810c81f543831028783ea8111a14b71bc1042f801ac1a120c8104c082e04188208150360804dc0847079b0ee0428de37820a370ee08310409c2098105c0834240602006b0211428de396a006705c0820540d820137051b802d4086a0a5b03cdc22e40f350a5b82e18064c0cae0a5a8533c0d0416820fb103dd4296e0c0208c1052d81f543baa0be5037282c8406821e810520873841b020641020083084054204a10178808c438020675000482bc41f720d41053383d94160a0dd9010487d0406521f01018280a1a14cf0e0102cf8298e196a060905428073a14b70e01030082a641fca00e50dac82c8406821e810520836040c820c2101508128405e20e750118870040cea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7305d042dde194a0ba085b9c3e8416df09a505374020e1f420d6102b0872a4174209a5004140a1e0f12028685b5c7a0439c20d8102008328405c201da839fc0eac374a0ca1041083604080208090f4080fd40e7e0d4100e4429ce14e60a6705b3c7a0439c20d8102008328416c702e1059942d7e0c020c210efa8700406a21ff885adc360405420fb885abc734404010b53830880862169f0c7905a5c15d43641065b848480f440cb60de085a3c26dc02150b4386c08100409a20c01041082cca167f0ee106528376404210b27859387702115f068900c4826040b120181062083624115d0b3b848d86cd40cad0b378e808340412021ee08599c2484165f07730595c3804124203970543420fe3e6a05da83bfc30840efe0d81041f40fbe07de04e08529c164411460a5282edc3e8413ce08d7024083d241a121b4906c482604024205890d92878840312090105d08041c0bb61ee08593c6cd406c10b2387008180405621cb1070c830e416821e8106c0830843b021c0101c280652163f0515024d41a2e0d9608c1026880b841b0204010ef0873840d160698858dc232c1101096b866482c8412d506a783538293a162f0ab904904232e11961bc08589c6f0400ce08850ee04144e1542051300208014411420b4081f9c7894058e036102408059c11c1076f856182e041902076e8027c380416e203710027404ae36e20b710eec421fe1f82085907b0821241be9077f8610820041b0204010f40820840efd01a38124820da0c470e0103008230410621ee50fe8872e40c4605f507c8810140346087e80b5c00440ad10623831187a041b021de10585c71643e3108a3821c8725215df0c8102e482bba09e70ae50382874521607053104fa82c0a12371bc1027081b0412361dc08581c284403e90a078f7a83a82071f1bc101c7812fe097e010e800bc12c4152a0ce9000b82c440cb2046b003787a041b0204a10582801ea08d701390e2c87c643bc20d810f4080f8406821e910e4a4184e3772061303c8811ac10720d81001c812840c82007b05f08281a002f08c1077a82c1c002e0b0f8fd086ee408d60d810ef0812840c26007b0587820e400720641052082d04160604f28587c7a44028d0613803b80a041482061301c342c0e160608c0800bc3e84002e0b0f04518205c004a093f058582202127f08c1041f814141b0201e90ef0812843e3209510e2c86e043e820341037a80ee41482093f0f284205e3782081700b54228e11ae08a3009542c3e161e0fa0800bc005c1f410b078da083c840a6a03cf025080e841b02064105ec87264066203870fd082c1c3e310017800b82e0409c203f30587c120416170d0906c4826040b120c5900c4833041e92010681f9c6f04361200810ee0824cc106a0af501f942c1e3782002502428205c0a52016b84d7821dc110e088305c0822040026016a81c3c0e1c3e710b0384a8871643e820077017a829040c261db8841fc7a0400dd08ab8674822aa070f0ad10edc422ae115603a9008f80e1c39ea083f0357c2c44096206ae81c3c1eec1007080300cc80e1c168108ab856081eec15fe081f056f822ac162107bb825881eea13470d4102a081c020bc703a901288047c05220fe107688360408020da10650873841222045e83ddc1eec39d20a9a83ddc2bfc03ce07bb01e5c1abc162101e781d48094403ce006e83ddc0dfc11550337833080cda06ff006f0520873840c82040106f080b8415c20a8101bf829d415a2090900f4422ae06ae081f054a80bac1156036780f480d9c00de1e810520836040c8204a106f08291403720909065a80ee43b8a007b03dd8042c170206c1019480c1438b203ca81b3c2304004a0367054c82fa40bc60b4101a0801dc1f221e910fa082424134604a082f1c7384080205e281b3c6f04110e087704418120411020b8100a586e04148a04e102d481b04068208a70520819041bc201b9065a80ee40652007b026c87d54071108ab8061822aa05d71de10e4c836040c821e8101d080baa1157080f0dc080d043d020a410e70836040c820401015080bc4007202e1036582adc004a1f1904ba80ce412a20875036d81cfc3f421da9003080f24096e0656855bc2c0437820887043b8220c156d080f854c8203c115608170fd0811ac1b0204a101b380bae16820077061c801ea08d70bd90f40811ac107108ab8012822aa101f0e41018a836040c821e8101d081f6a115708ab04d281b94047201048455c3e843d120cc1062c8279c130206e50684821841d12068902f2822041512030505d0833d40651035784e2812c406ae0d810ef08390415a608370455820cc17020481044081384114e06e503828203a06af1e81041182d02156f0b8102408220409c208850ea0823be3b820ad9028042bfe368206590790814d4079e011f05888128407421c210ed0836040c82040106d08134410120bd9028881d943d021c9901988208413420aff04778110205370921007a83d8415320aab05698220a11df0899032887c6215ff04b1054a82bfc03d20a450dc0806e412120e81065a8771415a2064506a08042c3f420875039f82e043b521f190470816a40d820e8501e481214065203610477814a4112d0aff81bf8030c3e721fa1040b82b6e004a1f188061c7094377205990fd0876a40a0a006107428220401860ac881bfc2a04384a0a750ddc816643c821fa10ed482a640a0a0061074282aac06fe0ac8854dc2a6c03d20adb037d82b0c1702030106408172415fe0af3832c80f3c023e0b110e10834140802082105798110215ff0aff036bc1b5c08820ca1041083604080203e10e1080a6c1a0a1f75058887e840b220811063882ada0daf06d7058887c141a0a1fa101d486ee406ae0250830dc13d40a0106d7836b87dd43f421bb9030d41b5e075206d70568820440d22004107488094215ff0aff0183c2c44060e03a9012880a441da20e9106c08368400820ca1036881a4405d6044083dbc04e403f50307857782a64072207bf018381edc06650aff84608038c158e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ff061c82c3415ca030500e48720438320b3b05a5c2ed41b620b8102b08020c17420c790ee282d2a16f70c17061087fc408420d810320801040d4204090268814443d0203e1031a800841d82054701e78332408c2021900bc81a1c181e09d501e482fec15560137065482c1411821f41037f82b94060a1c19059d8279c1702056105bd821da026f08c101a082c8c07350687846081e5c11220a8101a082d0436a20fb10fa081a1c1f220f0d0e4a4192e0c960136860bc180418260601046081a843a62005906c0819041b421d810250808c43ea203cf05ff8700408c20085038686c3439021f41058681bfa17ff06010460873241786030d07d8874340d620d0d0e4042fde0c02080d032c824d414b203cf02508708400420d810200801040d4202910268830041042042105fb82ffc1c320c1384e083b0408c203fe8563c2dd404a7025305634303e0a820d41065842cbe0c021f05068282804143203d10e4887ac4056d0c0b83908143218070e010300827041d821fe9023080f5a17ff0bff01068142a17ff0bff03068142a17e7092105f982a0200770e5106a0800ec08810bff849082a0417fe0c0306058341416220b2e8605c3804023e0bf3048687c14021a0c0785dc82a1a18070c0307068142a17ff0b7505ff4300e18060bff808f8142a18070289060182ffc381a050a8601c30340a150bff870081804165e00310fe8872e41dca0c69051482bfa17f7018101808766413020b8102c481a241b320a7b044182e8416e6069285fbc2a6404320b3285f9c3804392203d100f881bc4040107a38590816640f45012b80958380217df08c105e58776217d70fc10192818640fd607c08321c380436e20b71078881b2c19d20642819bc3804066e07d787b880ac40c321e41028883604094203cf06748230402ae07d703e140cde1c0203370023c6dc416e20325002342f9e03060290858bc3c440cb20ce90321878320d6f04d1035b828e2008f0047049a80f3c09420d81026887832008f08c1067487834179704d1017083604080204a10e7081eaa066f0fc103f58118e3cca07c10231819843c82051106c081284079e0ce9019b4118e08c60ce905e58011a08c71b4107a0824d408c507eb8674838040c020be30706800c43fa200c10306831a4141a0a29010687034181a040d02f1824a416ea07c704068196416220d0503f541f1e066e0bcb07b082014103d0383829a80e0c079d0be385f181f1a08c70e01046087d040a2e04a10e10836040802051104108790408c60f6083e3c2e0c088207c703b08010436c20b1685f1c19843c82051103b083604008202210db082caa08df0ec102378270217bf1fc902f141a0e3702068285edc724407a20e01030087ac439a2027e85ebc3764194a05c48349c6f0409c20c650394823840b521b29059d8295c3b821b3503494295e37821d3500068295a17a708150f3082b0a08c70449022087fd4040100ff870087f240a2e00ff05e58118c3c820f61022483984040100ff852c80f3c0942002106c0801040d420511021083b041ec204610ff4803fa0fd70e010300800c43fa21cb9077281fac07510bcf8dc0804c208c7046300d78308410020d810200814443d020821022f41fae02de0b110ec481eec06570aff019581fac1f62062280b7c19640546016f03df4118e08c609c08299c0e7c0e82053281d3c38043c8203a707b041fce054607f28023c38043c820f61033081124008d0517829983ec40a2d07f380b782e0c088105178460830040a2e07430200801440fe50bcb84608144415c207c306c081004194204a10e7082ece06821b8105d94011e3712004685e3c2504070a1f4082ffc24cc0bfd004784028011a178708c10ec0812843e820385061c8250206c70e0103008748404e202610e30870143fca0ce901b14104e1266041285dfc778439320d81032087a04172203a103bd42eee08021ce1053342ede11820bb38220801440735051387d88144c3e810463835081f84154203f706c08100400820ca1023142ebe147e0ff483d5c0d040fae0b4085d5c2c4c11010af786828126a147f0933051f404ce1b0204a101e740d8e06c603cf025080e8438420d8103208100409a20581031a8208412420a81009982bdc0881013383cc804ca06c7036305d58134405c20d8102008328439c207ab022042eae12420ab9040f42e9e0f7e0f99032881a6a0ab706a103f082a841b02040100208328405c208a102ad4112e09a202e106c08100419421ce102258110206c7036301a08290439c206410200808c405c20a810099c29d414c1036383cc82a04066704d103d780b82054702a301a080ccc39c20a7501b140a8e1ba2079901518790202df016f0df483e640265016f85a081f0c39c20f610200803d402dd032b81a08055c3d021ce106c081004194202e10220803d412410af7807a83e6419610ba3846082e8c15ee06c50f4c82b141d3204c1015380cac12420a81048c838040c020b2101a087a0414821ce106c08190408020221061080a841c820071017883f8415c21d9506088073c04020a1307dc807c436321d1507b0821fc044605690dfa86e44156205d9000440cae05c20401019540a9e374a07a5054080a9c07b1047f87008248415020f19023f42bde05760b8b8f4082e2c036d0ba387008180411821fd10e5c803040fa20ba3065082e4410420d810320810043d021c990e1080d04168204f1057b42e8e0882044b0e708100405c20b168311c188c00f5044b846080d04168204f107cc8014408950b9f87d081fd437ea0bf50f8880b1413ca01a3004180924020e0b9b800a82e5e00c206aa85c9c11041716034105a0813c4171f060104608110400a20f9904908134405c20d810200812840f621f41072c830c439010b8b870087a0439c20d8102008088405c209210540800d408fd0b87870082a141732008480a3c18c40b32014685c1c38041942084106c08010409a205110fc081a5a11670f6104598129a02e700a7022082d041ca2017285bfc72a416f7) (ReplayFast.packedGroup 6 0xd0b02204098e04c61f81010b8120a04c702210fc08360400821e8101f0821040b220811036387a4404c504a38300804ac094604d10368806c41b020da101dd41aee06c6039107f2418ae05e2062b054040c4e1c020bdb0189808040f1207e90082839040d7603148189c0b441fd20909032d80c4c0ec901df83488077a1a1f0a3103f541aee1b020641014887fc4076d0d078683809fc0d760f588685c00d4124106bb835d87ee21a0f0871028b8299c3d021ce106c0810041a070c2107f080b8419bd0cff84388299a061f08d90ee041bde05a2031b0185820443c220411022081bdc061d030b8650820841b02040101488200406150cfb870080e5c15020921022082a1401ea024c867bc7344177204a2819bc28c4066d03c3836882cca07bf0e010300807c408a209210e0080f7c09a10bdb8110830041b020401014882004076d027f87008180414b203cf02508708400420d8102008010405220c01021080f4404fe1c908377c6f043e1a06ee8369c1404004e1c4c813fc0b440362027e835dc0e44047207df07b04322e072203628273c230409ce0c8b040881aec18e21f4103698708400420d8102008010405220c01021082f6a09cf03e103488139c1b02004106c8808841d2203c28461c180418e2028107d887944361a08c284fbc28c4153106cb836582ae408821b8104fb433ce04421f8106c08010409a208410540824840ee71bb903b9433be0f4a1ba500a2433ae194202e100634339e18420aa10671c06bc18050cdf811182fca076f022301db4336e37820ce1027081b0401360c4d02268213219af08c101f08304417670d8102008328409421ce105d982d02071f048106848320413020b81062080e3a0c0f05df022080a041942060703734334e3eea1d45021c8332c040a0ccf855c8131c0d310ccb828f8331c09a20a3906c08190419420039022086ee407b10cc7849083c640e5d051f811087e041b020041026887a041082051f05404330e14e207b106c08100404420fe1017082fca197f015f05804156e035e055a82e7c3a4417e5048f80dd8037c091e05ce83bdc30841002042106c08100400821e810410800840ef50cbb8650812840eed0cb7832c832aa19670e01000f82484195f0b990468808021957055700d780d7a0aaf0c210400810841b0204010020813443d02082100108155a0a0f0e2102834155e079e0b4101a08155c0a6d01f38400807cc01bd0ca78f40822841b020041061082a84035e0c8680f9c07cc0e350ca38e648006400050c93864983d0406bf0e0102af83b04138203d70e6480064191e03ab01af806640eee044102918738404020401017080e5a06bf0e0105a081d0c39c20201020082e6406bd05eb83008230416820341002687e341f1a05eb0e404324e0abe03d7064942e4e1a0a025281ebc128438420d810200813441802082101d58142a0ab7055b07608270407ae03ab00a382e4a07af0821042081004008208010fc080f5a192703cf06494327e15720522864dc3804124208d103974325e09421c2106c08100409a20c01041080eac03b503d78700818040e32039901eb4123e0c02009705108323c0756048f00ff8024c38010c938700818040ab60ec104e08732400320c8f01d580e7c0402009305cc814dc38010c8f8700818041042084102008010410021f810e008024c0401040f81cc8103a19170ca10410821041b020401002080a4410021f8105ed4321e1d8209c1038c80e640add0c7386398380218ff0c7f0641c1a041e210c7f83cb80eaa151f05c9054f42b5e3782054f056b82a7a15170515054982a2c151e0c6b85c08172418d50a6f87d08316414dd0c7b82ba815a218ef1bc1045c87704194a06b28639c3dc405621cb1008c837c43ee205f1061d431be0f1a02108295c73440ad10b2385c086e3418a500f3830082304086600f30591830e416821e810068822841b020da10020876043ea20aa100ca83b04161a052a8079c23043e8204a106c081a8401e60ec0858dc7dd416350c6b858083e843eb21ca505c680e340c360cc08633c2dec069e1d8d06c68163402f20c17062f819ac183e0c210ff8832a413aa0d81032081a8409a21e81031a83b04138203c504c681e5c16020fa1046087a243e0a0b050631c7d040dfe1f55061c80c14039202c106e282184119206c104c080484170202790e3c87b5436f205c90fd287094031a1e8d03ec834a408ca0e8d003281a3439490c5f860b8307c18420d81035087a041d820461009b4316e1aea0a8c861dc30ec18af0b7b0327c06bc18421ff106c0819040b0206350331805e407920c368629c2c04051a06d50e46430ee18760c52812fc308404be0d8103274312e1d8209c1062580d02151f0a8f01804314e16f60c4f852c830ce03820c3300d74312e0c0208c10e6481c0c38021e7100c8813c4156209210623c720415020c8d0edc86d4218870ca505b9830fe18f2048d0e0c419ae181e054103358760218770b7b0008806bc14320c210ff8836040c820581031a8198c02f20b53055581e5c17f60c3786078275218670c2102108360400821e810010804da185f089100468104e147e04128615c6f041f820305011a80ca4396a03268613c02340c7d0c2380d881c840371015383088054c0a8d07038460818440a8e0511038181f0a178700210fa04198e16420cc905304292e37820d35023087704010a1b35065a8292a08ef0fb101dc81ac216f70c1f01e782dec111a0477038fc2454169204b9038f822440f2e1c1903318305a08ef0219019b81d9e1832008d05708224408021f0d0ec481f840ece047681a7c2c8419920ec101a78298208671cc904e0810cc17850c1f83008128400420d81002081a8408420c12860dc220c110e0b1a85bdc2dec14320c1b04b5c1e5c029e096b060b8308408420d8100208102409a21e8101f0800840d0d0c1b860b830843fe2042106c081904008206a10738829c40eca1e81031a800841d82043b01e78118402f208c10607804dc13aa0ca901e482c143e82)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1100888360408020da1061081f840da201af064d8251413810cf7868287dd43e2200c5026680f8402220d8106d0808840da20cc68337c38041182066f041fc20fc0d8a1e99026081f443c9a1fc900088173c099a1f110f828031419ee028b0663808040da203b306a940a2e04420c01014583604080203510148820040776007e841fc33a410e208c1041f838840c420fd106ad420fe1c0206010460820fc18620b450da680d3400220d4f014187c143a8a0cf3067b808040e620f1902bd420fe107e0c928545c2a2c0a2a0a928649c155c035e0c928549c2a4c14f5083f87008180400621fd10e5c81034023e01e70109419be0cde1ce9041f4358e081a08aa815dc1ba4085605410190420fe19d20e010300820fc177700310fe8803041fa207d101d48047c04a20bbb07f0420fe11820d5f041f8340e09820d030f264321e190e02ba86afc23041c42062106adc75341d0200110f40836040442098a841fc20fc04af1c2907e4800440de5045f811087e041b020041028887a041082045e86a5c23040a2e0d4b06c081a843d020c0301a0810840efe0fb1012b4352e184204a106a5420fe107e033b823481d2400220372841fc20fc0a27034d03f18144c14b2077b83bd806ba0a2708c1060f811bc079e051283f1c088418021f8103a183604080200410f4081f8a107f001106a78355c107e0beb0379420fe0c0208c101b9830c4168a04310466820fc082f06e9021581504138204170190420fe378204ab0110803343f020d8106d0801040d421c31014887d3410820ec104e08724407a203c5066487fa4131a1d6906b480b24079201d705c0813841e9a074d04708122c19e60ce50e22875143722083f0541c3a1415061b35065a80cea0957046f03f0810041fc204aa8107c159c0591046f82378380209571c9101e8812ac041d098b8e70822840802004107f082a8405bd037383008351c1b020c21025080f3c197608a101b98010413150cbb865d82d021aaf028303794353e14e207b10fa88360408020da1011083f8400b202df8e488083c07a10beb85f5813920de70d4706c080884184204a101e78352a050706010460830c4095d053f8700833cc0ad6053e8337c34cc0cde0282802bc35840ac200568337c180411820e59061882d1408621b4d0e1480894169a034d0fe4800440cde0cc383888196419861c808107c38041d8209c107788083a0cdf066f019b8139207f70961041b87714138a0441053a82fa415020345051c801840c821d45001c80f62074f0511048881d841b020da1002080884074d066f84a28075c170204e103608043c0c9606ef0363c32d419ca06c706508119c1b020789033741b1e0d8e06e901e480b2407f6044f053a82e2c0f4506c78675835040076023280ebc35840ac20877053d82e84004a0fa1024582f9c19ca0731004182694068a0cc100eb803243a8902838273828a41fa207d10fe48120a17bf1fe105ef4087e048606b88273c139c3c9a1fc90681c00441a0505cf81f0804440d220d8106d080104044206d102e74340e0f920d4706c08088418420d430601812ae09560bf28273c230409ce0e210310875343f920d0304a283a0209cf1fc9027341a0e0f920683012f80fdc19c504e784388157c0aae051706714024e0c021c0104a28024a06f70e0103008196406f60243027380f44392206f10778827c4043e0d81061080a8419421c0107dc87e440a9a1d3103f08016415420641020083684008202f105d88353418221f510450820440b2202830363836c40de602de8185c380419420821042080c2c1b020401002081a84052208010fc0872440402060102288353c3801021f84a28351a1aa70e01030080f44392208f100f880f7c12420ab106a980b820487029107488086c1b020041034882044048601fa80efc093c1d22021b00208077a049f060101e887244036204510e00830841b0203e101278164408820851010f40d7e128a035e86a9c10040fc2054c86a7c38040c020ab104f88083c0a9901db814883b441b020da1011081b4403b50d4b84608300c0a27051301fb4351e1c020601035080a441d8209c101e88724415620ef1047887e4400050d43814883f841a7f0d810200834ee184207e106014321e3d0208a106c08010415420c868699c31a408d200690fd481d243f9200110699434de0f920cb68699c1f240a2e055702af8300a1a5f0d810f40833fa1a570fb1014081baa0f6f0cff043881cac3d0205910408836040f6d0d27849082a041e320ab9002d4337e1942082106c081004052204d104008337a1a47030105c08192a19d71e810e70836040802022106754347e15860aef85c080c0415dd0923811a80112107f1bc101b081ee4061f1dc1045c83a82037f0fa101248068c12c21ca9006c806fc0f8a0f390030812a20b37094d02804133e390a04ce85f3c724417ce1f1885cbc0924172e01a28189c7624029a1f0d0f2682794062602c48267c25d4099d059f87428167c06c2059b039a80c3c107e0d09049182604034906a786408220409020d690eb487c64067209510edc803141d0a06a6868dc23041a36069787108188438e20fd1067481a5a1a270d1305404340e3d021ce106c08100404420d02834bc380407220e810f40873841b020401011080b8415c20696868dc3f041a1e0d1780b2879940f82021683dbc08140f6d0d13860382482061f1bc10240824cc061d03bb8f5880f42062f0d0507264085e19d2021680adc0a8c0882019904028056a172f0961032682e5a04670921011980c5a0fa70885071840e9e1da21b6105f94085e042e03cf0250870841b0204010288830041042039107b080e9c0fa505bf858083e84149a05bf0e0a405ee01b6017b00854120e1c020601001887f4439720ee50e06830341537040d054d4343e19160d0e810bc0e440fe501cb87008328410820d810020813443f0201ca867dc2c443b1203a88685c380407c201110685836041b420201065081b4412220cfa8685c0f8402220d8106d0832840da2) (ReplayFast.packedGroup 6 0xa0f811087e041b0200410f40821040e4500878045824a4010e01638fba8058c10e20a0f05a68367a141f0a0f065b4058e1c020601001887f44397200c103e887e8402c6078300f4814a40872094503d98294c040a061303034058e178a07c9066b8058c0dca0cd90e4a831c41a5e00ff8ef0812841616007a80b1c3f040a5201628045c38040c02008b001887f44018207d101d4800441a3f0569014883f8410e207ae8045c022c069a00110141829c40f621f5104388204e1b02040106d08088405c200590129c2484195e0a808045c056c14261e4d00088022a010f008701298204c1882095904c0804841a120c890f68817341102048105608347c197f0cbf06918342e068a075906724204e37820ac1068f8348c068a075906728204c071d0d23869b812fe142603e106c083084035e008b84a2834ea02b70945065b4021e158200868129c6f0404a6015b06408022c17020ac1068f812fc0f05015b844081204114e078305608347a04a70c4104ac8260402420d09064487b440b9a0881024082b041a3e0d87865f81e0a0cdf0ac103374077e043e03a88185c38040dee020101858077a043f0011010f419be0cde09290549821c401260d8706b1c31a408d2006906b14024e14521c2906148358e3f92077e86c3c23041b0e0d6301f7c38840c4201d907e887f241d02059f8f40822841b0200410110830841542077780d7811ba1ac70ce9019b8358c0c0208c106c783964186204310272814540eee0659052c81c441a0a066702cf808de139a0d41011980aec046e003a82cfc167c0dd1066786508119c1b02001903334167e0b3e0b8b822781e8c0b320b8a82cfc0b2407920bfb0555824cc16c6022106c081a8409a20ec1049087fa41572053f022087514152a059f01f782c6a16c7046f05b181f820eef072b010180b2419d606e901e481ddc0a670d8101108107e194207230e7082d8e08020b6283bbc1a8409a205810f408248415020b4101a08709403320dc5028f83c641c020201002d802543fd21d45063087dd41d0a02cd05c3832d40eee05ff038882aac10221dc5020f41dde17f60aab049981d3c0b3e077b8fd28293c1ef2098100da4074e03a60d81035087a0413820723000c8119a03a702210650811bc03a6072281cfc0e7c1976077b0241c3804138200190e648323c09060d810f4082d040eee01990010811040082053302108024a09070e010110830840125039f870083d0414b203cf01cf8128400420d81002081a8408420d6a8049c024c0401077f828b81dfc14b203cf0250800841b0200410350810841805077f84608352c035e0c21021081dfc1b0200410f40800840eb502a3855c822640d32090500e64167e37820d0906408260417020c4104708167c3b810ba786a0829420f770b2102f44358e1c020601001887f4439720ee50060810340fbe0bf705df833fc3d021ce106c081004194202e106b181ede1a0a07b705884358e1ac607bb014dc11040536092105d382c42045f06e9011780aea1b0f0ce906c38365c05450cbb835082a841b0200410450832ea05470601015180304090502a3815186d041e820659052c80f5c0e220b9305f540f5e1182055f01eb87d0205470daf01518094c19570cab00ad81392054702a3065b8156c091e0a9b033c87444155603c9069140a8e0e220b83027282aac0602094705c0833ac0c96045f81e481ba217070b83022f80a8c1a1600fe86d7c34143eea0da2854dc1fcc196e031086cbc23041c42062100ec8365a1b0f08c106c3834143eea0a9b06d5c38840c4201d907e88369e04560e80854dc2a6c192f0659038882c44192d0a9b8700818041b4600310fe8872e41dca00c1054d403fe0882086702c84368e1b460711007f8363a1b470cb706cfc751419e60d938663813440e4e02e086c3c361c369a022505f582bdc147e05b383888251c079206590374833ae19d6034105a086e04014e0ca100e5836043fd206a10268831843d9a09208459c380411660201017086d840802004103f081d840b65015b85c18056a1b0f08c106c38364c1b370e2103108365e1fa20ce7874087a0411420d8100208088419cd0d9386b18363e17ee0d4b02abc155c035d055b82ab8156a1ac70e0106b1818021b0f05b706c34021e37820181026b8021c1b170981026c81c3a0b6f08c10710818841fa20e810f408738411420d8102008010418420ae10550816dc3c810d87870081804042e0d63801887f4439720ee506b1416ee0cb205ba86c1c28a415560a98864bc0f3c192e0d4486bfc6c240e6a054886bdc1e541aed0b43825082d0c38410d778766800341c610a93846081b143d320ac5074c813040fa21fa90214802c40d9a1fc90549434ee07c20c1106c08100404420d3a86b9c35040aa203208549c33dc1525085b870081f8410020d6b84e08006404020427004942a4e152600c506b5835be128a0e0107e0835bc14b201af00e0830841b0206a10204813440b020765056687a041502034105a082c8436a206f1054282e6412120c61070480b3410b50d6f86b7834fc11670e01054082484195e07e1020082b8411650caf870083b04195e09c086b7c77941a7e0e01054082484384a0a87070081bc4150a0b99048c83b041cf21d3103f083a140c82040106f083044121204cd016287c4400c205050564825c43c42098100908060436920aab0440435ae1c02060101108096418020d810320810040d420409026880f8439320801054082484099a01af0f8880ecc081f0ec104e082e6411a21b51020787e443a721f188549c38040c020a930110830041b02040103508134417b203e1040082484099a01af0f8880ecc1acf0ec104e0823441ace1db90558826ca1acf00b904d942a4e05161f1101d98356e1ab60a5901dd434fe09a20d3f01704356e07760c0900d78070418420d810350870c409a20bd903b287a0415020c9b0edc80d0417720c610e6682ed4199a1d7481ddc11bc0fc20d53820080b84198d03b38e7487f8404a61de48145c133407c2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29103d783f821c2f0929043f8384e1a0a1f750707c2c443f420153830982efc02a60e0b84338213a10ff0017040dc381c10ce0199040282d043d020d8104e88206a1c0f08c102208354c194208210540836040802040905ec87a0438420341031180644376204f1037386d42176f0f9904908134405c20d8102008328409421ce105db80d021747060104608292c07e60e59061882d140862022505a6810b4105a04e501a682b041c061fe105d18176e0bb60e0685d1c17fc0e22004b03ea8339410be006b064082e04102a06c10561808be3d12022f0f3080f243ef202c901948051c060a0ba28703c3bd4083e0d810350813440a221b950f408248415020b3301a082d041f320b910320800b43932033107038121410fe1b8900e687c621c0f0e01011c82164150a020104688333418c10e03868287dd41997071106ffc751419e60d2705b5813441b021de10ff082d041bfe0d5303c88332a1bff086707cc81a6207e708c102ab81b143d321fcd0ef28793415820391070080fcc1a270d050fba87c44018a1c9501f0804441b020da1011081b441a2503f386f5838041bde0df3020080b8415c20821049082a04019603f306fdc279404720859054282a1a07e703f306fbc0f2408fe0e7881f9c24cc07e500cb870086f34039e00cb02a082e6418c103f3823f83c641cf203f304e3437ce100201af042d437be0c020221060083604080206a10400806bc18250deb8f888725407c20c1100888360408020da10110830840fc206d106f3c2484171e0a8082abc155c090608b105f880a4c1aa61e8106c0830840722050e85c7c06bc195d05db811082b8c0a3d03f3874280fcc0bb5048381c8829ca16cf0b67067f4155e05320cba8447c6f0409c20c650394823840d821b2904478770219770945065d8155c09050a4b85258129a1657087105394129e0c0208c10253839641862060b027242e5e3c4a0b968305c7f8400221c8105388204e0f6208130fa84129e10e204a7014c8182c0a3e0153059580b8408021ce1067f4182e0962060b05a081d0c16cd060b87cc8248409a202e106c08100418420ca10e708088c0c160b8e8253c380411820de30710812d411620bf101498354c3d020a410540824841b0206410110808c41e320201022482e6414c10de3819982a0412420de3028f8129c02a704410697c34bc194104a7870081e6414ea010902538054a1bc70e0107cc803d4006a074303e182164150a02008077c08840e86052306c083e6401dd0c9f81108360409a21e81049080a4c193d0d53826880b841b020401065087384052604408525c23043d320e990260802c43bca07f50dfa87c44058a1cf50ff080044132e0a4b04d9c7c14018a09b306a98216a13670221012c836040c8206a10e4c83b0418f6046104d94292e190e0e7901e483f3414960ddf8110809641b02064103508102409a21c99076082a0418f604610ff4826cc36a10a4b87008216c08020fe1017082b841502050b0663870940d421d310550815ac018a0d81032080104150a06f1003083a14166e0c2101188228410b2056905c082d040f9a03510270831940e5206c10d948292c00fd09978de68032c013d0dc78700818041b8e08c785c0874041a020561004182e7c1bae0901006283c64118e0201012c830040c8204010e4c8200404460ddb004c87ac4132d0ddb82b4876e406a200b9003f4375e1f42006107428374e02161ea9059b4231e384a0bb9006280184118d0c7b878c81cc41e090b9f8f1282e7a1b8f04e10354831dc16750dbf846082454010e0dbf036287a64158a0e99026081f4401621f110e7a82a2c10e20ce903008167c06820b410590835041cf21bcd01e48371c1b9f0011069f8088418020d81020081a8410020c12869fc38041f82046f06a1834fc0d421d3103f08248415020d8103208100418420f5106f0876541b9e0a8d063d80804150a06f102b486c8406a20721003f431ee1c020bcd00f8831ec36a10dcf8700815ac1aea06f102b44371e3c9a0d0504998371c372a0d8101108373a1b8f0fc106e34373e1f820c210ef081ddc3a6207e103208100400721d9503538165417020529034941a3e3d0208a106c08010418420aa10347436fe11820dbf06e5c38840c4201d907e8821c414aa1e810e708360408020c210170833a40a1d0c07860387d121b7f0601046083f041b7e0e59021886d340e221cf50545821c419d205df010180d3405920d05067581ba40792072706e3c0f340b2a0bc5029481a4c1b870b81027941c9e372a07270eca436fe3f920db3030382a2c15ef0af706ddc004410e2055f02418347e1c020601001887f441a3d0af78700818041f820af70e7481dfc00621fd10e5c8773407520cff03c5834143d020a4101e681654002e0db786c081904178a0529065082744094205710279811040c460b810382806641a5604e10fd08306c004a081a857bc2bdc1927087101d48324a1b671cf50303c2c4414a707c903bf413ce16020fa101808320400ea1fb502e48358400ae087704408120414f604f3028087a941ed20e110252413ce16020fa1036a82d641ed21f250dda4021e1dea0ce900434177e002201d285d3c1504174d008784608021c082701d907e880a4c3d021ce106c081004184202e10209428fe035e0921054082514195d041384388143a010f0e01030082304010e1ce90209800c43fa21cb90772803040fa2040d0ee6833fc19ae078b0f408290439c20d8103208100405420e410650812843c62057107f080b84147e01e906e680ea4158206cb000b80b0e08820623050283ec4082203b90e4a879440ca202c30eec41b2e3eea1fa10365834ac11461bb902ef428fe178a09210540805ac07520ac107e0824a41b2a0773051f8005c02e7044100b98219c09e60fb9043a80b0c079202030ed441dce3eea07730fd04104e1182041306cfc1304142603e106088360408020221061081f840eed04138507832dc19d6094703748074c0792001101a682b0408260d938fba8364c3a89) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ead060683ab40d5a045b0556422ae1c0208ab05dbc3dc4056204710512827540c22054706a081f0a1157087f045582edc041a0fd103e882c441c56008d01f1819ba11571cf5045542ede15820bb6843fc3f04038a1ec50f328116c124908ab8700818041f820bb7001887f4439720ee50106879941fa207d102068773410ea06110455806ec013e0a59043f42ede01660bb70137c6f3404cd0bb7830883f0410ce00af0f6282a4c132e0a59070f402ce11821f2d071081884016608b48433c0ab4395a00af0656418ee13ce08af05bf438ae178a0e5303b7c184406c50e53872983a0e095a0a0d0456818b4145a0267830880e7a16cf0e2f05b34394e1cbe0e530560819fa070f038700568099a0cff07ab033f834141d06076e8301c08841be505078283823021d070fd507418272e3d1204810440822143a8209cb047742cfe1b12058900c482dda07870ca101e1419fe0cfe0fd10d8881964011a0ba30337419fe0c22066f033f82cfc1c3e01538da083d040cb20a59058880f5a167f07d10f88819641745067f8388819641c3d07ab870086dc416e2032506b887494118206110f068134405c20d8102008128439c203cf03d54394e1ca6052905e9818441faa08c1033f87dd4167e0e3f871f87cb403b20fd1045882fc436221f45032c8327e193e0d530663438fe11820e7f0700818041c7e00310fe8872e401820b110fd08196402a50e3f828b8180411820e59061882d141c7e0710859fc380436e20b7107a280d94064a0d710e92803c40fe20b3f00a7c04ac3c72014f0268828e405c20d81032081004184204a1001c815c40f6206030715818ea0cff0e0104608329c0cfe1b7101b280c941ae21d25007881fc4167e0e07800f8053c1795067f8460819fc171f1f2d07108188403b20fd1045882fc436220e81032c82e3a0cff08c1033f839fe098207d10f888196418df0a1301f0831bc1a75067f8700818040cfe00310e5c80304081a0b11032c8335c0c260e7f0fd04184e0c260e07043382edc392a0b41063887a0404de0622833fc180411820517072c830c4168a0711032c839fc1bfd0517828b839bc0cb20b66873fc14141d0a0e7f0005c2c0419020e4d0196807940da6068d00054329e128e0ca7033f82304028e06c50f4c81f443e220e79032c8321c392a1c0906048252a028f0e010737819640efe040d0ed48051c080e0b2102258381c1812034104908080c3d020e5105ad419fe1c021b7101b880d943a4a00f103f882c64029e049f0604819fa194f08c104ca838840c4201d907e8879e4194e0e808637c3604184201ae83fdc23040d8a08c1074c80314054e0e7885e9c73d41a0a0bd30fbc81fec18de0b81027083d340d5206ef063b839a40fa50c6f84fa815840bde008283fdc0ca410c208c903608260402420b810620871d4164a1f4902b08020c02f60b010de083e84194a07fb00858258418de06b3021a825241e5a1dc1075082f5c3dea1d41036942f4e16021bc107d082f4c1702030104fa81584010605ef06ec832940652010b04308232412920981009082f5c18821c750fa4822143a8208a704db877040da604350503417be1f420dd906528042c12c2094900aa80842167f0e0107e086dc416e20d710e92818443c1a0337072dc1b441bea0da103964394e1ca60d710e9286f541cb61cf5068282cfa1cb70f11004681f54066d0e538729834141cb50e538729817bc0e220e4307354394e19ce0e530739817be39ea0b3f87ea82cfa1ce71f110725839aa19cf08c10710818841fa2061106734394e0fd61cf5072941fae1faa07eb059fc2cfc1ce605ee871bc6f0409c206c1071b417be160205ef0d968189a1ce70b01073986cb4065a06d30526817cc170209f505eb439ce1ce603170741c32041cff0b8105e9439ce16021e890ea0814140da60b2d0f7a839cc1cf71ea10750871d41cef0981060a821843cc202c08739c17cc17021d010624835940ac20f3906bf832940eaf010703ab42cfe16021bc1059f8038409b20bd305c0832043a020c4906b2815841c9a1d41028281b4c1e720b2d02a4832940ed50bd38f4482f4a167f0b01059f839cc062e0627819681b4c194a06268739c342436920c8104c08048417020585059282b0c1422052d065281be2167f1bc107d0822143a8205050ee08310409c2098105c087ad40c2a0d310344814c416ee0a11059f8252439f105ef8de081d1c3b820c4104c0821840bdd074785048221406520747072641b4e160206d30e964189e16021bc106968293416060b81027083d34158605f30ee0814b40c4d0e6b8046819ba0fd70e6f004681fac1c9f0e4f0735439be16220e6a8415c3e843982082b00fa4397e125a1c0d0096878b41c5a0e5e8735c1dfc08a60e6786508208410820e6386c081004008206a10671c20043f020ce2872fc18440efd0e53872d818b4145a022d0e16802341ca50e5b80f7819bc1c8f0e4307278392c1c8e039e8647c114c084f0ca1041083604080206a10400806bc13820427000c8323a0e0708590381814441aa20ae103b083d041caf0d8103208100400820c2107a8800e40fc207b10e7086d84035e0c4a8729c1f541a1d0e4f837281f5416210e4b80c987c421c8f05c30d884390e0e2207d5067240d8e38e20d2101b1431be18de010a8381c38041ee202b1030c811c40e06021885c7c7a0411420d5306c08010412420a8101108308415420b8e871fc19641c050e3b827280e7a1c6f0327019441f4e37820dd902f9822e43b8207b903e9438ce160a06230235801ea1c5f0b4301e7438ae11821c090e2c8230e11861f408713c1fd41a3506ef827081bba0ba70fa10f44814c4185a09c902b0872a43a0a0a89006c8174c0f890e2384b081a240ac2098105c0831040ddf06c10377429ce07220ce90539400fe3782056100c481d8c17020589036083624007d08ef858086f0403020c4104774387e1c02060105d1800c43fa21cb9006083f440fa2040d0ee682a641c2f1fe1070d80ea415820e16870dc05ac0f5f) (ReplayFast.packedGroup 6 0xb090ddc82f3a180f062d0603412ee073e066f07178387a1b8f0dd7006282d0c16ae0a8104908331c04420d81014882f643d02034106e28371a16af0e010268828e40da20d8103208368404420c210ef0800e41da2022306ed831ec16ad0b4387908296416860cc70268828e40da20d8103208368418421de1001c83b4409750b4381108096418020d8103208100405220bd90e4c82004097704bb06ed411fe09a20d810250811fa1bc70e010300823041bc60b4301998396418620b45013681394069a1bf501a28020c1bae1d4501c3c33cc1a4e04d1051c836040c821de1001c83534070e1cd1004c808041e3208988199c03bc079e0333069782cca1bc7050306f1411fe079e03328281c180411820e59021880b2416420503023f8110409f605990315411fe1942084106c08010409a21f81023f4378e01de0b4301e780ccc08fe0de300724301e373202990ea68141c0cde01cf8dfa87a0439c21ed906c08100401060221017082a04124201cf0603811fc3cf101cf8580806fc38da0b970280822d4012a01ce8603c38041bae0c0686bdc230412520d7b06f3c6e6403b20de686bdc38041af6099387b880ac40c320a2506f887cc40e06021886bdc2c041af60481044080e040a020b59038487a24073e0993045383104136a098104448285402ea1e610370805ec0805039f8256828b4073d0d7b86bd828b417a60edb02df812a40b3604cf0de683bac02860e7901e483e8412720ee302648263c39520b6f05d04263e16020fa1067087a243cc20c1502368260402421b790fa4826dc1982010b04d2803640bc2098f0346834b43f490ee38de0877041dc608b28775c6f040dc20eeb0ee0822cc1ba60ee3049c81fea1dd70b0107d083b7c0f7207fb01e4827840f2a0eeb066082694395200d903e280cb4365a06d306bb81a341dce0fac8775c3e84114a09b705d0801b43d520ee78444831b43f490d7b871d838ac0b7e04a902cd835ec1d9704ad01cf435ee1db607238700818040e461fd10e5c803041af601e88505c7a243cc20ae9050583b3405d10d7b867082dfc160a0dd30fd0835ec12720cf90ed482584374a0025054080bbc01fd0d7b858086f041f421e8903ef83b8c3b8204c906bd8798410920c1502368216413020121043682ea43e9209b70660826941d9607c486bdc6f041f420d7b023281e84136e0837055487d2400da09810090822241caa08c903d683b5c06510d7b87d0833841982010b04d2803643b8a05e103e280a9c365a1da906bd81e543f5a0fad04c0822241caa07ad020143b8e16020fa1067087a24188209b504c082224142a0c150554805d43cc206e104db83304021609a5006c817840f8a04030196834b40da50dd386e983e820e470fa101cf82dfc16d61d4506e9c3d243e6a0dd285b5c349c19e60b6b026880b841b020401065081f840e460a59023743b7e3a120835000543b5e0806055505bc80c5a1db701e500df43ace15320e3a8755c23041d560eb30e7a83b3c1db60ed703f5c076405321fe1067343b5e0c020ed7006082a64072207ea876dc26bc1dae09d784eb80a621daf05d30769c13941d87094501cf43b3e0dde0bd3076783b0a0ba71fe107158174c1d8e06ef0767c079417021d010624814c4185a056100df4174e1d860ec784ef80e7a1d870b0107d087a240dde057f05c086eb419021d010680814c4185a0d6104e481584120204a902cd83b0c0f720ec70430823241302012105d487d2416fe04c904db82a24021609a5006c8174c1d97098f0d96834b41c610ec7826481e021d871bc106708770416fe0c4104c0821840f021f6107614166e160208b900d080c5c36aa1dad02cd43b0e16020fa1067081e0405821f090085825843d5205550f7080c5c3b5a0ee08759c3acc1d7f0b11018881c441d450eab877a83acc1d560ebb854c87f841c560eb78688807a21d67029904f983abe3fc20e2a8755c3aac02b704e500ad43aae3fc20e2b0753c012c196d0ea38ff080e7a010f06810043819ba1d3f1cf505c940a1e1c020011022380a1c07a10e9b8fe48004405bd0e97854782e0419b50e9384598026a1d1f0b01019682eb211670c410270826041702068906b082dfa04e71b950eca829be1b020401011081f8408dd050380cc82ae40a050a038de083e8411c206a9044782cec16fe1d350006814b40d1201a905e480d84130201210444878943a92058504c280a94091204a905018125419820a6f01394280e16020fa107b48280c198204a504d281b54175a07c481ddc33cc0775034b804a814fa01570b0101e08026c075a0c41005580d2c130200610ed687ad41b5906278ec08189c0c690cb38350813443d0209c107608248416820cb307cc8147a1b7f0dbf03374066e14b207228713c02341c4d022b8308808ac0a0d05ef86208260410c205ef042640e9e074e0d470f20836040336022104594328e1d8209c1023087fa419450d4b874581c6c1a950e8b86508208410820d810200801040d4208010fc08300a1d0f1ca102d08189e1b02064103508096408dd08eb83408352a112707c9067486f041ce605ad0e7a825840d12056100c482604170205890620823840d820d8902408224c11df08ef0e9a823aa1ce7068103bf4099e04ce09ac86b9c1804184202a10e508700404820d728503c328410420d8102008202407ea0fb903dd41ace122a08aa83e9c0e7c084f042701d542a4e15260e6b83088379e0a0e1e810e70822841b020401002080884184202e105508379a0bcf1b1104f981964011a05e68549c2304191e1e99074c872b41c560a930f88827ec1cd50a9387d087a2439ea061105498278c13ce063b01f980e3c09020d090da4832041b120981009082e040b120c410e3a831d40b0a09850fa482054031204a90f308112c0f720ecd04db8330402c20b5b806c81f1208971bc10ee08234c11721b3502e38269408ea1b5481f9c75a407e601478790829643e321c9900d68190408020259042d4323e191e039e8133c7ab40d5a02668455c22ac08b7)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cf02508360409a2012a8345c0e44025604d1017083604080204a10e7082d04068208c107d887d041a72068a8757c38041f820ef5032c802341d5e0a690db882dc43ae2051d067680c940452091d0732835c43a4a011d072982c5e16ea1e1d0ff082c5a1ca70e530321c78740fea039103214394e12520ce901c88394c0c8d0eaf846083f041d5e1ead036287a6409820d21070e81f443cda1fa90214872b43d8a0a130f2682dd43f921fe101274284e0fea0a1301f0830440d220d81020080104044207e1074887f841d350eaf846083f041d5e01d90e388187402da0069061480ab40d5a01c501ef8389c3a9903df85ba87f243fc203de8757c389c1d5e062b05b7829ce143a0a7285b7c3f041d760ea380b283a8a0c570fc1010e83aec0f810eaf87e0808343cca0ebb814783aec03ef0b7507fa80ea4069a0ea38fe483a8a1d770ebb0e0e83074083a081d000e87fb403ee0eaf031583fb21d5f0ce9075743aee19d20ebb04c7c3fd40752034d024143aee1dd60ebb0771c383439da056d024143bae0fda060d0df68120a1d77026700bd83aec17a70a290e148120a1d770ebb0da6811a43c5a0a3102d5819bc1c56004a82d5c223417da0e3901a2816ac19c90ebb8241831a413ee0ebb00b7405ee072203628315c34441a1d026781f6830343bda03910133407de111a0d0e8147c2a641fca04e50674832ea162f07f5058b4394e111a04ef06888394a049f024f0301c001407c20c1106c0810040c050bdf87008180400621fd105ef43aee111a0eba81efc6e64132a029902f3802340b6e0bc5044681fd41ca61d4c8127c22340fea09fb071587932184f07f5061342fce1a760a128347c33241642068e8007c3c04001e01c906f6817b408810bb3846086e5417661d948413c209c14f505cf8217829ea0d7f06bf04f68173c0486026304088164417e60ed90e6c813441b0201fa835fc088c13da0c2106c080f8410220591076c873640d7d054b87008180439a21eb10100870041e32054b00f6806321d2f08f5074b41bde14e207b10fa88360408020da1011080b8400b2094502854337e1b9a024301318380419be06f7012780802147f0d8100208088418420aa1051f4093e049e0c9106c88088c07be0c2101478360403ed037b870083f0402520f710158872c402321e190f768386412da0869077681bb41d8a0aed0756837c43ee21f3102f880c6c056f1b7501bb40c6e09f60e57810c8150c10b2051106a882b841cae0760827dc13ec111a0ac1018d808fe39d20c33062f40c6e128a0c33063340dde128a0c5e827dc13ec05da1d8d04388097c035e087105bd413ee09f6001105ad81a0e39da0ced04b68098c0d050b5b870082d6c01e70f710158872c43c321f31007980ddc0636081104a2808fa063703e10608804440d220d8102008368400820c2103d881b441d22031b0e408724409da092081bbc180411821f410250800841b020041014880f84084208110e4880ddc056d00f384608281401e5031b830080c6c392205b1015b403ce128a00f285adc2d6c0d760bc307008090c04c6066f0185c111c061605bb036180dec36b10bc38f4a87f840c850b5b85ad826ac18ee066e85adc01e4097209ab070082d6c09471b7103a28128c37a904fb827d829a438d208ed043481d240b76066f04a5c0a2401d904fb827d826ae128a0362827dc282c1976012904b687cc4143203330144813ec1a5f0a010697826ac102203e1060883604080204a10e7087164129600b903e4804da13570601009c871640b2203e104a58360401721f6d06108778439e20b0b0e00833c413550d2f8460834bc38120c0900d78252c084208110020831c4178504fb8fba82b040bfe08c38438831ca1a5f0d2f06388230c10210d2f8300823043e8204a1001083604008204d1053880f84084205910408834bc380204590e4083c34003d0d2f805c872041d7209208199c150c0c7d08c3846080f8417c20c1106c08190408020c210250815c40f6201af04614282e14160e0082ddc7f840b750a0b8db882dc40c8d0b5b8700819bc0e47024301318111c00f204b9018587ee406f7078901bd8080218ef0945032141c4e181201af061083db41b020da10404826840e25068f82a0835040d1e01c88107c180411820e5902188083a05670b010de0804043a1202b286bdc38040c020ef506bd87b941c1a00310fe8872e40eda00c1050683f440fa2040d0ee682a6419d206110337831dc142e0b810180832043a020c49003a814c4185a056103914005e1c5603a88391c26dc07520e2b076d812a409760723070b8005c0e6f0f2101e7815ec38420ab9039b41c8e0b7e072284dbc386c02d601330148431de37820ce1062c819941ac21b6d06cc8260402420b810444816241a120615050a830540d120aa90ed281384042a0da50ecc831dc095201e90dfa80ea4097609e70ee0816fc0f72091b0296826dc16b61dc502f083d2414161fa10153876a21af70a1b06bd42f3e08a603fb80d981a82084f0ce902134292e0c2204e48213c1844043202990213408ce12ea0232825dc166c0342048083f9c1dbc1fc90b7785b68100403590c7787d0817cc194a0c7705bb81e8416b70ba1008381b8a16cf07e305b341b8e1f421e89066081b8c15110d7b818086e3419021d010624801d40a6209f50616835840ac20ce906bd8132e16a604ca832dc15d40cb504cb82658338e0c221de48265c132c0c220fe5027280eac0abe082104208100400820ce286bdc0d8c16021bc107d0835ec04ff036d0eb6835b40ada096d00b6879b41cda03170336809fc14da0083041583304134a0b5a813fc6fd404fe07f286bdc38041af60c5306038264c1182039f0337812ec0d8a1e99074c813043bca1e4d052582e5e37ea001101628265c01060b9705a1815cc018a0dd7073c412ee1c76060104608387c097601cb829a82964168a034d0dfa80d14032f0de3058080924034601bf05cb82584138a1c6d03748771400c205010ea280254032e01cb06c08110407f6) (ReplayFast.packedGroup 6 0xe8f874783c5a0a570195000c87c721d1f03ab065082e4410820d810320801040d4208090538816843f020e8f0237c0d3400221c81034e811ba1d1f0aab010782fec05750f17833783c5c15560ac70e748140c17f602338374810ac04650f1787d083f04069a0011078b873a4153a029d0743809cc0cce02bb0593814a4151a0bc504238140c1d1e09d385c083584199f087700128269419820a950667811021d1f0e010de081aa4111e0b3b03dc874d40a5a0e8f0ee283d243a8a0575029f876e4179a09d28747c3e84174201e1034481c9413021d4902c28261418b20e8f025483304134a07c48423c09243c4a087705c082384108e088e8593c3394091a03450de0835d40a06057b055c81104152a01db0ea2801841d0a010b05c08138411c205a9020f82c9a03b7053f00ed814aa1e2f064b05c0835840ac20057053d8251416fe03bb867281234068a006101dd875121ba7060104608374c14a60f17061883454369a0325030c870a4044a0b4d0388819641d5e04e50fe480b6c0c9606f785c080c040d020aab01a6800440dee04ae816dc73a4053a068103378251c0bbe0a0f039381cac069a0aab06758060403a2030101d281ba41302012105c0822243f5a09710eb087694393a0da5016d81a4a1aa70cd906938725409a2079106c08354c193a1de104e8806640546070502c54107e37821d35052b838da05b70fc1029483654178a04a9044782cec0f7208a3829680d843c4a09010451838c4078a02db06c08107a05b706a1026880b6c18c20c9b0e12878043a8908a38d96874240f8a1d4500128228a1e2f0f1706bbc22441e220091058886c443e220d76878dc0eac1d850f178700819641dee0f138db8835c43a4a1fc90789404fe0d02001f009f81f6a1e270681000f83c3e09a202e106c0810040f920baf8250873840fb50ef7877b823ae07ca0d2103e887f240f3e0c2f83e4831ba1def0ef7051fc6e6438e20fd1045882fc43f92068101498354c3d020a3f04504387e1c021ee5075782a621def0ce9077b8093e0252062905148241a1def0f07077b438ce0d020362877bc38040c020ef70f7287f44397207c90340833fc3d020d810250838ca1def07c902ff8399e0efe0e67038d417fe3e620c7283d7c17640f5d0a538534871a418d204690434801a43f52049d06748294a1ba70dd301efc29a438d20c690234821a400d21fa9024e8196419d203de86e9c38041ba6089d0eb880d94064a022906b8874941fe200f1079881fc41e220eaf032c8320c0bfd0b5b836c80724399202cd061c87004180a1b0d0fa041eee199207ba82ffc7f240bfe001105ad82ffe025604d1051c80b841b020641020083084013a1d81073a808c40fc207b10e7082ffa0bff05ff0f0e42ffe1b9a09ed013a87c7410e2060101a083b0408c20f1d05ff870021ba70dd3077b87f24049e08b784488024416221b110f8881c44116e03108127c1964049e0c27075783f9403de0e1f03374309e144a0543061380862049f024f02a182864185e02188127c3abc049e0348877bc04a43b920eaf0d8e4374e122a0dd3077b823ac03e701290314828a438520c29021483724363a029503e48196403e508eb8fe480e6c0cb208eb034082eba11d70087050c81e5c0bfd01f380f9823aa07370891004882c4436221f1103888241a001f08c1015081c7407ea09a106c08190408020da10f408168410421da100e48003c073501238ff883db40c820da102d08268402450ef7877b83c2e11220091058886c443e2207110e8880a54120d047f823f824821def0659077b83c1e0d0209aa877bc7f241dee0eff8094828a438520c2902148352a1def0e01077b8021c1ee202b10e58804641c3204710512837c43ee21f3102f8813ee0f2e04fa877bc1864044a0b4d077b4374e1ba60d15030c870a41e060710877bc00441b7e01b3814181c6c03660a7086e9c38040c020dd30f7281db414520f0305884374e1ba601290314830a408521b1d032c83bdc1a971fc903e4800441a950ef7877983f221ba70dd30dcc871c41e061b1086e9c38040c020dd3077b83bfc07f702710130871841fea00910fe481f2406c604f701fd81c6a1dff0eff0486828641e070659004343bfe3f92001104a28380412c60f710158872c402320df10fb887cc40be20b7a877dc308416bf0d8103508328a07ff0601061080ffc16bd0ef781f2834843e22065903cf836fa059702cb03504374e125205ff03cf8374a1de70dd30dcc8265438e20fd10034830a40d5a0eef0d8881a040bfd0eef858f8224e053203910674839aa1ba70fa106708374c163a031d0e8e813e407da0c0d008e8224a1ba70dd30773c29a438d20c690434835de3f9207fa8529c1a0414a507fb84a28258a1ba7090b039dc04a40c520a29011482cfe3f920906845bc7f8408e5090783e48258e14a60e6701d54242e121605ff0731c320c10e20797067480eac0d020ca104108210401220b110731423ae035e08ea8485c6f04163e0e2704858109c0f92096306bd80e3c0b4e01a1021a87704120e0c4102aa822da12c709630269c3f9415321fc9026983b0a12c70ce903f9838ac0c22066f0381c26bc191d0427870083dc405621e19070c837c43e620543010c87f24084e07028485c6f043a6a09330485822ce39d204d383f98134c084d0b1f8de082b1c163e062b0459874d412c508b38de0822cc167e0881024081cec15b21dc1027082e0416df0ca5002b42cfe1a120827059f41cee16021d4102808060417f60981068481cec0901062b84f3829ec0c7508b3844782e0406020c8106b0813cc11020481053d822cc114d0e27834587a5207bf0681065d4093e03de05fe8221c110c079d0b67830882d9a11270ead068e8224a1d5f0915075741ebe0cea05628099c0a44026607ae85efc328410420d81020087a04384203cf067f411ce3f920c8e8715c2fb41c550437852c806bc086e047a8405c24a41016047305ef4394e3cf20e79022041a2e1c021b7105b883d141ae21d250308833a40d16)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f1006b815bc058900d787ce8035a18b70e0103008254418b602c5063d8116404021c010ff480b4418150c5b85e2838040c020fc1063d8116404021c0104f8805ac18b603d081a9c0d4c0ade0fc1016280d2c3e320c7b01a887c741245035387008180400ba1f9d0e40815bc058a1f19063d80d4404021c010ff483e740e1a035282b7c38040c020fc105e287c6418f6035106ba8080438020a8d04f880f420f5f0e01059083324089e07af00048246400fe053504a8815bc04020c8700e481144073a079d0dce87fe20c77063b0350874c415420d81032080104044202a10e5082e7405e208a106b9c15041a820d73059081a3c1d010d738700835cc04820461019082e9c12a20f21029082d040392020101ce827c40fee08c5028640ece3c9a03b3056382fec163e09a382a08328c0d420d810e50821ca0d1f0b21066481a3c1e42053504d180e7415e10b1f8de682c7c153a0ca30165825ba17f70a590e04806bc02461bcd038982c7c1cf20bfb05554048e0a820d4103478048a12df1bcd07dc82c7c1556018105fd826041cf20689022786e9417420f4900624192e122a1fe103258793405b6061103378278c1af6096f01f980e3a0c9700110671819bc17ea1bf504cb82794058a0d7b032582e040ac20b9f0041815cc1b8e0e7883f1c0b6c1af609e285bdc35d417cd05a7870083bcc0b4e012907b880ac4396201190f0c8386410d206190238837c43ee21f3102f8833a416f5057f84a2817fa16f707c905bd831cc002201af050c830843fe20d810320814440c6a057f0603c151c0431057f858f830da1de70e01053486dc416e203710eb880d94064a022906b88389c3f92090b0dec81f2418261e1d077982aac17f6029f824f82c64035e07bb014f830821827060100088063409a202e106c081004184207e106094242e0f920bc78300823040a820d4105d3872840b421d9d06c081904008206a10f4087fc407420d9d00d780f3c0db201c9023083ec41e3a0bc70e004169e19d20f17833f83c5c017706290514830a4120d0f17878b80a9e38d20c69003481fea1e2f0f17043880a9a024f0e010300800c43fa2016a8153c38040c020eb301538003e04c21c610e3880d8c0aef0c6102bb81a82054f0e01030082cec00621fd10e5c83f44054e013380b580a441b020ca101d5804ca054f03a90563800ec10ea0ef306c182a7403020bfb04c0876a40d120407059082e8414b20c090ee283d240e7f1fa1039f80a9a0077054106a0800ec079e055f04e08318438120cc9000782d04024e1e808007c0eac001e0b910120819040b420320859dc3bbc1675003b8250870841b0204010f408208407560e81001d82c8401750eef84608258c0c421bf10458815040b3e047b079080c84064605a106c0819040d4202590ff881dda167708c104b1838840c4204b50df882fc40b3a08b5021b82cec3a9a0eef056382aac153a018105fd826043cf20689022782e841e9204478dd287d1216770b3b0615c30ac1c2a0ca302cf8189c0d4207e1023d8360408020f21064c877841fc20d7504478111c09321f1904ce806740329052b86ba8223e19460efb053781a840fc20d810200808843bc20fe10447430ae0a520c2b05c08358414f600828615c13840d820ca3031381a841b02009d0f4e830ac0a560940859dc7b641ad60e1506518167c1df60a6f0350874c40fc2047b06c0819040802053501108778405e2003907f080ffc17020b3b032bc14ec3cf103ff870083e841ac20057043b87714134a0cc1006487d140a96016b00a2813ae0e6204ea8389c2c84199207128447c152c0ad10d6b8246835aa16770b3b044780c141a6a03ff032b40d2e091a02868759c3f94153202990759418ee1d8209c1004b87fa408c20a210001435ae17b60d43014340ffe067203fe8759c38041d6603ab06508208410820d810200801040d4208010fc0806bc1ad50443822182a021e2f091501c883c5c1516076f07008180416ce00310fe8807a4126603a9031d826bc069509338dfa8202a0c771bc106bd825bc0c76038f065480794034209330ee08169c086a090b02c142a2e38e20fd1073543c5e178a02db078b82a2c38e20fd10ea6818440cde0bf5070a835ec0afe064b05c08740418920531061681584180d0a8b83f982a2c075206110337803be01de0e9d03f181f7c04720859070082f7c0cc20449022080804006a047e8545c38040c020a8b001887f443972040d0ee6818440cde0e170171c2964079e02e302b442a2e0c22066f0545835ec0c960b8107118378a15170473033743c5e1e2e0a8b05e7c71c406c60bcf007b43c5e1af60f168545c18440cde03c382398753407520c8e8239c2fd41c2a06e50239403be1f82052906fa86e540e5a0d8106d0803bc07850e238124832941c45034b8308819ba0cff060104608396418620b45021883454369a04690e14808941d1e067f027240e1e070e0e00833fc7f840cfe034b054580b6e12520e2a8545c0d3400220a8b05fa8211c1e2f0b23032540d2e1c02034501a580d3400221bf503378067e08a60ca1042083604008206a10fc08067a0697096f04ef8292c0cdd096f86bd83b3a0cff0a4b0337819fc068a09df0dfa835ec069a093301c7812ce11ae0b6b85b5875120cff067f04948004417ea0ce504238192c072f057f0501c2e043a020c490298830b40ac20196833fc19fc0699084786bd833921517066f016fc114c1942084106c0801040d4202910fc080b7a1d1f0915074782a2c10e2084701a682c7c018f06e9015d872840b420d8103208134404b20b9101d58031a108f0929000883a1c0cce0273015d829bc0756066f054082484384a0b27067083f040a520ad7054682f14108e050305018349c15720a7b0ea28110418b21b6d074286e04072e09810444812cc0ef209710e4e80f1412021fa502f087b8214df04d1053780b8214070a03062c8358413020b81030a832240d120b3b05d0872a405aa0f6904b783d24094a034b0ea24280e1f420a030667c2e04199d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cb9078f818ac16de07a705c081ea40076087501e4876a419920af701c1877141b7e0cef867780eac3f420b9105038306c0c82039d0012872641e090c4386748180411820c43072c830c4168a0431068a86d34064a0619011282d341d1e069305ba813841702035303d14310e0c961b7505ba8026c09c20b8106b0821dc00ae0ba70ee280d4c18860ef3079b83cee3e5a1c71044743bce1c021b7105b8875c406ca0ef2879bc38040c020f33064dc00c43fa207d1064d43cce09ee0d210797c31ec3c9904f7870081804120e02610e30813da18870e0107b88046418860a18819bc3f04038a1ec500b2879941cca07c1076287f240fa50b6f827082e0416de04f283d3c3204175604f2863dc00440d1d0b2b834082caa069707c90601811ea06b71d5d066d4346e062201ef068d431fe10e20c7f0129413ae11ea1f050ea2813ac1d370ec9028c80eac19420b910410821041b0206410200801040d42029105ec86e5413621c99040087e0400220e9b01ad80d2c1aea00ad02bd832bc07b1035b87e082a3406b60575063d81e9a09d70e0107e0819bc03b700110693833cc09a20a390368836040c820da10650800e41da2072d00ed82a340aea0569027587ce203b70d7500ed435ee069a0d0505ba80b6c1af609df052580cda002f060d000b819ba1e5708c101f287a641d320d21070e81f443cda0f2b0ef241f8e19c60d7b0337827940fc60b4785fa879321e570ce307958357411ea03ad004d8310409c2098105c081a2415520b468795c19bc0fc61e4d000882fd413ca09b306bd41f8e1a0a07e281c3c6fd4070d001781d48005c1a0a0d7b04d743c8e1c020f230793c6dc416e21d7101b280c941de70ef30f0e43c8e1c02060103d18246c16bf027101308718438e20d21027bc3fd40abe04f6848dc246c17af07d106a14246e1c02088f07b880ac439621eed070c825b408e20a19050080044182e0c1f01a7830843fe203cf00bc836040c820c5f014886e543d020635065482c141f4208c107e087d040dfe0c39018282b9403921c1906e28246c170203010298827d4185a0d6102ae8158412ba09a5066081fdc0be60bc5079a82a3407a20d6905eb417ce18f204a902ba86d543ad2016a83fbc2c0402ba0fc503fb879721237074d048d817cc1d420c790eb4815d402d5088f846083c7c0c4204b507e882fc40b3a1d4d021b87d14111e0ca301a881cc41aea06a106c082d7a1e3f0e0103008241c00621fd1064dc04cc075107a3868a86d340c32022505a680d343a8a001105378199c07560d2680cdc14ec059203c9037480aec0a821ca102d0836040c8206a10f4082e440756019b04e0414ee1642053b040480bc41b0206410650828e4148203ab03d182a0201ef03ab0650836040d4200f6857bc7a2411d20cc9021f86ea408fe09cd01c18162c15ee066e82c5c32a407560ba1050381a2403121ba504c0816243f420b5b80c083624163503838790814d414b2052f076042f1e178e1bd901e482c6416420cc903dd80e0c101202f1072e836040c8200410610812843a620a41032e806bc16b502a382cf8328c08f606a10e9883c840a6a0d81032080bc40a761e7901e4822d40a8203228349c026c0b4d0c57870083dc405621cb1008c811c41be21f710f98817c418ad056384608241c1dde1bf1045a8167c0792047b0f3c814d419920563040480bc41b0206410110830843a6207768711c25b402da0906823fc2c0437820a9d05d081a240312098102c4806041b120aab01b6875b4062d0cef866482c840f4a1ba5067780a5e052e0a5c86e3c26040b120d090ecc82c6a17f70bfb01f9c14740bff1eed048342fee04ba0b7305fd824a412de05ff02bfc3bb40ff505ff82ff83804002207fb07b8804640afe0007866d82e041ac20877002b832941e921dc50621c310c0cb70c79032d828020bff0e010e7487174153a001103fd83dc405621cb1008c837c43ee205ff060b8026c1d260c210270802ac38320d8105c0831e4091a029102c081d9400ae0477061180f441e9204338219815d4000d096f870086dc416e20b1f84a28304a1de71ce9060942fee1c020bfb0db882dc406e208ad0f0e830bc16ea1ce907798127e031a0bc7026886f641b0203c90610806bc093d0bfb848383bb43e620a1905ba8230a16e70fc1073283b1416e603cf0250870841b02040102688300410420b3381d582cca16e70cbb01d5820840802080100d780d7a078f035101e341fde18ba05008347c1fec01621fcd0347873a41df60e8706518300c1d1606a10e98836040c820221042e877d405420b9d0178835cc379a0fb903d78394c079207f705f9c7c440f3e065905f941fde39ea07f7047a8026c09c20b8106b08015c10ee0ba705b98035a0fef0d43032541a3e18161cf503e481a3c13ca0d6b0162815bc0a570b8106a18015c00c2052b006242e9e11ea0b6e8347c1a3c19b605cf074941a3e1a860923837782e041ac20561053d82dfa18171f1103cf819640f920bf282b7c336c158503538f8283d2400ad0b5f87e0802743b021e9d0f8e808d403290e93847a83a4a185f0d0505634300e3d0208a106c08010404420c2105508300a076708c10e748241c1c4206210d88819640d02059f0e084131e118209750e4281a64035a04c702008188437e20b6d0e204000e0c021db90f58873443802000301d987fc21a8708c101f281b143d320e9906a187c440f3e065906174350e1a0a1f050f268031400220b5703e48350c16be022086a1c350c06a606a10e98836040c820c210ef0800e40a960dda81a9c38041d820c030ff487fc4040203b383208726418f5064b84608374c1dea05a701f2802840d8a1e99056283a643e420d2103e8802c43f9a045d0325877940766001104a2818ec06a500d78162835ac13c9035382cf83bec04e60627065181a843a6207e1002c836040c82040106d08088410ba1df5015087784013a1e9d05ce80bc41bc20fe10fa883ee40f5e0c5b069f819ba18b70e0103008316c06a600190e64808043802) (ReplayFast.packedGroup 6 0xe2b0405c22341692080b054c438ae1c560a99000b830bc1e6d00178e7483bda1c5709150ff0838ac026603a905ba8005a1c57013301d48341416ea0e2b078b819bc135e1f5d075581bbc007e08ab05c080e3c07921d010624814c4185a0edb00d080e043b5204df0fd08385c08871ba5022140ebe1356090682f7c37640bdd0b2b832c82caa06f7065901bd4281e0a3a0a0681bdc0dec19750b2b85958265438e2068101d780d2a16570b2b034083c3c02550b2b8340826ac16550d0f80948241a17f7091505a482fea06f70ef501bd42b5e111a0ad701128343c09c90ad7867482b5c1532029907f283aec19660bc5068386d643e1a0d1b066fc196419bd0d0782948341a196706c3038b83d64029a0d1b035fc19640d7d0ebb81f58346c0cb20eba856bc343c19f71c710ff0816da10170e010300800c43fa2080b067d4281e0fda060d0df68281a1def0c43077b82b6e101a0659079082964079e0f5f025080e841b0206410148872640ad203a906c18341415b60882877bc2ecc1dee04eb849483c7a1def0fc101d482dd41b06066f0560833fc17be1e810520873841b0206410200812840ae202e1077b83bd4185e0d05023f80f341106002507a4803fe01fe0d2b0fd043bde1622013f049081dcc1ded0bfb85fd8310e18860f038f5680fb4181a011d0ef683ab4158706ad059f4310e0c0208c107e08310c158604ad072c830c4168a0d150df686d340ada0325030c81f04044a0b4d0466810b404da082d06748204c1e0607110e7a830bc069a0871027582b5c151e0ce505c0815bc068a048d033780a1e07560ca1042083604008202910fc080a1a10271b750eae83a5c0e2207c9032c81a04095e0813065942b0e11820fc1056180f9401421f210690838740fa21e6d051687b1419d20f2f0dba82dd40d1e1e4c8797c3c0c3e221cf5061783cba158708c107e082b0c37320995071081884096a1c71030e83f4402da062d00e2833a40a9e065900438043e36ea034a82a7c6c4439ea0c2f0ea683a5c10e2000705478153c15ae0b81070a81b04021e056f0160832d43db203050246819bc00570ca90e5287d6410da039500154001e3e0a088e8015c1ac4005601948561c2b0c101a06590790814d4126a0a5901e7814bc09421c21001083604080200410148813441802082102108001c1ec70f5d07a94001e1c020f3305998001c17271b7105b880632000f000707ab80eac13560b9307afc2c44167d0b938700818041e3600310fe88183417260f5b82b480ea21eaf0e0107b880ac439621e19070c821c4182d00078700823d416ea0c7f07b8804643dda089100038286218ff0c7f054782e0406b607ed030683c6a18ff00910588831fa16670e0d0e76833b412da0b328799c3f0402ca031a8561c2b0c19d20f33074fc1fb40c1a03f28799c3f041e660e9f018dc79941cca0dbe874fc3a7c1c470e0d06768388a1d3f0e0107a983d2c1d3e1b7105b880d94063507db826880b841b02040102508738410e207da818dc1f24175e0f110e7a830bc09f70c130f0e42ebe0d020baf009543a7e1c020e9f07b880ac439620119070c837c43ee21f3102f8813ec0c9607c9018d822441a0a0a1900088319a06370ef5034080c6a09f71cf5027d822421d3f090704388021c1e3e0e9f058843d2e36ea1d5d047a82dd41e950f538506822b41e9f0eed048343d2e1c020cdb05c082a3c1e961b7105b880d94163d0f4b870083d2c1ee202b10e58838640f2e037687a5c1f241e3d0f33870083f040eba1d210138873b41eba0165079982dd41e6f07c9079b43cce1e66049b8e7a83d1a1e67064b043880d8c0d020091068283cca15870e0107e082d7406ba02ed0ec682b0c0eba1d21013881fb439da0f5d00b28126c1e8f0f0700484126e0936004f8438813da15870ac3062bc383419da096d048342b0e1c020fc105618315c36e20b7101b881474115a0e6503dd83c4409360b1f858f878720f770681009581344147202e106c081904080207c90178873840f760341058c83ec40792004f0dec4315e1f820c5706dfc3b14120d0c5782ff8241c1dda07c9062b42b0e1c02060107e0820c43dca0031077281834141a1e65004382c4409360ad705478153c075206e505c08043c15860dbf07a1c32d403d20ca901d5812343eb20ca101ca836040eca01b88621c73a418860f3f8706873b419da056d01a9c25b402da1e6d059f4310e18860ce907e080d4c095a0d150df686d34064a061903e080894169a0711032c81a04010e069382ef82dd406990353846083f0406a603e5005087c841a420e1d051687b143e220659034983cda06a70e0101a982fbe36e20b7106b883c440cb2068105f742ebe09a202e106c081004175d0353874780d4c1c670e33004840d4e06a604710448819640f2e037a81a9c0d4c07670fd101d940d4e1f8207d305068799416220659078f81a4e16ea00868747c1fb40c1a1eed01d94310e1dea0c4305bbc1fb40c1a051d0df6821ce3dda0a07830e83874167d0c4386218246e095a0f5d0506822b41dda062d051687f2412c50c43819b873d40a2a0c43047a836341a0a1f0506748380415ee0ef3048d82dbe0eba02710e388348409ed091b870082f5c111e0f710158872c402320e1902388280414320011060f8305c079e0c210ff8836040c8206a103b287a040c6a0ec104e08263412360b4f8ee282c140dfe1b5d00e482ed4194a0b4e857bc0c940f450c4383008230418860b5d01ae82bdc03370e590618810c4064a0619011282d3403350af787008180411820af705e3c6dc416e203710eb880d941ae21d2505e342bde1c020af7007bc09c438e20d21007b80d8a15ef0af7070c8289418ad0af7857b818ae3e5a0fd102b142bde11820af7036283a640fa20f33031582dbc140e0297806280a5c1cf203c90de68150412ea1c85043982ddc09c502978590833240f4a1ba5014b80f62140f0dc7053d83d2416b70ba10344806241302058905ad4371e18b20dc706cc42bde1c0206010483800c43fa2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16103c2817721ba70ce1062082774130205890eb08218403ba036105b580b020ba71bc10670813840d821edd0ee080e3c05810ba3847080d820adf0f15016e40e5e02160b81037742dae16c202dc808bc6f0419c207f9007080b7406c206dd008b40e3e0ff202dc8377c1b043dba037b03c043aae0ea21e50805bc230400e600b701a040b6e00e61f4086bdc0a043e7108478de08338418821c75036e8211a01cf06dd00734034e013a0edd06c0819043d020b9101d08034a108f1dc1016e8033a17d71c85044c419fe1a120c8104c082e040dba06c10337c0dec05810eaf852c82702188704f103a882bc206f70ce1056e80b7217f70fc105fd829a40a3a0ced019283994025a011d01bd42fee0c020fc105fd838340182060d063487994381a0c0d01bd42fee0c0208c107e082fec095a0e59061882d1408620d150df6815b408d206190e14808740f8202250f1682d343bda042d01368310c09ca0eaf0388873d419d20a4b0337829640cfe08f505ba8026c069a0c4104ac813843fc20beb00cbc260402420b81044686fd417ea06890e6e8769406021d01029880d14032e0ce4833fc19fc3b1a1fe105f582234108e034d06bd80b6c1d5609df037782e04071e02b386408068407020881015982daa108f09290dfa82fd4068a0ce5042380e5c0add066f856b819fc3b1a1fe1030580d343b12066f05d1835ec0ba50ad785ba8182c0699067f833f82b5c0cdd067f8446819fc070f1f05068287514070e034c8621c245419d20c43077a819640d020dd30257c0044095e0a7103d887d441b02040106d08088405c2005903e48094a1ba70fc101a680a2416ea066f0560821c419d60947039581c9c0dd203c906e9831ee3eea0cd30ea28354c1b290c43838882d2439ea0c43063d80d341a0a0b75056382aac0b4e053b8e748220c004a053b02638117c05910c7b8494831ec36ea08f5004d8310409c2098105c081a241ac20877053d82e9c004a0b7f05bdc0d1419ca048d05bd431ee00220c7b03378349c0b4e057b049183394091a034502b782a1e170200570438801840f45057b8e7483a1c0a7602bb01e480b221a4f0e010f82875141a4e0cf3051c81b440c820da1001c83b440af60731004c8080417721f3882bdc38040ad2057b0e6882a1a18f703ab0650836040d4208090538872040d3a09c1063d81f8e3e0a07a2863dc169c08cf020f023380f24144206e88257c7f24002204ae85fdc2fec18f60b3f849682bb41c5a0b3e863dc31ec002f08690fd48005a18f7035307e0831ec1e2f01c50f6283b14167d0c7b8439831ec06f60ac38f5682b0a18f70ead01bd42fee1f8207ed0e76871a402ca00dd01f680dee19d2037a800bc01a4167d037b81bd838ae143a020d048e81bb4055a1cad048340dee1c02037b044e86dc416e20f450eb880d9404520d710e9281a2c3d2a0e2b000b878740d020f1105fd81ade3e0a1e39035b80632002f0681000b83c4206f708c101bd80f940d8a1e99056283a643e420d2103e8828b408520c7b0ef283abc3e221cf5078b8793416ea1d89068280e4405b607e30308819bc13c60ecf054981aca1e2f0ce301e3828c41e2e088d0dfa82fd4058a09e503258026c1d260f2b01ad82e0413ea056102f74192e0c9604cf826786f340792001102b9839e2078f1f05006282d5c15020cc701108096418020d8103208100405220bd90e4c82004078e022306ed8337400050f2b865283caa1e2f03130337830be36ea03a6863dc245418f604bf8f88819640f3e04be863dc73d416920c43063d8793416ea0d050617811fc0c960f49014b40dee1c02060101bd809c404c21c610e38838ac0aef087102bb40dee1182037b0dcc838840c421bf107e8818b4185208b1078b8753416ea0b3b06d3c0e440c220da6859dc0a6405120ac10438810dc1806047b032c86c441a0a0563059d43c5e1252022b014c82cac1dea1cf505a4821c400220007078b8026c188204e104c082e040d120d61053d82e9c16fe0e17870b87b621e2f02a3078b4385e1ad60e148595c2cac3621022b8ff0808aa06f7037b07a7c28341e9d037b81bd824541c2e0f230700804a41ee202b106f887cc40c220c72870bc38043dca0f238308838aa06f70e01030080dec3dca1fd10e5c828a415320e2b009380ea405120b75062182aac0d0203ab05888328417221cf50682830bc1b020641023f8220c17b21c99001283d2411870f050f8c87e84073a0951036d4049e07560ca106c080a44024d037b868780dec11860b4f810c8241a11870907070083dc405621cb1008c837c43ee21f3102f88230c18cf1cf503cb4230e11860c3b85a481e5a11870c4303cb83bd411860a19000882514187608f505fd430ee18760d8d0f8282804165e0c67060b830843fe20c1f06c0819040d4207650f40818d413820ec104c682d3c1e450b2f830083f041e820f21029a80f3c09ba052f02508008413820ec106c08010408c2029102c082b3408421c01059781ac43f220e09046e805aa06f70e01071583dc405621cb10f988086406f608910e7a82d24188608c30455c286400220945062f80f3c0042004102108305a11870b7506828230a18e70219063980dec11210c738e7a831cc0ebf088d0f868053438320c79051881d7a18e71fe1026f8286416ea0d050325831cc115605eb81e4805e40a8e051105708360408020c21025081f840f621ce100d780f3c138205eb07604137e0022085902888354415c2076106c081904080200410610812841ea2003903f081ec439c21b6101e78312a1c570a07071583cde1c1a1ced06768241a1c570e0107e0838ac36e20b710eb880d940452091d0732804b4023a068b0f4a83cdc0fb70f11032c81f6c003d0f37858f8005e1a0a0bfa8715c38ac1def00dd0e068241a1c570fc1071583b0e02ca1e650761438ae1c560e1f850e80834120d0e2b870081804075e00310fe8872e40eda0a0d051483034081a1dcd071582c440cb20eaf070f8077c10e20ef680efc2234051201de8715c3bd439ea) (ReplayFast.packedGroup 6 0x34105a086e0419c20fc10053815bc12490feb8670822041a120c8104c082e040aca06dd047082cd41fcf056f01b043f8e3782028500068220414f20d0904c0815921f4705a307d14236e19c206c10f6e80e3c0651012b8670834240cfe098105b0804aa113f0b0107ef8174c0ec60b810dd683204113e0881046d81b54036e0ee087efc6f04050a1b8500b343e8e37820dd30ee040c0e3782030305c082dac1f020a09044086d241b12012102c483b5403120fa28181c3204387a0561044080c0c12c10fdb85ee80ca2113f0b0107d080c0419021c3d02b0820dc0a02088104b081194113d0f9780a1819e2022f1bc1008b83e5c17020c8100338120411b2036100b8803a402420589059e87da404d50f978670823843dba0f968429c6f04106e083305c0822041f020b6a87e9c338405ba08cf836e8233c3fb908db8de082204067a096103448260411b5017f845c806143a7a0328813dc2c0437821d6100b8823841302012105c08060418820ed50640815841102048104b08227c0a020ad90ee0874240607088503ee42dfe09020d0904c086c940a120b7e83dfc34f41f1d021385ee83f1411290b6b8670823840d821edd01b082dac0651089f8ea0804040fb90fd7858086f0419c20fd7028a8208c113d011b808d80ca210471bc10440812043a8206390ee08136404d7053d019443f5e3782049707eb41d6e0eb608c08437c2c04378206dd0f6e8077413020b8102c483424060209dd04408120410dd08478de0831041d26084683ffc38040c020fc1001887f4439720ee50634808343cca1c0d060681034127a07ff054c809ac10460213068282c440f7e02050181409ae169204b9003c82c440dca01e903df809ac1076027b02c880d0417c2017f07e94208e10461cf5058881ecc0b220852841dc73641db202468411c208c16821e810e708360408021de10ec087a7419420fe10220827141076084e87ebc22040dde0f8102e9420ee004a1e3d0328820ec1c0a090507e081b94046a004504c68150410ea00cf05c0820dc040a0b108067c6f0419c204e103a6823840d821edd016e83c5417ba00cf01b083dfc3b81075b82208328410420d81020087a043842075a87e9c2304027a01910e6243f3e112a048104c283f2e13020d0887e3c0e0403420f730ee04055e06821ce10200830440b221e3d00ab4169e16020fa104408342436920c8104c08048417020181062c87c541c7a08e102808330406c205a700a441e4e16020fa1067087a240a02060f07fc80b741712079287e1c7a240f260fbf83fc80d2a0f0f0b0107d081be412620e1103c3820d40c7901b78de08019c3b820c4104ee826040b12086100ee81e04036e02c087ddc11840a1901b780db833821f6f1f79051e824c21f5f0b010de083e8419c205d305c086eb41902023d0e1e81584010e0481044082b6409b21b090eda83b8405820d590430823241302012102b2809e40dba1b79016e830f4166a0faf07d9c258439521d0503ee43ebe19c2043d041e82b540fb10fab81e781d6a036f0cf5016e823e412c10fa7846087a0439c20d8102008128418221f4104088164418e20fa70742805e4036e1dd487d3c28041eca01b78e6c807ea0ce70b21033980d0415a201b70f4040bfe118206c50f4c87c44099a0659017f4175e0cb205d701a043e8e0fba09608563c35d40d49071b838d820440b220791056340b5e1c0202210150872841942044104228082404020241016b43e7e09321f1887cdc3c8c05810f8f867081b74007a0f8e81a5c0d2c19c10f97816e87a8406c10f9386b480f420d3708c102fa834e40d35067b8250819ea1f1f05dd016e43e2e19c20d0904c0871d40dba038f075043e1e3782018101808260417021d61037783e0e370a036087bfc6f0419c21b8507bdc3c8c06510f77878a80d821ee70b010670838e4016e0501031c822041a12067f04c082f7402550f6f8de08338411b21ea107b5c12041d770ebb068443d9e1ece0b0082e5c180403fe00df05a087004035e08a10f60801040b950f678fee87b7402420b8107ee80c040a0205c68043c036c0a9f07dd00854168e378205d302d140b6e0ab2062501fbc115437b9016784408059c0ddd00b7867080c040cde0b8105ee80d2a09c7059101f08360419321de1024c81a62025f0e0107b880ac4025e021880c3c23040d8a1e990f88819640d021c8504ba87254030e04e28249c0234015d04db858083e8419c21e890ec48136c09260500859dc106c12320537829b806ba0927049300808342436920c8106c4819fc1302012105c08162403aa0565013c86c9418b206dd0f1081ea411c20189053c8240416761f8901b080324375202dd066082e24002a0b290e944125e1a120c8106c48260417020589062c81b740d820189024b4114e08a600ae827fc32240b92048904c082e0411120c59036e81b04179204968261c3e843b3204c3027f404be0c221fe1009782162057f08d50f004136e3b121bc100c080c0413020b810684813840dde04da8261c06040602066f04c082e040d121edd059d40bbe124202ef02614125e1f420b49016082cec092d007384608328410420d81020087a0438420073015f802da012f060104608037c38020097035082a8407ee0d810020813c4094208a1016d41a3e19820f2f8129872a21a370fa10670836a41a32042f816e833043dba042e8787c33841e1e03008205c28240a5a040a8491c798405ba0923060a431ce18e606ee8659c2e043db90ebb84c0804ae0dba02dc8787c2e0406971edd016e431ce170205c88791c2f7405b90b3b8670872a4000708f9016e4376e0cfe0480816bc0b5c1c01022383c0817be01ce02dc8795c0b041d2708b90ee04192e37820ce1039a80f740d671dc10549c0b7413ba0ecf82c48077212470981036e42dfe1e721ddc8337c06040602098105c0821843dba066e85d3c2c041f42038d05c68140419821fd90f52872940f0a07d90e9480f2414f104c78208879420b4f06c9062e83772158f1cd902204094e1f42)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc9030086f0411820fc1066c825dc3eaa0f15049282cd401be01ff0e00875e413d6037902eb83e9416421f6501a087a0414820d810320832643bc204a1017881a943e321f41062183d5409320d41016b427ae126206f9079a877140c7a1c95039e80f841b020c990ef083e7a006f0b55045e824c20e970fc102948279c10de074b01c080794006e0361019c827ac038a1ec5073281f041d8a04250051833a410e200be84f5c338401460639044086d241902012105c082ea4164a06c104f5803ac141202dd043283dca01d70b01071880ca415f2055502ea824c41ee500bf87e0818e411020d0904c083e1412be09250f2c87d5413d60915005f83654178a00ea805fc6e54017e1d948075c3f040146063904408342413020f8502c282614095200eb04af8249201d70fa10670827343cb21f55043282d8411520495066082a540f6600eb03ad81044040a1c9487b9c3dcc0a2a1ce907e583c5407b6040b0fe48017c012a1f2d04ca871c41fa208b105f880a4c116a031f01134102e37820fa10faa83c5407b61fc9031c822041a121b4906408260402420b8102b281614130a1f150dbc805a416d60b35065a80de40bae040b04df8125402ba0cc100a482a54384a005f04bd8023c030e1bcc84bdc180411820e590218825ea011f0e01004781f3c01d60541033d8050c06460f9680a1c050c1ba9067b858880c8c03d100eb846087d0401d6067a8191c10441f6203410f40829041b020641015080c8c0ae20eab012041f3e10ea01430d9e427ae37820fcb078a80f6c0c720881068486d2419020981009082e040aca1b7900b482cd413d6012b05b5873a4196a0379050483b340bae004b04f9827ec0686029504df807ac09de07cf01f182a64012e00e480e3c31c43ca1074b8240834241902098105c081614130a0769047080d840672074b047d83f2c19c20b6105b580614141204a883a5c3f04038a1ec500b2879941cca07c10762810940e960f2507e083f2c038d074b848a823ec0e9600a381ed83f2a0e970ce1004a81d2c1c020fa10460833841f820495066082a5412ee00a2847dc23ec19c1086f836e821bc13020381038743f2e19c20fcb07b54267e1e6a0cc087e5c3f2c19c10303858083e8419c20fc10181807143d8a01650f32839940f820ec506748267c174609e700198029c017a1ca904b0874141982027b006c80d8416c20207028080e041f9d0ba387e083a94014e0b010de083e8419c20fc105d181a240352056105e4806241302012105c0822240b12018102b28316436f208e10244836240a0203610440812043f8a1fd90f52821941e2a1f3d044282de4124a0b3500928251403fe0415006f83c94035e09830660874641ed20f3d02ac8106c1f490ba387e082e8c087a02ef0e5480c6414620f2485d1c2c041f420ce107e0820cc110204810e8482214024a0415079282e8c3a321ca905d0821941b520e1101b080bdc11c21ea505c0817241ed10ba387d08338419820c5904c087584172a036103ee8219412c1083386708320410660b81043282e8a05df0fa10232810f404f602ef01b04267e0c72088106848320413020b81036e8238406c20ce107e0825dc133d030386708153c060606390440834241902098105c081b74102a0853842980b720a37051b002d814da0a470e01029182cec0401093b849d8270c0385054f84878153c06c2063900958220213870303031c822041a120c8104c082e040dba08e1040a80d84025609770429c214c087a0b6b044383b34138503038de08210c014e0853021e809ec060603610e8480f741e2a0881068486d2419020981009082e040aca1b250f6a86de43c42016905b582cd41202037907668175c057d0fcb81c0821bc05b900a7875d83384014e02dd044281b741f9608808105c269406050ebb8670874241d76088084cdc3aec19c1084387d081194108608538de08338410a60865047c80d8411c200e905c08162419021f69044083e040651054f858086f041f420ce104878135c06c2050100958220409021d0907c08221401020381037782e04387a0d6502a78266a03870b0107e0807143d8a01650f32839940f820ec506748070c06c21d6100b8823841302012105c08060404f206dd076a8320411020481031c87424110a1d69028081f241f420ce107e0825dc0a9e0465054a820dc0416083d030782494390a098684bbc0b7419c101c380e1818e43a12088504a2825dc014d098784ba8261a014f0fa1067080b74108606dd0f6e8119413020b8105ca8153a12ef0fc1078a802bc1249084385808338405ba06dd0fee87b741302012105c08342438ca03010017820dc09020843007c4070e19c20fc1044083424130206dd00e1828c41e4a0887047dc219405b901c3867080b7405df0fc10faa83c54124a097504908134405c200bf86c081004194204a10e70802fa077f060107d0833841f82073d01df8032400c202dd0660812a416c20f15043282494395200df006c8700411520ea504ba875e405dd093b849d822041a121b4906408260402420b8102b281b7417521b7900b48238406c2033907008070c1f8208fb04bb807143d8a1e6503e083b1419d2087106708029c05ba0fc10faa83c54048e0925010283d5409c5095f82b7833820baf0fa10f4480b6a12ef012b0e74833a412ed0fef867080b741e2a0b3507f786cf212ef0977030c811c4144a05d684bbc230412ee06c50260834840fa202ff04088371407c20c1106c081004184207e105908257c1cf1097784bb8180411820e5902188089416d60ce1076680b741e2a072b059a820440b22020507f7819cc059109778300825dc19c202dd0faa8091c09620856847dc3f04162207110f8886c44084a00910095873a43f920fd5047d83fac16d60fef8de083e843d12037907f780fdc0ab105d7867082dac141202dd063c87d540bae0dc5059083fbc02f1095f84af83fbe37820ce101bc80b740c4a0f15059a4029e1f8201c50f6281f041d8a1fc904a780f8418220d8102008328439c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8db0faa832d412fd089b83aa807d41136063d0742836f40b7a0148844dc3e8408ca1d05011dc6ed41ed1097f87d08273c1f6203410f40829041b02064102b8879443b8a01fb00fa82714133d07bf8580814143a820f39028082b641f170b010f4480d2c1f1608db03fc80b6404aa03f903da83da40a92025304de81efa0ce70b01030082304186204310388833940cb2072b033980d14040602c901a5825fc0ff21d41028082b641d42098d016c810ac0dd2023b05a0425fe16020e8501a581fe412fe07550029814040b8e0b3484bfc07d43b8a0cd90e4a4014e3d120755079a83de437ba0065061e419ce0eb20591040887364087206730ea283a140591058787b780d820baf05d702c3424ee0c021bc10460874d41a6a093b0da083d040cb20f21029a824d414b208710029825fc1fbe062f044d822ec10a6007b05158000c01f60d2101058779200071d71010587a5214571e1901058086201f706010de083e84118200fb0472813941fca1f4102508708400420d8102008010409a20bd906008208408421c0105158771400060881031c82214050a0f59042180cfa14571bc107d0828ac36b2086f07eb835a40c72028500a28210c145d00fb87008180411820fc10105803ea00f70e01041887b940fa2007b0fd08128438420d81020082f64104206e68429c742411020d09064082604170206dd040a8214a0dcf1bc107d081b6c0dce1dc5056881104138a0cc10001822040c72028504214000e1a120c8106c48260417020589036e81b04031200028105c082c105e0a1e8429c3384106a08528001c3384020e09610001820cc05b9082f830086f041f4208c106b4818e43a120f81044280a1410860cc104e2820bc008608c1041787d0409421c2106c08100409a20bd906008208404b609bb0ee280bdc0215020b8de083e8410de0fd7031c87424050a08430105833021faf0ce104408320417020815036083dfc10a5062f828a818bc18b2066506b0836641302012105c0816241a121d6100de821843d0a04e10ecc822041fae04808317c18bc1a120c81044382604170206dd047081b04000608fb01b04000e37820ce10dc28000c0651062f8de083e8411020481031c83e04110a02850421818ba1fbf0fdf02a74014e1f8201c50f62805943cca0e6503e083b14084a03cf0250870841b020401026883004104200530e84820d411020d090da4832041b120981009082e040b121b2502c28261418b206dd0f1082384031203bf01b0424ee37820ce1049d802d4086a02850dc2820d4001a013507f1822041a121b490640802241b120981009082e041112058900ea809e41caa058503b4831640dba003d032a82c941daa0815036081224031202dd0faa8239c122a1fc904a2833841f8202ff006d81f0401be0329047c8221a01bf0fc10192818640f8202250388875141efe0a1106728037c0e560345021c81d64102102ff867083f043d8a0e7907bf80ca4142209e5047c8221c164200df0f8880b140eb202fe806dc230419c200db07bf80ca414220305047c82e240f1e0887002f823dc01be058f003983884096a0063045a401ce125e078301e9424be125e0b110372876a410ea1fa103d9801cc0e35092f8319824bc3d7a03a304bc4036e1f8201c5073283b141f4a0d2507e082ba40f6600db02128253c090e052903c58365411820b2101a087a0414820d810320812840ae206eb0fa04121e1f820a11075281d64024a00df849881be41e6a063c8069c38040c0208c100698037c1a821c0105a08154412d21e810068836041b421ca10ec0812843ea207010fa08720418e20ebd0e4a801140ca2019d0d8c87c7201b70fa10f448221c087a0cc1006d8746417420e11017480d543eb108e787e08239c1efe01650f3281f041f4a0f25035e828c41f820487030081e3c174a097305a04239e1f820a110473807143d8a0e6503e083b141d4a0fa5079281af414620fa107e08055c0faa04150212804940df21cc10660810f439520abd01294055e1f820157021283e84157a0239009d81be439820cc10129810f43951013b87e0804ec024901578123812c402ae04f104934239e11ce0fde87d9c3ecc1f41093b849d80c0c0e96003704df8164c110a0a0904408059c1a121b4904c0804840b0a0ba9015282c941daa0a1103c3426fe137e0783033b824dc03fe09ef0dea8706419ca09e50487407fe0e221f11078882244121f09450fe486f04121e0f810440834241902098105c081b7411c201fe8487c6f041f420ce10f448243c0a2a08cf04bb80d843ac201710470803a41302012105c0816243a920c4102b2809e40ed21b7900b4832043ed2086b0440812040652035905bc80e241712060f016d4233e19c206dd0467826043ac20861008d4243e121e078101b082184130206dd04bb427be0eb2074501a2831e4058a1fc904a286f0413de0f810440834241902098105c081b7411c2012b01b0427be16d60b810640822043a121b45066c827bc18e2045680ffc25dc06c109bf84428282411020c81017bc2e0416d50977858086f04025608810240818e43a120f81044282de40f06067704bb80bdc3d4a09370670815bc137e0fa10f44814540dde078105c08218411921d6502e48260402421ca50e44815941caa1b79032a805a412920b35057480af400ca05590e5e425de19c203dd016e426fe1f420ce10f4480b7416c203290430823241302012102b286de402d202db859a80b6c07a5012b8de0833841a121b490640804ac1302012105c0814540aca1b7900b480b7416d60f15065a80de414120b3502eb826fc0f0603d3033b400de160206010de083e8419c20fc100e287b1402ca1e65073281f041d8a0425075281f540eb20f2500928221411020d090da4832041302012105c0806040aca0585036e87c5436f20b2500b483b5411c20a1101b080ce4006e087104bb81404012a07550674824c403ea03790ee28052405ba0cbd078a818f4124a073d006f807fc19b21c01025e8218c0317018b0e4a425de3f8a) (ReplayFast.packedGroup 6 0xfd90ee08722412b209b506e98048411120435013283ad4174e1d11043dc350412ea087a8519c26041f1d08bb858086f0439d20515045d8220409020d690eb4828cc0342086f01c087704188204e104c082e04037a08610180814043a8209db8670814f41ef50a338de083384146602cf04748276c123e02c705238293c13021d6101b0823641e2a06b28523c045c148d0957870083dc402321c19063c828040872075904ab4247e016a04350742833a4123e061707e68380416021bc106708291c09b20ad90eda809ac130201810db4809e40dba003d028080b74012a0fbb05d28092c36220091044881d0e0e86056b0100823fc00320eae8125c196437820fa10670872d409b20ad90eda809ac13021b69013c831640dba003d016e87d541f760ba505be83304152a024b063c87ba41f4d024b81258201a04d701bd0430809aa100f1f550403871c417ca093703d98143e107605908403c18041182080701948236c10c20b8104c0808f404f2003d07dd82e9416821e810520873841b0206410200830840942057101708143c38021f4103be80aba100f08c1065a814f4037a09810db4809e4007a0fbb05d282d043d020a410e70836040c8204010610812840ae202e1028787d04055f041101574185e0e220ce501a2819640eb2061684edc2c0437820ce105e2814143a8209db026c8236436120ad90eda8045c00ce080707b381404016a0b81065a807443b3202dd0394875f4024205890faa839f41b320ce907dd8247c174a0183070083e841f760ba505be83304152a072f0ef887dc4179a0fa70d888006411fe056b075743eee1f4207d902ee86df415a909db858086f041f420ce10ee08310412b204e104ee8260402420b8102c48758410c2026501808358403ba05010fe28257c06c2060f005a82e9405ba1f5505c482df406520cc1065a82a54123e0ce903978060e0c0208c1061882d140e220ce5032c8336416821f1900c187a020e5f0e01039780ac402321e190448870640cb20cd905a087a0414820d8103208308413b60b9d00d783eea0e5f08c10397871c401220be503f28196419b20b4103d9872543d020c7101b541cbe1f4e1b1105ea835140e86072f028d813440e0a0ab904828360413a205d087d3c196416821e810e708360408020c21064c87784194204a10170876541822050f0220823041f820fa70fa08365439b21c95063881264109d02cf8de083384059e092f008b87704188209dd04c0816243ac201dd07f340b3e378202cf026c8045c065e03290430823241302012100c0838f400260ddc8167c6f0419c21dc1062082564136a09dd04c080484111205890eb0806f410c20db5013287a141d6a01dd053c83f9c19c20435029e80b3a146708c10fe4828cc147605d7005a810d41fa6094704978259c1446065905218254a065f032f029e8004c004e01bc8497c1414125e06330033424be37821dc10620826040cfa092e87e9c6f041d0a0fd30ea0808ec00a61dc1003382e0411b50053858083e84188204e104da826041702088900da829940ef20c890698831f4172a0301029883ad40a020a11059a87a9400a60f690108874140c79023b858086f0419c2052d03da808ec3b820c4104ac8138413ba0981009082e040b120c8902da8719406fa03010017807740a0202dd0f5281d4c1ed205dd0129826f204770b0107d086c2415b20067028082e04030201d10d94875f40696098100908322438ca075302ee826f43e4a025307b441d4e1f421e89069e8094c1d1a0f6887e9c2c0437820fa10f4483f4c0a7a01bd059e835f40afa0981009082e0411120c4102b2831d412fa1bad00be831b43cfa1dc1059a83b840ea60ad906ac82d6404750fd3858086f041f421e8907e98136415b208db019482e0410c208c9018087ed40b9209810090814040aca1b7900b481c241ab20b59059a808ee187a1bdd023281e8404750fd3858086f041f420ce10f44877041fa60c4104ac81384136a0981009082e0411121eb503bc8218418fa1ed1073e873743a020eb5077080ca41e720b35036a81c241ab208f901ac830f438921bdd023282da214871bc10521877041882095904c0804840cfa01bd043087a14125e02d301e9814f40bed092f82828377214871bc1026c8290c00ce05050319c2e0414fa0ddc8521c290c00260181018082604170201bd029e8236a1487032f01948232402420e3d06ee40cbe0a7a0ddd013e8162438f905d78de081d3c0bae03610eb082604188201170ee04175e37820ce1019c823643b820c4104ac826d413ba09810090822240b1201b500de8218418fa1e85075a80774166a08970194832d40bae032f04a3814f40a0a02dd0faa8290c0c660659049783e7c139e028103a8825e21f3f09cf07d880d043d020a4106c08190419321de102b88794418e2047d07cf422ee37820d090da48320401120981009082e041112018100ea8310438ea1b6902b2809e4364a0509063a81614130a0c590e3c806940dba003d0f8a82ad43daa1b790f10838f4164a0b3d043e805a41daa08e10360812243b821cb50423828443f920117005a810d400f608bb0519828ec0c0205870ff2871c40122065903df825fc06950847858083384034208b90194814f4022e0f6f016e8211c042605c70280875040eaa0f8b02d3816f41d0a007d05bf8289c0ce6017e85bfc6ef416fd0f8b8129812541ed10a2787d083384198205a7062e801f43f7a1e5d07de822540ce70ad5041e82fe204270b0107d082cd40f7a06d5010983f141ef20c950dde86d54198209010e9e82ef4077a0f690f5481e843b7a0c3d06ee4161e14221fc9003d822ec14660117005a810d40b0e022503394161e0c0208c102c38289a11771b3507df8171c1136036082c3c2c041f420ce102c3802d4086a0673045d8214c0a5a053d016e8226c15b205c7075082cd40c66025507428014c1ed20f39012983e2c19821d0500fa4226e160205010ea08226a11770659045d801ee0a7a085387df80ca211770ce103df80b7412ff))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1101d0834140c821c99018a8212a15470aa3053b81b7c04ee065901e782c4407421c2106828190408021c99018a82084088209c50425c212c15a60ce0813bc09dc0c6e061f04e280e4c07220acf058882b8c02270ce10ef083904022606e50569c2b4c106e0b81036087b741f350393854c82aac0cde00b7026180e4a0c3f04410650836040a22061f054c82aac09860aba813bc09dc034e0aca813bc76341a0a1f7503ff809da034f01a7024bc6f04092e04ff054f8220409020b81027081b040dde0abe8551c2a54154606e504d3802dc148a018f052c80f3c0b460ab280c7c063c162202e7012880ea41a0a039706f08190414720a41054086ee40f321fa101a0828c415320497055743a4e37820c8902e48260417020c41036081bbc05820ecd074942a8e134e0a45058080b9c04a203a902d18063c16220d05055180e5c1bc20641051c829041502079901a0828c4153204c3055342a8e1a0a039706f08190414720a41054086ee40f321fa101a082a8c092e04ff0440829fc0d8206ef054b4296e37820ce1062c8358413020b810430813843dba06ef01608227e1d9a038f81c7877020b47065901e782c4409420d0506c081d94072f01b90484832d43b8a039683b1c6f040ec605d305c080c04375a0c81044081204036e05a3058086f04113e0a5b0009813641dc202c103848232402420e3d07d783772117f073304a2822fa0b47036102d181a8a117f0b010de0806ac162207110f8886c441e220091044880c44117e086f02118197c3b820c4104ac813841302012105c0834241b6a0e7d013280df40602048100f280e040a02009500f5833a412bd01eb8fe4807ac1c020ce1016e82f741652074305d283eea117f0bd5045f82c0437820f6f003387704188209590270827741302012105c0816241a120c15043080994060201dd0440812043a8205010fe2833a4122e0ce1030780b740f260b8901604019e00ce0b81040a81b041f8605d287b7c3dbc37821dc104ee8162403ba0a3704afc257c03d50a37814a8257c3a2101ab832c806ac178a0423051b80c9409ca05c30672428de1c020a37017d829ac19d2063e82e1c1f5405f504238de08217c00d60d0906408260417020c41040a81b040ba60422831fc2c043782063f0ee08310412b204e104ee8260402420b8102c4834243ac20c15043087b4404ca01590f4280c0403ba08810240801ac0a0a1d4102e18064c005e0501046f87f141fb209cf0fbc80ca40f02089701c480d843eaa00b503c981ecc0faa0be503728124a0f670601054c83f9411ca1cd503d9835040a8200d3027e8172a139f09cf0dac8239419b208c1067081ecc392a02dd063887d540aa509cf83ea82f940dca09cf07b24124e092603d484e7c33843d1209cf016e879840582049305c481f6407a909cf84af87964112e1f5501948273c196a02810533418fe396a006705c0820540d8205d3031f8045c016a079b02e18064c14be034b074287d5411b60cb505318299c11c90a6383ea83d9414cf0a6700e3c23043d020a4106c081904094205710fa083ec4038d0a5f83008297c0faa1dd505f281b94164203410f408290439c20d81032081004184202a10178808c438020675000482bc41f720e01046d8298a14bf0e01030082a641fca00e5059080d043d020a4106c081904184202f1073a808c43802067505788236c14bd063f8fbc8214a05f702fb0674818fc0f960225048941f2e0f9607ef04ff4244e1faa0b010de08244c3d12006705c0820543cc205d282d7c16bc1c2907ef8de08141411020d0906408260417020c41040a8174c3b8208db03f7406ae118201ab01a38380412860ce907008230403c601770670821bc0bf605d3005b82e041902088102408229c18820981043083e6a0bf70e01058086f040bf60981068487584142a01bd04308220409020d6900d08079407021dc104ac81384136a012105c0822241b6a0e7d01328769406020531075a805d40a0204a9004a804040e120b5904ad8222c13e6070b068887ba413b60ce1059480f8c0ade0fa101b0823fc174a073903ec829e411fa0ad5007e8100c36fa050e8385c23941eb20fe5021c81ecc392a002504ed82ca40e16036107d0823fc174a0d410e6a81ce40fb20a79047e82b5401fa04030287c14b41151070b8670823fc1a82056f0e6a41cce1c020601048a81ccc10621ee50fe8872e401820fd103e882c440cb20945038587f240f66050f00af814540ca5050f837281e0c0a1d06538de08194c13ce086f02e3812041a121b490640802241302012105c082224030201d50620871d436d20565013c86c94130a003d055a86de43c420e3d059e821f40d8204890423877020b8f1bc100d0877041882098100de8218413b5070b858086f0411820ce105e281c2c0a2a1fc9039581e2c0b8e0b8101808320400ce08810240877040a0a1d4104ac827743f42050100908162407021fd907ec8099403ba08f30372821d419b2095f03ec87254174a0c71016e82d043eaa092a82e3c6f0411820ce10fbe83ca409c2074d063283df40e520a7d06be81b043dba1d7d0ee08045c086a08f3043a83efc0b8e02dd0faa8226c110204810282806843f4206e5066c8725418e20552844dc34243692008904c080484111201810db486c9418ea058504c2831643e2a1e210592821f41daa0489042382844113507338460822ec0e65070b82e982e0406020c8102e4822040e16048080afc2c040ba600b705c087ca419021fb502e4822040902015e845dc2c0437820fa10670822ec0ba60b81018086eb43e520c81003a87ed40b920d610440812043ad2070b03f381b3c0a020ee10fe282b6407021ea507ec87704394a1c8904ac826d413ba0dd304a48048411120589021a83a1419820265075a80774174e02dd04e2833a414761f5504a28247c0cb208e304b380e2c0856018281c5c0e2c048e052303ac821ea0a47052306ea421ee10f603d4848fc1c4436221d11048f825d406dd091f858086f040fce06cf028082b643d4a) (ReplayFast.packedGroup 6 0xf2f806483cba1a2f094502a0806ec13810f87818082e04069605d3078a83e1a15df038f057740c3e3782036107bf80c3a022f0e85008b41a5e1182069707e08322c1a2d0c4787d08020c017a080303c2820da025f0fa105ee802f411521ca9006c820da09870e010300800c43fa21cb9077287034181a0aa3820682a8a19170c8b051882f8a076f1e810e708360408020c2107f080eda189f006f0ee04011e1462004687cdc33843e1a0f9a86edc33841e460dda8327c341414ed059782cb83802085f0fa1067087304085d0a9f827f82a7c170206c10160831ae17ba034a849fc145414b6093f044f831aa0b2f0f710158872c402320df10fb8817c40cc5089f8180819bc170204e10f6e8227c0ddd0c63834380d3c3b1a0d8d02c6805e4182e0c5f03358307c18421ff10654827541b0206410350813440b021e81031a83b04138203c504c681e5c16020fa1046087a243e0a0c630580833841f62047700e481ac418f20ba5065a80e3c0f020b81043080c040b92053104fa8358413020597013c81b74007a07d9016e82cb4100605010508876b40eaa09308331c198c1896064e8331c198c189e00110625c3f540d0d0c4f850c8313c11220659061981a1c0f860219042c814441aa20ae103b0836040c8204010020830841ea2003903f081ec439c21b61062541f0e15560515018082e04127d0c4f862781a1c0f860515026182aaa0f870219042c814441aa20ae103b081f0c1b020641020080104184204a107a8800e40fc207b10e7086d84079e0ec104e080d040c0208c1061c873243e821c010f388064409e20ab100978311a0fff1bc1027081ffa127f04e1036087b74127e06ee861fc2fac020e0c3e8331c3f540d0e001100d78286418421ff106c0819040b0206350331805e416a60aab03cb81f1c186d071f8448802340357073300d54214e37820d35023087704010a0cb5042941a1e183e03cf0343822340e3e0219002381d9a0d0f0687050c8151c0432096b077a810ea0a8f054702888360418420c16821dc2454182e0c210ff8810841b020641002081a8405220e710538816040eca1b950f40818d4062a002104e083b04087603cf01e28118402f208c10e648303c026e09d5065480f241fde1f41037f87d5418720b0d05728072439021c1901a582d2a1fdf1bc107e083ec40d6201c9065a80ee436ba0c7907f782a341aea1d150012821dc170204e105b58236c001a1dc087f7c6f0439220d750e0c8020c170204e107a6831941efa08e10e7e87b7411b60fef0ee041a1e19c20fc104948305c18421ff10210836040c82004103508102409a2051102c086e543d0203e1031a80c54004209c107608151c079e0cc9010c805e40d0e0ef5060782754079207c7055583efc1f6206b100e480ee436ba03cd063c82adc004a0cfd0e0c821bc161d0fbf846087d040dfe1f550572870640696086f05c08041c10ed032b85ba829de09860a7683e3c060406021d9904c082e040b1206890f6e8366414f6088305d082fac020e0a5683ebc3f04064a061905f181f02008f0e01002381f5a08c708c107d883ac40d61004787008011c1f820be302314178e1a1209dd05d542f8e19d20e01030082f8c1c1a00310fe8803040c1a0c690506828a4041a1c0d0606810340bc6092905ba81f1c101a065905888341406550cb3865980dea17570bed05d54295e378204e10470835f40b5206c100c58295c1f7e1dc080c5c0d2c06520f1500c5814f21f2708150f3080e3a06570e010300800c43fa21cb9077280ea402de0b110ec48079c065508bf849d822fa1fdf0601069a8003438020361061083fbc1b020e31014883e4a0fff08db0ee0406ae127601aa8401c2f741e2a00bd02ee4047e0e660ff48443c3414092d0733849d81cca127f089f01604205e020e1ca8875dc72a417d60ba08083c3384161f00bd016e42fae1f420ce10e6083cba0317000d01b04088e37820ce10dc28088a00df0ce105048088a11a71bc103598338211af08d70469401de10de037a84abc269419810a9385498338205570c39015542c4e0a2a04968465c73d406f60891036e87b7403ba086f04c082e040b120d09018082774110208cb0589835a412ad01b781c782e041902056100db42c1e09620a95067482c1c1622065907d08338408d600770012833640dca086f04f38330400de1e8106c08778405ba0bdd00c5821d412ea0bea80c5c2df41e2a0f8f02ee8260406fa0d09009082204090201d104ac8229a00ef08c100fd801dc06821f410f488062c094101fb8f40873841b02040100fd8304439290b07846083bd4160e0b0f07d083384020e0ebb040b80094127e088106848260418b206dd0797c3304087a02dc875dc3e8413ce08d70660824ec3a120ebb064a82bd411020bdd06848362413020589001e806241e5d010787d08338409020d0906c4826040b12058504c2831640dba018906608041c00c202dd0254810f4110e1ca904d78036417ba1b548123c33a4048e03a9008f8200c05da1cf503ff81aba100701e704014091e048e01e7057f8207c15be035705884091e101a02ed0e7a80dec0ffe0b110437812c40dca0247041d81a6c0b22070701f04079e096201e6844fc6f04113e0ce080f3c079c39d20aa280f3c2bfc03ce03cb01bf80d5e06ae081f054a80bac06ce00c307d082304101e014b0dc080d043d020a4106c0819041c820039055b800940db60cc1062c8279c130206e506848179411020ae5028287d041af61fa0836dc10f43e320951036d87e8400c204b701a542a8e154601e9057581bec071e0b810180832040b920af3018381b5a0b2f0fa1053d8165c133e1f5882cbc2c040b2e0a7b03aa872940c35030781838230401c60a77057d42bae138a0aeb07d08212c071e0b810180832040b920d6102b08330405e60ae70481829dc153201130293406de1102088500db42b9e07520ae7012880a4404360d81008982c42071f1bc10670813840d821edd037780b041412038e853bc2aac092d084b832c80f3c023e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe1070d80ea400ee092907098206e160e081a8701c1804118204a702ab8396418620b45021880894169a042d041681394069a0077070187f840bb608bf03888012c0faa0ce5042f801ac19020b81040a81b04071e022e82abc23040aae06c50f4c87f343bca1e4d003b80e441c020d1306f583bd41c020def06f98100405c20ae10eca8208412420a810065837ec1f82052906fa82f141bee093b078c8235c138d00778e7a801dc0bc60592846bc235c017a0fca803dc6f0409c20d7d0360801ec3b8104a78253823043d320e990260802c43bca07f50dfa87c44058a1cf50ff08004413660c87073c83f341bbe0e01042d810041fc202e1057082a040a160cc70e1281a843a620aa102b5803141b020641002082a140de20061074282cdc184202310450821640ad20b8105a081f3406a204e103608214c00fd08c7870081804118e1d7d040180d2a1b9708c1048a8022c1b9606c50f4c82b141d3204c103e8802c43e221cf5049f821c419d2060102cf80d0416820b2106a0839e4379a03c906e7879341a0a093b06e186e541b02022103bb4370e1f820dc283bbc3f0418421de103bb874c40fc206410200800e43b2a06a701e68165417020bc502948295a1b9708c106e58180411820fc106d98396408621b4d0388873d4127e087106748177c0406034d01648341419d606e901e481c9c1b8703cd02ca82f140a520a5706e1436ce3f920db30303824fc1b770dbb0700818041f8208870e7481dfc00621fd10e5c80ea419fe078b068287a04148203cd02ca82c1c1b6d088784438324a01170ef5067482304011604128263c0ee4098d008b8700818041182008b0e748367c00621fd10e5c83b94018207d10206833fc19ae078b0f408290439c20d8103208100405420e410650812843c62057107f080b840e66078300f48373407520077036582c1c0585073385e2824841502016b01d48178c1f82092906ca81dcc0e660b0700b94367e11820d9f0507832dc19d6094703748074c0792001101a68334c0bc601ab06c94334e19a6007706854334e0c0208c1065b8396418620b4501a28251c1b9a0ceb01a681ba419a603c9049d822ea00ef02fd003b4178e05fa037b036e87b7403ba098105c0816240bc5008b8045824a402c60cb306c382eac1882095904ee82604024205890684832243da205cd00ee822040902037b0577832fa17571bc105d582bbc1a46034503ac8339410de0fc706ed42eae06f606dd0f6e821bc13020b81068482eac16360d37016281d6413c90cb38180832cc09ad0d8786c382e0c1a120c81033f82604170206dd01bd82bbc18d6078285c1c2204090208a703c182bbc19660baa86c3c310412b209dd04c0804840b120d09064487b440b9a01dd04408120406f60aef06c3434ce1a66080d017e80dec39ea06dd0f6e8077413020b8102c483424060209dd043882e0a16370881043782c6c0c2d0b83846082e0c0d8a1e99026081f443e22000501f08360418421fc900d7834ea17070e01030082e0c00621fd10e5c83b9401820c69051483f44081a0247058887f24043e03a900b78360a170708c105c1838840c4201d90034830a436220a550f40873841b02040101108308418221fc900d7816dc0532098b0ea682aac10de05ae85c1c33a40efe04690e1481c441706034d00088353c05050b8385c18220410de0b1b05d58185e1ad2061685c1c2aac170604e48699c34cc12520cf704388024c1ac608c1010b80fbc19d2004703ef8180411820d8f072c830c4086208cd0136813940a2a0533032c829640e220d050333808dc0dd20b8b016480f240f8e0aab049d82d8c04420d81035083b043fd2053f0ea283a14022e0a4f058d8260415261d6107bb414ce0e5602030164833ac0dd203c9029981a8409a20581056687a0412420a8105a080d04384a019906e28147c1e320e0107e08080400b600950ff48751418c21f75074280b34170e0e0905e281d3c117e071105558164419b2018101808339413020b81078782f743ac201bd04308062a0e9f07c70555824ec0e9e077b008bc6f041a12098106208045c3b8107df87008180400621fd10e5c83b940182040d03ef82fdc177e0cff0f40873841b020401065080b840f6e0d5f00f380a6a042f0ce9010b8365c0c020daf00608130a1b5f0daf0da083d040cb20a5901eb81c440c9e07d686d7c36bc08be0a7706554117e08be0cb702ad8123c153606790e8882aac07920f86822fc1c44170604e5055580c04128e0b8106758174c08bd021784608085c1a0a1f7506d58325c1c02060106d1800c43fa21cb907728030415450217810b86d34044a07d7044381ccc0b65021784608085c1b360d8f06afc38041abe0600810bc16dc042d04d78de08060409ae066f06c54085e1c020601010b8357e00621fd10e5c83b941abd0cf7846081b143d320ac5074c813040fa21fa90214802c40d9a1fc9067b80a2c018a0d6f070081804044202590600836040c82040103508102409a203e10e4c82004150209210266806bc3e22083f020740a2e1c02060101458088418020d81020081a8409a20bd901f082004124204cd00d787c44107e0d668145c0a2c3e220d5b041fc73a43fc20a770ef2434ce1c0208c10699820fa127f093f028a8296c14f50d338699873a417750d5f82068091a17770ce9070081804177608c106af8340c04ae033b0289800441a9e0d5701b981f5c0de5037383008230406e60c3105a2810c4119a04170de0812ac044200cd0fc0836041b4200410350870c405221f4d042083b0413821c9101e880f1419921fe904c6875a41ad202c901e48075c170204e107a681d3411c206c10f6e8122c19e60ce50e22875143722030f05414139e1d421dc083ebc1f5c09c90d3386998139c0c0208c1072c830c4168a04310da6870a4044a0b4d01a687f2400220cc303638011c09c906c784a28075c170206c10f6e81bbc0ba60f9b03634139e09ce0a2907e881f443f9204c282e9c23840d8206ef016086f0419c2034b02e982d841f05) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd90f4082d04174a08c68283c6e6405321d4d0283834cc039d0de78460824a41bce0e0104c983b2c00d604a9009783f2c073d0ecb867087a241d960a2d07c7816fc0952059b00978248c37820ce1016e81b7403fa01dd04c0822240b120a150430805d413ba0ede8765c38ec1cbe05bf02548166c025e0ecb0043c338405ba1bc10f4481b7403fa01dd04c0822240b120a15060a8218402ea09dd0f3083b7e3b820ecd019483b7c3782008707d983b5a02b708c100ad827cc39ea0f2b04eb81fac0c020ed3006082a6407220e6e84ebc26bc13ae0ed3876383b4a1e570f8f079543b1e3fc20e5f076383cae19c20f9b05c0832040a620c2d0e1e815840952012f07958088c0bde1bc103c080b041f020e4d0005815541f650f2b867080b74378206dd00ee826040b12086104ee83caa13e709f3075f4056e1dea09f300ad83ade15321fe1072f83ada13e7029904f983a9e3fc20e5e80adc056c3fc20e5f075342f8e0d02008b8045834ca19ef1cf50327423be0136082386208277413020589034480774102d0f238670823841afa06c10f6e83c8c03150dcb86e5834ca10bf008d042f4311e19c2095904ee804840b12037d00ee8311c05b90e7383e4833a437820fd50739816b439ea09610344806a40ac2018904c08048417020589062082cf40d820d8902408208c11dd0c8f848a8116a1cd70e6b04608323c3d320e990e568397c19ee1f1104fd82f8a19ef0ce10f44873d40c220cf704f1821bc0aae0ddb0240834241902098105c08310438ea0c7502c282614102a06c102548798408960ecd07bd4155e3ad2055700a34116e08b60e0105db821fc048e026f01f3808341fa207d105888397c011a03e30699409be3a220cad01378023406860d3281f3c230407ce04530f96838840c421b1100468008a08a704530e5687c4400ee0be28123c73d4048d0077803b802ca048f0e01030083f04016600310fe8872e41dca020d0f3283f440fa2040d043a81844048e01bb004f829641035026f87e082494195a0e5e8059c02cc04de061107e08219c015e1ec5067b8265c14b20e128457c21bc115e0816872fc2f140ede0e8387418397c19ce05e303d5c1eac194e0d0500db83f540eae09ca875dc34241b12098102c4831640dba0189075d4329e194e0fd10d8881964011a0e0306994329e0c220d3306538007c1c260152800fc1f443e22065907014329e0e22065907094339e19ce052907c78329c101a1efd017e80dec3dba0b8103088007c11820bcb028b87cb403b20fd1045882fc4193e1f44828bc23040a2e04c103e8831bc3e2105178700818040a2e00310fe8872e401820e0e828bc145c0c0208c1072c830c4168a0cca800fc141400150bcb87008230436e2032506b8874941e220bcb000f4329e0c220fd504608329c3eea0e3f070086dc416e20f4501b280c941ae21d25007881fc41cb6014e8653c380411820ca705c786dc406ca032506b88749401e207f1072d8381a171f08c105c7823041cfe0e010300837fc00621cb900608103416220659066b8184c1afe1fa086ffc180411820517072c830c4168a0711032c837fc1aff05050742835fc00150f8f8e7a834141f1e1f79041b822e417ba0fb705c0831aa1f6f0b010de083384190209f5016e807740b1209dd0ee0822141c9a05d5019683edc0da50837867080ca410c206c104c082e040dba02dd005e820da1f1f0ce107c78313c05ba1e8905814313e37820ce10f44822e405ba06dd00ee826040b120c1504ee87984189d0f8f805e82f741afe0837858086f041f420c2d02b08020c025e083704b081e1401b20efd0e9e82254065201a1019682184119206d304c0804841a5a0c4107c782ea43b82043507184396e1c020fc10db882dc41ae21d25030887834008e0e5a8673c380411820ce70db882dc4064a0d710e9286f541c8e1cf5068283f5411a606110f06839ec09a202e10faa83604080204a10e7083eaa1c8f0f11004681f54008d0ce78673834141c8d0ce78673838dc0e220e4305f14339e19ce0d130725838de39ea0fd5071b4392e3e220e4b05f1438de37821e89071b439ee1cf606b28689c39bc39ea0d128737c6f043d120fd50737838de11a60e7b0359838dc1702099b0442877041cee0c4084cdc2c043e520c810298827d40ac20e4d050880cb41336082b03698346c07ba0a4d05cd41ace160206b301a586cb4065a0b81036987ca40a6209f505268393c13360a1102178346412620b9b05048192a1cf70b010de0833843d120e7b0d9680cb411b206d3052683e4c05ba0b03873b81b721f271e89073b83e840b0a0c59036e800f414220f9305c0827d40ac20b03041582fac0d1d0e7b873d80c5c0eaf0c8106bfc2e041f250e7b858087a243a820505036982cb43dea0e7b067080d2c17021d010624835940ac20f3906bf81d5c19ea02dd007380ca211a70b010de0833843d1208d303fc8038409b20f9305c0832043a020c4906b2815841c9a1d41028281b4c1e720b2d02a481dac19ea02dd008181b7211a71bc107d0833843d1208d305b0823e41f260b810f94832040ac208370e5482584002a006103558266c1c9a0885067a877041882010384c08305410c2010284cdc2c04065a035887c9c7a241f250b9b87d087ca40ac20b03041b80d6417361ca88469c2c0419c208d304cd80c5c065a06d3052680b740dba1fdd0f6e807741302012105c0816241a621ed102988277406b20a1101934234e110a08d28359c6f0419c206b303a34393e16020a4d058182e0406950be38046834ca1cdf0e6f004682f8c1c9d03278de086cb4064d0d138723818b4145a022d0e16802341a250e4780f7834cc1c8d0c73828a831cc0df90d1383ea8322a045f053104fa828440df103278d8480c9c126100cf8067821d210bf07f5034b43e6e0d821edd07cd4176e3782096103448158413020b81062081b740d821dc107cd81e0414120afc8155c3b64055504c787d88131a1c270e0103008380c00621fd10e5c803041fa207d1020682a641c37) (ReplayFast.packedGroup 6 0xfc1029482a7c151a0bc502818333c18b20d6104c082e043ac201bd0430801ea199f0fa107918333a077703bb01d5832841722084106c081904008206a10404829c40b421f81023781f0c1556020f03e380aea07770d3301dd81f0c1556032b0e748140c0f8e023281ddc3e841f82034d000880eec39d205150743809cc0cce02bb0593814a4151a0bc502818274c11c20d7d0360801ee3dba007b00c583dfc0a5a0b6a81ddc174c09fe0b8106b08158400ae0877053d8251407760a5387d08205c134a06dd0660826041c220861037e80b54058103df83008230407be0a530789830c4168a0d150da680c940c321c29011282d34085a0711032c807dc09ca1fc902ef8174c0ded05df8de0873a40a2a029d0340834cc128e05df050781c9c0e56034d0555833ac030201d1018080e940dd20981009082e0411121fad04b887584037a08610ed287a1409c21edd0e4e8369411460a5706728107c3b821b3501b083a143a8a0d528451c3f040a520d9505e2812a400f6018b07bf8228a1e270f1306bb40d7e0022035e8789c38040cb20f130475c23ac147e024f078583c1c1cce0e010138807dc1fc90e678fe48399a1e0f0e010f72807dc1531024f848a833a4049e0f070700818041cce1ee50fe8872e40f9208c103408157c1a660bb3068f80ea41556018101808260417021d610f6e833fc177e1e810520836040c8202a10250815c41a2e1c09060480aac098e1f4102358188a05570ce107e083654055602dd0101823cc10e9020384e683c541f7203610101876a4001a0e8503ff87e84196a01c6868bc27041a2e098d006781b9419b20e0b0585807ea1a3f0011068f4399e0f920e670773c7cc40b2d03df81ef838041dce089d0eb880d94064a022906b8874941fe200f1079881fc41e2201f7032c8320c3f9208bf0008803cc17fd08bf845f878721dcf0ee7078587f24116e0659058b8309c03ee0fe500f78384c1a650b17858b8150c1432071f010c42c5e03ee0b1701a443c2e02521dc900fb86c721dcf0915077383c2c03e61fc901cd819641dfe0681008f43bfe17c60a1903cb822fa1e170f0b032c83c1c3f920eff0700806cc17c60f710158872c402320e190238828941be21f710f98817c4141707970505406ce0c32022505a6806ca1dcf0ee7068a818643852073b0388406ce00220dcb00d943b9e1c020601077387b940eda0a29039d82c421dcf0ee70094818a4185204290d8e819641a960e7307e443b9e1dce1b990e3881cec36210ee78700818041dce079f01fd8312c121a0a19039dc196417c50c4b8fe480044128a0e0104b183dc405621cb1008c837c43ee21f3102f88312a0f3f03e5069087c440cb2079f06e543b9e125208bf03cf83b9a1ce70ee70dcc8265438e20fd10034830a40d5a08930d8881a04117d089385898224a1dcf0fa1067083b9c163a031d0e8e813e407da0c0d008e839ca1dcf0ee7039d83f7e1fbe08bf073143f7e16260e2707ef8109c0f9204d3050d81d8c086a0fa28269c134c19d207f3072f818441a66070287efc6f043a6a093b07ef822ca16271bc1019582c4c13ce08230e9a818ba10471bc1041182adc104e0881024080b3c15b21dc10270827741702058906b08015c1d7701dd05f54209e1a120827075d40b3e16021d410280806040f8e0981068480b3c090109e784f3829ec115d0823803d82e0406020c8106b0813cc11020481053d8208c114d0b1780f7822fa1ce70ead068e839ca03ef091500fb4397e17da0e5e80fbc38041f820ef5032c8023403ee0a690db882dc43ae2051d067680c940452091d0732835c43a4a011d058b8190c12520ce901c8813bc0c8d01f7846083f0403ee1ead036287a6409820d21070e81f443cda1fa90214872b43d8a0a130f2682dd43f921fe104fd407de11820fc100fb8076438e2061d00b6801a4185202ad0356807140bce085f0ea64179e16ea1fc90ff08179a03ef085f00fb8263c14e60fc1014783a8a131f0fc1010e80a3c0f8101f787e0808343cca028f8147807dc131e1c1d060e81074103a001d0ff683a0c1d4e060307f643a9e19d20ea684c7c33a4131e0eeb07718099c02f60bd3024186d3408d21e2d0518816ac1a660e5f00254120e09060c6904fb83adc02dd060386888322a1d07088d0645413be111a04ef068883a0a13f709fb030143ade111a0eb682f3c6e64132a029902f3802340b6e0bc5044681fd41d061d4c84fdc22340fea09fb072f8793206ef09fd0edc4227e16ea089f05554022e1556008a815bc38041f82012907b880ac4396201190f0c87bb41c32096d043483bb40dda0ec5057683ab41be21f710f98817c4056e0e57872b8282e1416088d01bb82864047e02fd0465408fe047e094507ea830cc18c50377800880dda0cd7094503354282e141602ed0ec6821c404be01af04388312a14170a0b000881a0c01e70e01007981c8c0d760bc307008090c04c60d33018541c8e0e4609ab063b834ca0e470079025c826ac1c02072302514282e14160a690e34823b410d2074902dd834cc12950a0b84d58282c1976012904b687cc4143203330144834bc3eea0a170465c2b7411960f0f05554285e117e0a3384388165a0e470e01069981c8a1fb70ce1016e83f6c17ba0f150519821821fb70ce107d880b743ca20cb507ed4286e1c020601077a8286c3dca0e0d001887f443972076d0060828341fa207d1020682a6419d2061106998285c170203010640801d40a620c2d0e1e81584136d012f872f80ea2136f09b701d48397c0952012f025d816fc1c360b07039b416fe0b7e0086850dc286c0995080387d0802f410061ca904b081e143a0a06e28265c0c04371a0c810e808312400ea053104fa830b41ac21c3d02b0833a409960363058086f041f42027f07008379c18a6050704c982304073e0d33071d81b143d320e990260877943c9a04a705cb438ee1c76060104608384c1c5e01ca8283c18b40a0d0e2f81cf834cc1c5e0e1286ebc375c018a0b4305ab82a0412420cc70110836040522)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0705a3426ce19c60ce104d986dd411ea0b75004d879341882095904ee8260402420589034480df403ba03a705fa8265c05ba080304f2426ce1a660c070f268004417ea09e504d98286a180f0d050603404be0752012f06828286c135d0f27870083c9c1c02060103d182d7c0dff0bd707008223c1ee202b10e5887bb41c32096d02388286414020011060b8307c069e0c210ff880f3c02f20d8103208317c05220bd9053881604372a1e8105fe818d4195206ff014083ec400360d2b023181ac418f20cb50117835a406ee016a8117c08bc0fff0b8107a6838c40ffd022f87d0827d41ac2056101178171412ba0f3504ab41bfe1f4208c1067083f043e8206ff0faa830e4060a0ae500e4870641b8a034b05c080c040a6209f50616835840aba056104ae82694198207f702f982f141e6a0a8d01e8872441ad21d6902e28282409ce02dc821fc7a2411d20cc9021f86ea408fe09cd01c18162c1b760d3280d7c026c054d0687870083dc405621cb1008c811c41be21f710f98817c40d0e0a590e04806bc024609d5038980f2402f103f381f9833841f820b730406873d407fa0e650efe83b1405ba1edd05c080c041556035f06fe42dce16e60efb0494825bc0afe0ee70700800440ff60f71008c830dc19b7009b066d827741702058906b0821dc00ae01dd05f583cbc3b8a0c3f861f8196a1dcf0e010e7487174153a001103fd83dc405621cb1008c837c43ee20ee7060b8026c11de0c2102708277401561c1906c082e040b120c79024680a440b02076506b0821dc00ae01dd023b8308c07a20f2f021943bee1c020efb0db882dc406e208ad0f0e820fc16ea1ce907138127a1df70907077687cc414320b7505194139e37821fdd00ee804840b120fdd04ee8139a181707fb005887f3418161ce9077d83a1c19460c03074581a843a620d8103208088410ba1df5015082e7405e20d730de683ee40f5e0e5301e482fcc39ea0d43047a8026c09c209dd05c0816241ac2087700ee83b3c020e00d686a1c350c0ba50c0b8605873d40f92027304f2835ac058a059f029543b3e11ea009b002b821dc13ba0ecf05f5409ce04e60cdb02e7823ba04e70d43027f8294e1f360b8106b08158400ae0877053d8294a0b3f0cdb01c7418ee3e0a00570797821da11df08f5047743aee00ae0ebb043b420fe1a0a032a82e9c230407be0ef5015380f94014206c50f4c82b141d321f21069081f4401621fcd022e8174c3bca083f0008825140c76059f077d809cc0c4e0ca30350874c40fc2005906c08190408020da10110821743bea02a10ef0802743d3a0b9d0178837841fc21f5107dc81ebc18b60d3f0699420fe3c9a083f0195814540f8e09a30de682c4c153a0ca301658113a0f8f0a590e04806bc02461bcd038982c4c1cf207c705554113e379a0fb9058982aac030203010ecc81f1c1106098105c0816241cf206890f6e83664089e1ba505d083cbc018905d3848a87f840ba61e4d00cf818441a6609e3050d812cc10de055706ed4174e00220ce3069982fd437ea099704f280b14143605d305c081584173e008302b98375c1cf10c0780cf8286c13c502a787008389c054e012907b880ac4396201190f0c8386410d206190238837c43ee21f3102f8833a4180d0c3784a283b9a180f0fd503e481a1c0b2e001100d78286418421ff106c0819040a220635060382c4c186d0e278700829a436e20b7101b883d143ae203650192808a41ae20e270fe48242c37b2093f03e48304c3c3a0e73055581f1c053d093f828a824fc113e0e9302e98296c3c3a1bd505c0829ec00ae08770639806340e8a04d10368836041b42069f06ba83b440362016a8153c33a4017707ab005d80a9c164608710700818041d66000f0700818041dde00310fe8872e41fa2013301d480cac0a2a003b043a839cc1b060a9d00c080c043b32088303e382604170205890ed481a243dba0d99020382c8417420a590604877141e5e073e8777c3bbc11820963071081884096a1bf105f881674116a043701db875341126032b03e182aac153a0181018087664110607c704c082e040b121e79034487b741b32044f05d083cbc088d03b781db830ac3db20d6b070a8328c0b3e0efb053781a843a6207e1023d836040c820401029a808843bc202f1001c83f8407fe0b8107918195a076f0515052d83a4c0ba60a7b070a82e0400ae08770ee2800941aea0c730f6c81234076e047b0790814d41a8d0c7387d0873043ef20b55066087c9418e50d4782468351c17b61c9105f3836040a720fe107688308419321de10320810041b4204990563800e40fc206d102a5832bc02890e93828a8296c1d2605d3053d82e040ac200570529821da1e5f0fa10797833821647091501c882c8c1516076f07008180416ce00310fe8807a4126603a90457826bc0c9508af8de08286c096608af04378376c195201e500d0824ec3b820763021a83f7c0b050b2385e28067c164607f30e3883f443a9a0611069982fd41c2a0a1b005b8174c17021d010624814c4185a0561028341fce0fe6047301d4818441a6600ee8239c38040c020473001887f443972040d0308834cc1c3602e28239c18441a660473050d8174c17021d010624814c4185a056100418068c1bc504738239834ca16470b2301e182f3a16470a1b059140f0e0c220d3301e14068e1f42024900d1806fc0bfa06ab02ed4192e0c220d3283d5c180411820e59061882d1408620d150da6811a43852022501dd81eac09c906ab800a801840d56064b01ee801ba0f571fe103d58031c05be019f84948397a05bf034d000880b7c17ea06670591c2c8c0ba500c7870080d14018e034d000886fd41a66019e8063c12cc13be0a4b0699412ce14360f2a83d5c292c1a6607ab01a28277c37ea0a1b01a6824ec10de0ddb025941eae0f560929000882fd419ca066702e98280e016e0a0283d5c1eac06990667850d8339205bf0d33016f40eee122a03bb049f821c40cce034d05898031a0ccf001107438199c04e602bb01d5834cc164e) (ReplayFast.packedGroup 6 0x91504618049c1c02012907b880ac41be21f31030881d7a11870e010f728049e0c220a068687c38040c020d0f0f7287f4439720a29054c8281c024e03a9014482dd41e060aab034080eac06021d9905888328417220b8102c4873d41a0a083f06c0819043dba0d99023f8220c17b21c99001283cbc11850d0f868780adc19520b4f0483838041ee202b10e58804641be21f710f98817c418ce0c3b078181e5c1dea0a33050c80044128a0663047a80fca0cc706630ec6836340b1a1f05050083f5416020fa101a7805e4165e0c63060b83084183e066b06c0827540d42029102c087a0417fa09c1076082634078a0f270ee283ff4033606dd04c0829940ef20c7d00ed87e940d1a0cbd003240ade1c020a0707b880ac439621f31010c80adc11221cf505a483c0c11560a3385ba834141465075f810c81d7c056e089083afc73d40ebe1fe1026f8286416ea0d0502e98165c08b605ea8503c281c1e6e0e0107e083bdc36e20b710eb880d940452091d0732804b4023a068b0f4a81f6c163e0ec3868280fca1def0ef707e083b0c1c3e0e01030080ebc00621fd10e5c81db4141a0a2906068103410160b11032c807dc1e0e01df043882b6a10170ef50e7a8202c1cbe0a990099820fc193501338e7482b6a1cbf09150ff08397c026603a905ba804ba1cbf013301d48341416ea0e5f005d834cc135e0af50fae8056c1f36086f001f8116c17020ddb01e48740418920531061683b6c034203810ed48136c3f420e1b022140ade0cb202b7065d40fce122a0b4901f940ade1dea02b6867dc223419f6022506458139219f70ce9067d82a6405320fe501f581b0c178a0d070dac87c3403de0cde8361c1b0c0e2e0f5900a6807bc0d7d03eb81f5807bc0cb2028e867dc322c19f50adb878182b6c176604eb07e080ea416ea0d83069980c043b320b8102c487b741b32037b067f82f7c3d020a410e70836040c82040101508128405e205710170804fc1dea083f0682811fc079a0883001283cbc01fd013f8588804fc0076092103b9821d41f7208eb01e4876a4080e0c0902b340fce07e60f0387818180411820fc1079f8315c095a0e59061882d141a2a1bed0da6815b4064a061903e080894169a08cd0216809b4105a0ce9040981cec0e221cf5041f80d3410e20e9b054f82a3c19ca0b8102cf80d14091a0d3301434315e11820fc1062b80f9401421f210690838740fa21e6d051687b1419d204f30dba82dd418161e4c8279c1cec3e221cf5041f813ca18af08c107e08315c37320995071081884096a1c71030e83f4402da062d00e2833a41d2e065905f18043a1d2f1b110e7a820fc3a9a0e9704388001c151e04ff054f82e041c2a06c103778167c05820cb50f6c80c14091a0d3300154315e18ae080d032c83c840a6a0935052c80f3c0a5e04a10e10800841b020401002080a4409a20c010410810841ec60e01079982ccc17260c7f07ab80eac13560f5f0700818041e3600310fe8818340c9e0f5a863fc380411ea0b75063f83dc402321eed04488336c14310c57862b833a41d3e0fc1024d80c6c1c460e0107ea83d4c1e960f1f0db882dc406ca07c905d783c4439ea083f027d43c7e1c020f1f07b880ac439620119070c837c43ee21f3102f88282c0ba607c9072b822441a0a0a1900088318a1caf0ef503408395a14171cf50505822421e3f0907043882f8c1e3e0cf705884126e1c020fc103ae8748404e21ced07ae8059409360b75064dc1f241935049b824d8174c10e203630340802441a0a04f6862bc38041f820b5d01ae80bb43b1a0c5703ae8748404e207ed0e7683d7402ca0f47024b8013a18af0c57070083f04071e0dbf0db882dc406e2051d0456839940f760f11024b82c7a1b7f0fc106df817fc120e0eed07ea81f240d0d038f8700818041f8208310f72800c41dca060d05068799417c60b11024b82a7c151e04ff01d481b94170206ef01c78372c1e850f3f8e7483cfc16ee0ce907e082fbc095a0d150df686d34064a061903e080894169a0711032c81a0417c6069285f7c23041f820bef01f2802843e420d21070e828b43d8a1f11032c8246c19350bef870082fbc1d1e0e3301d9811c41122065903cb80ada076703b307e081f4c141a1e650588819641e3e091b85ba82f8a16ef0ef505bb8246c066e1cf5028a8015c3b1a08f506c6816341a0a1f0506748380415ee0ef305b78380416020fa105eb8223c1ee202b10e588386408e20a01050c80044183e0c17033580d3c079e0c2104ea805e418be0d81065481a84052204d102c087a0417fa0ec104e080f14131a06ff0ee283ff4033606dd0fee87b741302012105c0829940ef20c89063e809941ac201db0fd287094197a006500c6833040ffa1e8d07b483a340fb1019b80cd83ec405020d2b03588072418f20cb505d2873041fb61c1906ba805ac1ad207ff058083e840602053104fa8358437fa0a1104988330402ba0755077c827e40a01019b8460833843e821f55016e4015e0c0208c1002b82d7406ba019b07008180411820bc70700803dc0c560e19051281a1a0c57062b0460810fc0d8a0e9903e8813dc13ce0ebb03d382e043dba0297060d8371c14f60f2f05ad410fe1c0206010483800c43fa21cb9078f8279c1d7607a705c081ea40076087501e4876a41992043f01c1877141b960cee802bc33a40c0208c1002b8396418620b45021883454369a0325030c80894169a03bb00d782dd409c209dd05c0816241ac201dd031d81e8a00af05d30dba82dd4013604e104ee82e040b120d61043b8015c03ba0ecf0ee2818ec187e0ef3079d8326e1c020601064d813de09ee0d210279c1a5c3c990c3f870083dc402320c3f050c43aee09c209dd05c0816241ac20ebb027941a5e00220c0a80f7c0c4403de069680edc3e843d121ba10dee43a6e11ea1f050ea283a6c1c020fc106998076a1437034d068282dd4033e0a1b04ef8292c008d012f8306804bc1a6509b3846080f943d320e990690838740fa21e6d04d987792180f0ce3050d834cc13ca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb75019582aac054e053a81d5c24a407561b75047a8026c188204e104ee826041702058903448358410ee01dd053d83b3c004a081705bd40eae002203ab06998349c054e057b027f8294c19ca048d01a28167c150d03ab81d5832841b0206a10404829c43902069d04e081f8c054e046687a7c3d3c167e001701a983f041e2e08730345838ac1585068b8756838aa1e9f0fc103f6873b438d20165006e80fb41c570ce90715838041e9e089d0db882dc41e8a1d7101b2808a41ae21d25034587a54140e0ec30f0e81a041e2203f3035b43b0e0d020ec3078843d3e11820f4f01f281b143d320ac5074c87c841a4207d10516810a4097e1de500fb87c4439ea0ce30f2682dd43b120d0501c88067c180e061106998278c1e560e6b06474338e19c603c7051880c4c111a1bf505fa80b1413ca05d30dba8026c1366035b04cb82e04188d05d382e98133a062703130699830ba097f0915025f873d416920f03034b8793416ea0d05041f82aac08fe05d3044180c043b320b8102c487b741b320f2f014b43d3e1c02060107a7809c404c21c610e388281c0aed0f4f846083d3c37320e21031086fc41fa2062d0614822c404561d4d05ba8369c05320289078182aac06020b810f6e80dec10e204370601811ec0cb21b1106828158c1ddd022b8494808ac05320b2b077a873d41692087100088001c0546009b06208138413ba098105c0816240d120d6100ee829ec1d9e0817070b40a8e054600ba87a7c3d3c1a1e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1c0d0606838aa1e9f0601046083f041e9e04ad072c830c4168a0431068a86fb40ada0469030c870a4043a07c10112878b4169a1ded0216809b41e0604e500fb81c4439ea0ce9052582b5c14b207ab047a82dd40136034d06208256409c21fe103eb8065a0f5707ab0ec687f840fae088d033380d341436019f00ad8277c1f36086f05c08376c05650667849486fd417ea034506728199c1406059e856bc2b5c0f561d8d0ff08182c069a1d8906998380c14360ec683d5c1eac19f60d3283d5c22340f5603868781c245419d20f03077a819640d0204af07e080d3405120b7506998022c06020b810f6e80dec10e20ceb04a381cac0e4e06e901e480f7c18f50f03838882d2439ea0f0301d580d341a0a) (ReplayFast.packedGroup 1 0xf4f87e083d3c14d2051d067680c941cca012d008e838aa1e9f060107e083d3c1c1a00c10306831a43cca)))))))

private def bank4 : ReplayFast.Store4 := ReplayFast.fromStore2 bank
private def certifiedSet : List Nat := [0x20280020000000000, 0x20000000000040020000010000010000000200080400a0020180020000020100, 0x10000000000040020000010000010000000200080400a0020180020000020100, 0x1000000000000000000000000000000000000000000000000]
private def outputSlots : List Nat := [0, 1533, 1959, 4094]

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem checkOutputs :
    List.map (ReplayFast.get4 (ReplayFast.runProg 8 (ReplayFast.evenMask 8)
      (bank4, ReplayFast.get4 bank4 0) pr).1) outputSlots = certifiedSet := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem certifiedValid {p : Path} {w : List Nat}
    (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w)
    (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56))
    (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    ∀ c ∈ certifiedSet, Valid (CertH5.Sinz.extAssign p w) c := by
  intro c hc
  have hg : ReplayFast.Good4 (CertH5.Sinz.extAssign p w) bank4 :=
    ReplayFast.good4_fromStore2 (Replay.init (bankLink m sz extraU0 extraU1))
  have hs := (ReplayFast.runProg_sound (st := (bank4, ReplayFast.get4 bank4 0))
    8 8 hg (hg 0) pr).1
  rw [← checkOutputs] at hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  exact hs i
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 27 ||| neg 28 ||| neg 32)) (b20 : f 20 = true) (b27 : f 27 = true) (b28 : f 28 = true) (b32 : f 32 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 55, 57, 65] := by
    by_contra hno
    have : (neg 20 ||| neg 27 ||| neg 28 ||| neg 32).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 55 ||| 2 ^ 57 ||| 2 ^ 65).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h57 : (2 ^ 57 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h55, h57, h65]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 57/2=28 by decide, show 57%2=1 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek

end Packed33Bank.L0Data

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L0Proof : Packed33Bank.R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 20 ||| neg 27 ||| neg 28 ||| neg 32) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (27, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 27 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b28 b32


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 126)) (b4 : f 4 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b27 : f 27 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b126 : f 126 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 41, 55, 56, 65, 77, 79, 90, 99, 113, 144, 168, 193, 206, 253] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 55 ||| 2 ^ 56 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 253).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h253 : (2 ^ 253 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h17, h41, h55, h56, h65, h77, h79, h90, h99, h113, h144, h168, h193, h206, h253]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 253/2=126 by decide, show 253%2=1 by decide] at ek; simp [b126] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R2.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 126) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b126 : CertH5.Sinz.extAssign p w 126 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b27 b28 b32 b38 b39 b45 b49 b56 b72 b84 b96 b103 b126


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 126)) (b4 : f 4 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b27 : f 27 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b126 : f 126 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 41, 55, 56, 65, 77, 79, 90, 99, 113, 144, 168, 193, 206, 252] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 55 ||| 2 ^ 56 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 252).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h252 : (2 ^ 252 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h17, h41, h55, h56, h65, h77, h79, h90, h99, h113, h144, h168, h193, h206, h252]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 252/2=126 by decide, show 252%2=0 by decide] at ek; simp [b126] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R2.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 126) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b126 : CertH5.Sinz.extAssign p w 126 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, false, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b27 b28 b32 b38 b39 b45 b49 b56 b72 b84 b96 b103 b126


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 96)) (b96 : f 96 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [192] := by
    by_contra hno
    have : (pos 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 192).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 192/2=96 by decide, show 192%2=0 by decide] at ek; simp [b96] at ek

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 96) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b96


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main Packed33Bank.L0Proof (Packed33Bank.R2.main Packed33Bank.L1Proof Packed33Bank.L2Proof)) Packed33Bank.L3Proof)
