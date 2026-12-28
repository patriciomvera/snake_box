import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(3,false,true),(59,false,true),(59,true,false),(31,false,true),(7,false,true),(7,true,false),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(3,false,false),(59,false,true),(59,true,false),(31,false,true),(7,false,true),(7,true,false),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (3 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 108311090339971) (leaf 108312969388163))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 91818415939715) (.fork (leaf 109411541508227) (leaf 1122313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 92919001391241) (.fork (leaf 110512261177481) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))) (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 1171471))) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)) (.fork (leaf 79724190736521) (.fork (leaf 114908697059465) (leaf 114908697043081)))) (.fork (.fork (leaf 114910844559497) (.fork (leaf 120900256599719085723467916) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011296305306026116) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))) (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 47832447049751)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 31337759301653) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123318403422882320981606548) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 3959676955) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 88255274414894044227608610))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 125905692598437)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)) (.fork (leaf 101716168319113) (.fork (leaf 128154696997159993552978084) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 103915460059301))) (.fork (leaf 130304812884133) (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 1433647)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553))) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 136902151184553)))))) (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 68723839311901)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823350956063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575601) (.fork (leaf 12953526433) (leaf 17248559281)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681079912863791333380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136616439954784637960077444) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 137220976660575446774595718))))) (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 1646665)) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 57730333810761)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)))))) (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 61028197556295) (leaf 61028197523471))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843418185))) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020456222074355730)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 1744981)) (.fork (leaf 64327672045651) (.fork (leaf 46734814781461) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 119311307415701))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 1761367) (leaf 47834326425623))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804653068439)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 136903762043033) (leaf 136904298930389))) (.fork (leaf 136904298930377) (.fork (leaf 136904298930329) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007394360208863641758))))) (.fork (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 123710025179345) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (leaf 226) (.fork (leaf 7181475939) (leaf 7181492323)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024035)) (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15369789635) (.fork (leaf 15504007331) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264549))) (.fork (leaf 59930162520133) (.fork (leaf 64328209031205) (leaf 130307766132963)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 1892455) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 135805324288227) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 1908841))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529)))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136904835670185))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 68727060930637) (.fork (leaf 130307497500845) (leaf 139104127393965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 149311710749391465442230478) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913489)) (.fork (leaf 62129454063665) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 136905641205973) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523833403) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084829) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227333) (leaf 4260103)) (.fork (leaf 4227337) (.fork (leaf 4243725) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4243781) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227433) (.fork (leaf 4309353) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4243837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4489643)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4522419) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4440533)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424157))) (.fork (leaf 4489693) (.fork (leaf 4456927) (leaf 4489695))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4424173) (leaf 4440557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))))) (.fork (.fork (.fork (.fork (leaf 117659287601196) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 98967723868206))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 117659824472116)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 117659958689846)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))))) (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467))) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))))) (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))) (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))))) (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))))) (.fork (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309289056) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 37850546188) (leaf 37984780302)))) (.fork (.fork (leaf 38924746820) (.fork (leaf 39058980934) (leaf 39193231434))) (.fork (leaf 39595999320) (.fork (leaf 39998783592) (leaf 5046837))))) (.fork (.fork (.fork (leaf 42149421623) (leaf 5227125)) (.fork (leaf 5309055) (.fork (leaf 5390985) (leaf 5472915)))) (.fork (.fork (leaf 5554845) (.fork (leaf 5636775) (leaf 46981849669))) (.fork (leaf 5817021) (.fork (leaf 47787254343) (leaf 48458424905)))))) (.fork (.fork (.fork (.fork (leaf 48592659017) (leaf 5997267)) (.fork (leaf 6013653) (.fork (leaf 6079197) (leaf 6095583)))) (.fork (.fork (leaf 50606170703) (.fork (leaf 6177513) (leaf 6259443))) (.fork (leaf 6341373) (.fork (leaf 6349397) (leaf 112))))) (.fork (.fork (.fork (leaf 97) (.fork (leaf 4496334851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 4496580611) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 13087563907)) (.fork (leaf 11545744547843) (.fork (leaf 37935634227203) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 39035280089091) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 40134925950983)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 79790579942186610048679940) (leaf 1155085))) (.fork (leaf 42333143932933) (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293049477)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 114908697059469))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 46731190509573) (.fork (leaf 46732801122309) (leaf 86321931657349)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 122109330011298504329281668))) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 100615985504407))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 31337759285257) (leaf 48930482233353))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 123317222723171364021371016)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 2080612379)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 1812094987))) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251)))))) (.fork (.fork (.fork (.fork (leaf 14698143899) (leaf 33537051025429)) (.fork (leaf 33537051025421) (.fork (leaf 51131384569883) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 18144022454287) (.fork (leaf 52231030431771) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 1318945) (.fork (leaf 106113677910169) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 55528894275589) (leaf 95119098552453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628540137479))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 96218610196615)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875298439)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 101716168335525) (leaf 128104447402149))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122137102))) (.fork (leaf 96218744414351) (.fork (leaf 105015105872015) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 64325524299827) (leaf 29140480991253)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 34638307680279) (leaf 34638307581975)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 135802505322663) (leaf 106115288604825))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 35738356146207) (leaf 12953575609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559265) (.fork (leaf 124808731320451) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030286625992707948676))) (.fork (leaf 56630687948871) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 40136939708425) (leaf 48933166964745)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 99135754491495030974873608) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 59928551710789) (leaf 59929625469003))) (.fork (leaf 59928551661581) (.fork (leaf 100344237589254090412032012) (leaf 130306155323589)))) (.fork (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916))) (.fork (leaf 52232104534087) (.fork (leaf 43435743043599) (leaf 52232104534031))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 64327672078421) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974726246480931749908) (leaf 134705007206611))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 135804653068499)) (.fork (leaf 135804116066455) (.fork (leaf 103972048137830297584074776) (leaf 123709622509769)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 136903762043081) (leaf 123709622493385))) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 68725718491165)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 1826911)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 144474900589715786290544798) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 6913040483) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 7181459491) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 16309379299) (leaf 59930430972003))) (.fork (leaf 64328209031237) (.fork (leaf 107598678076773038304034852) (leaf 65427854876743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805190037703) (leaf 127008828350631))) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 140203773452463)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 62129856946281) (leaf 70926084202605)))) (.fork (.fork (leaf 70926084202601) (.fork (leaf 62129856716849) (leaf 70926084186217))) (.fork (leaf 62129722499121) (.fork (leaf 70926084153425) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519461942) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 8523849851) (leaf 16980599019))) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 141304224768237))) (.fork (leaf 139105067180253) (.fork (leaf 69827243728959) (leaf 4227341)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4210967) (.fork (leaf 4325659) (leaf 4342047)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4243763) (leaf 4325685))) (.fork (leaf 4325697) (.fork (leaf 4211015) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4292943)) (.fork (leaf 4211027) (.fork (leaf 4276565) (leaf 4276567)))) (.fork (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4260191))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4309349)))))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4309361)) (.fork (leaf 4325755) (.fork (leaf 4227453) (leaf 4292991)))) (.fork (.fork (leaf 4358527) (.fork (leaf 4596271) (leaf 4440453))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4571543)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4522393) (leaf 4407711))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4489661) (.fork (leaf 4489663) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4424145) (leaf 4489681))) (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4424149)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 4473303)) (.fork (leaf 4587991) (.fork (leaf 4440541) (leaf 4522461)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4522463) (leaf 4506083))) (.fork (leaf 4489709) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 11543273516) (leaf 11677491246))) (.fork (leaf 14698266670) (.fork (leaf 12550848566) (leaf 14362828886))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩⟩, ⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 17 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩, ⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scIncC 10 3 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 11 4 (by decide)), (sz.scPropC 12 3 (by decide))⟩, ⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 14 4 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scCapC 17 (by decide)), extraU0⟩⟩⟩⟩, ⟨⟨⟨extraU1, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 11 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1f41ef5077a81bd06bd60af402f50e7a067ae04f408f5007a0fbac1ee80eea1b740b75e03741d7506ba02bac12e802ea1e740e75c0ce834ea0a740275871d031d408e810ebe00741fb507da81ed06ed60bb403b50eda06dae05b409b500da0f5ac1d680d6a1ab40ab5e02b41cb5065a025ac1168016a1f340f35c0e68366a0b340335874d034d40a68126bf009a0f1a838d40c68346b051a011a870d030d7021a041a800d07f560fd407d50dea05eaf01ea0eea83750175609d401d50f6a076ae06d41ad5056a016ac39a819aa04d408d5f006a0faa83d540ea836ab05aa01aa87550355702aa04aa8055079560e5406550d2a052af012a0e2a831501156085400550fca07cae07941b9505ca01cac3b281b2a05940995fc03283d2a0e95034a0d4ac1528052a1c940c95c0928112a00941f1583c501c543628162bc06283a2a0d1405158245004543c281c2b8185068541428042b0e0a060a810502057c00283fca0fe503f20df2c17c807ca1de40de5c0bc833ca09e401e587b903b940dc835cbc15c805ca1ce40ce581390239401c83ecb83d901d9436c816cb01b20eb2835901597e096401650f328399019961a640a6501320e32e0c64046504320032c3f481f4a07a41ba5e0ba403a50ed206d2c0b48134a01a41ea5c1d480d4a1aa40aa580a9072941948094be08a400a50f920792c0e48364a0b240325c3a481a4a052409258049078941c480c4bc3448144a02241c258309010941048004b87f103f140f88378b05e201e2877103717f817102714038a1ec40ec581b106b141588058b8731033140988118b00620fa283d101d1786d102d1406883a8b06a202a28251005170f2207228191069160a4402450e220622f811102114008a1f840f8581e106e141708070b8761036140b08130b00c20f4283a101a1786a102a140508390b064202428221002170f82078281c106c160b0403050e820682fc0a08120a01050f020702c0c08340a0a040205c3808180a04040805800107fe41ff00ff3c37f017f203f81df9837e017e433f013f3807e07be41df00df30d7c057c80be073e7c19f009f208f800f987de03de40ef036f382de00de43af01af302bc04bc805e079e7839e019e434f014f3013c0e3c831e011e7043c003c87ee03ee607b81bb905dc01dcfe1db80db902dc826e006e61eb80eb9035c0d5ce0ab802b90e5c065cc0970117200b81f39e0f3807390d9c059cc06703a720d380539c127002721e380e39818e068e414700473e1c380c39021c820e000e61fd80fd903ec0dece0bd803d90eec06ecc0bb013b201d81ed9e0ed806d90d6c056cc05b039b20cd804d9c11b001b21f580f5981d606d6416b006b3f0eac06ac8156412b002b30f2c072c819606967052c012c87160316604580859002c0fccf07cc03cc86e602e6603981d9906cc02cce099801990f4c074cc0d3035320a980299f0e4c064c81260226600981f19078c038ce1b180b19018c0e8cc1a300a3209180119e1e180e19030c0d0cc143004321c180c19c0830103200181fe983fa01fa437d017d3fe03e81de906f4817a067a609e801e90f740774e06e81ae905740174c39d019d204e808e9e00e81f6907b403b4c36d016d203681d69c1ad00ad209680169879a039a40cd034d3e0a6802690e34831a011a6086800690fd407d4e07a81ba905d401d4c3b501b5205a809a9e01a81ea907540354c3550155202a81ca9c1950095208a800a987ca03ca40e503653f05940194874a41a500a5304940094878a038a703140d14828a008a61c280c2902140414f00140fe483f201f261bc80bc901e40ee4e0dc805c904e400e4c3d901d9206c81ac9f0564016487324199009930464006487d203d2703a40da482d200d261d480d4902a404a4f00a40f248392019261a480a4901240e24e0c48044904240024c3f101f1207881b89fc171007121d8906c402c4c131003121e880e89c0d1035120a88028987220322409101113c01103e120f08070986c202c2406103a13834201424121002130f040704818206827c141004121c0906040204c101000121ff00ff1c0fe037e20bf003f1877c037c40be033e3c13e003e21ef00ef181bc06bc415e005e3873c033c409e011e300780fb883dc01dc7e1b700b7101b8875c035c60570097100b80f38e0e7006710d380538c04e038e20c700471e087000710fd807d8c0f6037620bb003b1c3b601b6205b009b1806c07ac41d600d63e1ab00ab101580e58c1960096208b000b1c3e601e6207301b3182cc00cc43a601a63c0a60126201301e31838c018c434601463808c070c4186008630418001887f403f47f81f406f4417a203d01dd183740174413a003a387b403b440da035a30568016887340334781340234401a03ea307a803a886d402d4701a80ea8835401546095001510f280728f81940694414a202501c5183140114410a000a387e403e440f20372305c801c887640364781640264403203d230748034886a402a4701480e48832401246089000910f880788fc0e2036220b1101880e88c1a200a2209100111c3c201c2206101a1182840084438201823c0820102200101fe183f801f8437c017c380f8077841bc00bc304f000f087b803b87c0dc035c20ae002e187380338409c011c3803807d841ec00ec30db005b080d80758783580158412c002c30f300730819806987053001308718031860460086100300fd0fe0fa007a10dd082e800e861da00da102d004d0e01a01ea107500350c3540154202a01ca1e0ca004a104500050c3e401e4207201b21c164006421d200d2181480248402403c43e0e2006210d108288008861c200c2102100410e00201fc107e003e0c3780178203c01dc1e0dc005c104e000e0c3d801d8206c01ac1c158005821cc00cc181300230401803e83f07a003a086d04168006830ea006a081500250700a00f208390019061a400a4101200e20f062002208210001061f800f8103c00dc0e0b8003810ec006c0c0b00130201801e81f0740034086a002a0602801c8106400240e088000810f800780c0e0036020b000301e1d000d0102800480c02003c020e000601c3400140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8304c589ac41b160e8d0415832ec6d823a7107844a2a67e0231709854c5ffc1ca609d30ff9824643fb217d9041e83ac43ff92329864283cc42ff217d89a94c2f743f99252987058abc272530cab055583aac19160d8b07c583cec1ab636c1069d8c72264530b4d0576821a278530e6307b182b8c12c608e3077183bcc1c1608f315788ed426f930f4d04258872418960c9d078e83b6c11592dc9840082a0410c20e6304b182f8a6393317104a6487261116098b13588322c1b160a3b065d8c5c46d8122c9852c825641b6d2cc984008321419620f310540891041cc60ec91f244bd2616a609d305ac85f6276930f0907468e9c266930ae3054048d26789208009ea4c2004169a0fc5060a85f4451e1294987648c52612e639891f24c258c6d612e4987a683dd41a9a094d18b883c74193a08ac9e24c398c64e20a809a24c200413061fff0558829c415020ea50ff2838d44f130bd50bea8230c3fe933898478833c4116230f096c4c2d342ffe0a1d1f784e6261de2097305b98258c11c61fe306898e2224d1335d11b008842255130b4d04c185ffc1b3a0b9d055e4d22610620ea51c784e2263fe22bd10458823c241130e5905cb4fc2612920d349784c39641ced3709840083054102a3509075282d945c013d0984d683bb43f99350985a683054102a0aa506b287f3242130b4d0bff83874183a1fcc9304c3bc412e60b7304798258c11c60ee30ff18344c15c61ff115e88d74411620d7097f8cabc464620a3293f8cd4c41c253bf186c18222c13160c8b06c5826ec19762eb092f8c2b2c11d60e39049c82c0c1f613ef1848e87f325de30d8b065d4dbc611ea0f75068b4ebc6194a0a809578c3214130617ff04d18810259e30f0d06a44d3c62fa208b10ff84e3c6182a28f19f68833c261e30ab10418891027ee30a69064c4bdc612ca0a809bb8c3bc41816090b04b183b8c1e260b130ff88af442fa20e889cb8c2c4419292971874682d0a62e30d83074182a0c13863671859182d0a4ce30e890ff84e9c61c1a0b429538cc1c410013271840082d3413060e5304b987f347f02085d1838c84c41631207185a68260c2ffe0d9d05ce822f2776317ff17a8826f26763098d078448ec619160f3a9ed8c2004169a17ff0494834a414f62bd1061e8cd0412252eb187e182d0a6d631fe316e849ac61116098b06458362c1cb60cbb10404b2c63ffe0e07046a83a1a716317ff05aa82d74416317ff060a8dd441379373185b1822ca4e6317ff061e82462566309830bff820f47f023d4105214d4c612c60ef29298c258c1c262bd09498caf4419e1313184b187f8a42630921048c4f8c61aaa0be49718c2fe418d136318524823124c6317d11d18c2a0416621ff09918c258c181522318540822c458630dd10ff84d0c63fba17fe9218c23c419e217d10ff882cc410620a8097e8c2d8c18e537d18bff830f41aaa0ebc95e8c3bc4190a0ec9056487fc25ba317d106784d74610020da107d082a0253a308c506098238c10653ed185098338c1a6536d18bfa83a224da317d10ff84eb4614ca08149568c20041de60df304b18238c1cc60c13054082ac41ee130d186c185ffc1c7a394097a8c20546ea30df30471824ca76a31fcd05ae826f266a308e306f948d461ade0f11053b4b54613e20d830415827ac1ab60cbb1b6083c24129a08c906c68371417860b429928c300413e20c8505a683d3413060d830bff8a84410820cd105688331c138e0d27065382e9c1ece0ee704ac8ab041b1609eb06ad832ec6d82094d04fa830341d420b4306188208c16460ca307468320c1b8a0867051d82de418ea0c8b05b58236c1a7208ad051383db41d620f710ff18204c12c60b6304b98302c1a161fcd052182df41b460d5d05614a846782209591fd088c8278230c0104f88360c4bc2080915d08ab041b160e4b05a5827ac197636c10528836241c1a08a106c8881841b8925e199908362c127609f106428360c2ffe2ac106418201c15ae1fcf06b782fbc14ee29a1061883be448c2094d072d82d6c19160f8b05e583cec1e960f0905a18294413220a03070183a84112217f707b782d3c1f320c3d063a82fe41d620f710ff18258c18a60e5314204918613e20d8305918970416852061858282d0a7f430977053b8283455820d8b1b604ae8618020f4d0712834941ade0a0d06a68ad04192929a184f88360c56420d4d04a68303451420f0905e5830ac19160c4b077583aec1b8a38a1865182d0a514309f106c18363411920b4306e283cec19160eea9590c808413e133219610827c2464309f106c182564138a0977063b829dc16ee2ac106c5820ac1ab60cbb1b6083c24129a0c0d1e10c363416852c2185a5820ac1ab60a51078483d2412992021872d82d6c1eb60c8b07c58312c17960f4b06f583c2414a20b4906e2497061e760ebb06458312c12960c2b1260829426d830d5b065d8b0041a992ac187a682b6c127608ad0641837b41d0524c187a483c2271830ce105f34a306190630c18600828ec1916088b1ba0c298416c20c409da0c22941e292b41982083c6a66830b6304a9824627a830b7304718382a6a830f3b12a0c322c1cb53941876183b7252830da9066c4c5061e860b4290a0c2d34130617ff07318ee0412c60d9d05ce8a80244830f4d05d6831b41d053441840282462488308011a0083bc2508309e9058c4c1061d16095a9020c368c14853f8185a68260c2ffe0b9d19404ee06190a0b4d04c185ffc1cc60f6305718258c11c60ee307798382c11e6350105218368c66020ebd1940c5f743f992281877887ffc115e1ff09a40cfc041dd12481850683c22710309f106e483f241e1120819600825327e030f4d054e822741159270187788260c17e20a429980c32142ffe0da306ae826f26a030c850bff8268c107a0ebc9880c252c42030c8b05e54f8063f9a2e0185408d80611e60ee305714e8061916088a9500c3bcc197932018642823e4117208c49600c90041b053401940082a0248030fa3063182d0a50030f6304718344c3fe1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa42954ac2d342ffe0f7504ba88c52592b17ff16588925617ba0e65042a4a256560a17fe984ac3d5459620d071da0822941e6630f904b18302c55e12315870383c1c7c2a0ebd15d487f3412e6096305198eb427c2b0b4d0779837cc12c608e304b9824cc3f9a0d65040a4b056169a17ff07aa8b2c41a0e27e507ae826f41de634b9163249f965af22c6513324af961eea304499f2cbd14129923e58600831841ac20c409af2c2054182a0cf1047882b0443cb0b2105404fb961de20c8505a68260c2ffe1fcd06ee827b41ed20f9304298258c11c60c0b04198290c1f72087904624dd961506276599b283a0a76cb0a8312b283a0a66cb0f4d06c18280c12062a849ab2c262c5ed1256587a68360c15fa0cfd04568300c16852e65857c8baa26ccb21c910f4499966c0a17fe9d32c2be41b892a65846a839ba64cb0cfd0498489961a623ac49e32cd5041a992c6585a685ffc1de609f304b182d8c196609730459821541cca3ba58fe682d74768133a5868882862474b0c850bff8351457a227f1075e4e69669120a8094d2c23cc731221a587718fa9615c635d09752c25f414ae0c31076c4ea962faa2aa58678883a4176522a595b48360a794b09f10415825ac1e120d0504c882662614b382506828fba27e4b0f8b07554bc962ffe0e1313128258c16ba3b689992c20041de20de10bf083c1c2ffe1fdd05868b81418a92125840082d3412520d29127449896169a17ff07098344c12c608e3077982dcc48b124258502838e2704b09f106c1820ac1ab60cbb07848e9c4149927c58645828ea778b3119040982d8c13260ad3145c82d341f8e37e906d682b62638b0e59076348716190a0d471d6288b14128a27449d62c32141ae20e4507b848b162ffe1fe306098284c12c608e30671825cc1be60d33157c4bd1613e22a4506c149d16190a0f4515788302c626231189ea2c2534141a33b09aa2c27c41b0608db056d8322c1b160e5b0415832ec6d82094d1522c2834181a3c2107844f11613060c4306c38359c40e227f115e84c116180237c91fc2c39841ec20c409bc2c258c3fc63b8596e88ce22570b0c3104b187f8c16e13d8584008268417420a8092c2c200411e63149077182684174233489742c3d341b060d0307018aa16115a08fd05a148a161de20ef304f98258c16c60e130449899c2610b0f4d078182a8c17da0db49b82c5ffc17ba0e65052a4ac16137a0ebd07ae8b5e27a0b250506e24b4161b060d0d16b4494166f720d829c82c34144cb20dc505268f8165b720d829702cc3a41965360596bc83af24c0b31a905404e81613e20d8306c4827e46ce20a4c9602c25b410da0e829202c2004169a09830bff82094184a17cf04f787fbc4c320b9495fcc2d34785217fe91fcc21d4165d3df9843a8257a5bf308fd112083f0a4bf309830bff83d8c45b231d890fcc360c1c1a0b43058282fa465f20db6957cca0e4137932f984f883d342ffe0e3d0706826246ef236a9040c4c3e62ffe09bd078a8dcc413e5377984f88360c1c1a098905a182864160a0be896bcc260c4eb217fe92bcc27c413d60d5b06e28232414993e7986c1827ac19763ae8933cc323412453a7986be8e86254f30d8304f58356c19760dc51c508293248f30f4d04458212c19160c4b051d83b6c457137b9865182e324f73098306c18277418460aa318a08290a5b730bc306864d6e6190a09b10bfc8bd2253730ef10642823e464020d7d05ec85fe415b20a310ff84cae661720c84915cc22b415060fad06414d2e612c609731a944e2e63fba2b38945cca5041f8d30b9851c83a1410713f398642832e42fb13739864283a141b0a3118959cc3d741485333987058290a4673080105a685ffc69b231d9075e83054102a0ef304b28258c1502097304d287f32547317ff06058382c12c608e3051983bcc16e6283999ac83af2607317f50ff8480e62ffe0e6307b18258c11c60ef31294826f267b30a3304998d36412c608e304b98302c1be6285898ecc5ffc1cc626d907b14bb661cca1fcc9b6cc26945ee126d984b18238c1de60e0b17ac48b6611c60e0b130c4b3661cca08149a6cc5ffc1466093304b18238c18160df317accabc41d79375984f489cc24eb30bdd0fee895641485335985a6830547a12081496acc7f341bba0a4292acc2d342ffe0c0b07058258c11c60ef305b98ed424cb309f107a685ffc1c7a0d8d07a48fba41bd23ce8922cc7f341bba0ebc942cc2d34130617ff0fee8cea25f330f4d06c1831f414fa0c8295ccc966417ad3399840082d34104a399904b74d66666320a4292ccc299473330c850bff83c9475320be506d1824cc66a23b189d4cc29944e312a9984ba82c0c1369229987788260c17ca0a3304b18384c10e60c0b0ff88290c1b620bfd079a49c66463225689d8cc5ffc4ad2331987ae826f246332ff105f24f4666ba20f250bf24d4661aaa3508928cc35345152094c948cc3ac418713119920c8351a4233080107788378417c20b18930cc7f7414853a1986fa82b0a54330ef104c1831e41eb13c1987788321410923630920cc20041de2095106a882dc24033094d06a682634769137e9840083bc412a20b51066c4cfa64d52098d13584f7a615820cf096f4c3bc41c2609d3119487fc253d30eeb18f4ce80443d3374106004fba61b0609eb065d8fda41b893ae985a183c141b8932e98ff883de414ad3ce984cc832642fda0a3c9274c260c1ca60c0b10344c3a66a620ebc9074c2d8c10253f69877c82d0a5ed30c0104708258418813b698779826f256d30cbb1d388db0246d30d8906e24f5a615f20b9696b4ca5c41499356984c883c224ad309830bff8299417ca0a3304998258c11c60c0b06f98290c3fba0ebc9134c2d8c15a53c6984c18244c16260b6307718254c121620698521832142ffe083d1a2049ea61ef20cd89dd4cf5043f992ba985ee85ffa67530a4319808d4a27b530d8304f58356c1b8a0bc307264a6a61aaa17fe98d4c2d94102921a9912083bf455812ea9849882e226d530e6d056e49aa613e2) (ReplayFast.packedGroup 6 0xa4506708325c19e208f11e2e8213a5e872343064285ffc13460da305a28e90a46870c850fff8a134431a0d450522833845d7a0c9690a1c27c4179209c907848e77410553a43840082d3413060a4313c68302c1c1609630471828cc16e60c151d96820525f070ef104c182da45cfa0bb905fd8389c1a4e08d70fe783cbc1d5e0faf06f882e0c18520d59110183a8455053a8384528e2c255070c8505a685ffc19c20c170792830541466093306998258c11c60ce304b9837cc14262d0304a283af4716235289681c3214169a17ff1b0187f3417ba0ebd07a28d22471f9360386428e2c41e8a2a038678830c4111d2203864285ffc1f320d450522837dc10ee3ffd06708305a7ffb0ea104dc8200469fa0c150519834cc12c60ce307318284c11e20a6310f482a2c1316348907458362c15020c5b1c7e82ac4195a0b2f04ba8b8b269fb08a506528e3f610020b4d0fff8a13414660d3304b18338c1cc60cb30739825cc14260a810fe6823c415620e2105468dc1242fb0a631f3ecf2b443d12e7d840083bc4190a27bd04a88354416a20a011fde831c440fa0d4507c2829147789207d8750887127f7b0ce106a34bef655e2370d060549ef61d420c850bff8f4b417320f9906a282d14130a0a4506148298c7d7921bd91d88252a7d7b09b9159e4baf61e4a0c150519834cc12c60ce307318384c142630ac9a5ec27c41b060e7904bc83712617b09f106c1833d415ea0a87051b833bc58792b3d84f88360c509a0a3306998258c19c60e6307098302c16160a13141e833d415ea0a870533828dc19de243d161ec293463d20e5a921ec23d4615a0896941ec3d341b063edd146e838b4125a0c5d052e8397467bb0d4304238239c5bbb090f067b8a77473bb0d8b11964a7761f563ca5057c8ce927dbb0f4d06c1834b4165a0c7d053e8251c13ce24dd14604b37611e23c5d06784937611ea30ad06cb4a37613e20d8311ae839e412f217fb05938335c185e335d94f48371246bb385d0670831ec11e20cf11e2e82bea52bb0b4d04c185ffc16fa0d7d0fe68290c17ba0b0d06fe8248a44bb0a6912124f17610020ef105e887f447461385d982e8c2b47181305d97ce83384615a0b4697cec3b541e4a30ad160e8f6745b3a0ce10bf34f67619c21fe696cec3d3452da21e905308222c1516098b05c58322c1d160d8b07c583bac1f360e5b060d82e6c18b6082b065d885b45c5a0e9b17d6820b415aa0ce5123c822d44759331d90f48222c1516098b064583a2c1b160dab07758276c147609bb062d826ac19762e2d06e2887e45bf22a78960ec3bc41b0608f504ba87f9c2fce0917078b8299443d20a61044582a2c1316084b064583a2c1b160c4b065583bac1f360e5b066582cac1cd617db0415826ac19760edb1f808edb411120af90ff8837141e1a0b05050282d0c102e0f43114c4edb613e20f0907c48341413220dc5132c8ec347c0a0e4c94b6cf1b411e22c6c90b6c27c4105609ab04b5827ac10b60a5b06ad87f6c68d93c6d90568b1b619c209169a36cbeb460da386d87848a1b61a0a26589836c27c410120af91e824beb61b0630a505268390c160a3a65068648eb61de209f104c18360c2ffe0ab504da826341d1a09fd078482d0c11120f430ff88290c3fba26789e56c262c5de22d2c9a56c20041de20ab111184a2b658620a809856c23c4415b08010778833c42fa234891d184ecb6194a1fcd07b282a02465b098b10f44f4b667b2284c9696c222c10960c8b0625828ec1db6298c9096c28ec1db625349716c3d341116084b06458312c14760edb1f80822b415060c0304818fba4614a0d0512824ff364f9a3e4d05a64df3615720d8e93e6c9d342ffd3bcd877882d34130617ff17a68b13412c61fe30be983bcc137a0ebd05ee87f743f9a0b7304798238c1dc60d13070582b8c57a20a431ae8833c411e20cc31e0c89b425e9b17ff15a689d364bf20d5d101c4ad366ba2324c99a6c7f8c146608f1040a8dc241a622cc9063283a7c553208ce9f26c358c15c60b63077182acc11e6384c9926c2004182a36d9040a4b136169a0cb304b98e136411a1fcc9426c2004169a0c15040a82294194a3f0c93c6c5ffc40720f5d04c185ffc1ec62bf918ec8238c1bba333894c6c2dd47e023b6490c6c2d34130617ff0519824cc69b209630471825cc18160df304de82d741eba2d589446c20046ba226049046c92542ffd3f0d84b28bc361cca3e009b86c258c1466280c9d86c3bc413e20c4d04ba8a03414660d3304b18338c1c260a13188c87fc411120f0906828371419920d310438823c414d217e7064c85fa41dd1280d879283052601b08010778832142ffe1fff058083c041dc209e106f085f842fe20bbb073d837ec100e0c87074382e1c148e31d505cc83e6411f60b7b061483a8415c221e9067082d8414c20e07044582a2c1316084b043d8322c1d160d8b06258252c14560beb058d8396c14760c1b04158246c19760edb16008e4d41eaa085107c8824541a0e0a3f071f82cfc197e0abf075f826fc1b7e0bbf07df821fc466a09b91f80822fc17fe0dff04ff83bfc19fe0f7f06bf892d416ea097505d283c1c11ca0f25049f8299418fe0e7f069f492d61e7e0e83054182bfc4aca08ff05d282dfc1e4a093f04bf829fc18fd233587da829d41e0e09b9129acfc046ec939359fea8341c1cea17ff04dc8fc0443920975078383c9414ca0c150519838cc12c60b630659822cc10aa093d078a4ff5613e20f11052882644122a0f09057c8283417120d4d074a8325411ba083504324c75618523ed490eac3dd41c0d3ed587508a15476aa21e904c58362c19762c0104dc85ffc43d2084b062583b6c7e0221c907aa8b0541a0e0b5d184a4ed56169a17ff07518abc418160a0b0705826e412c60b63047183ccc15660b7310f482b8410960e07062583b6c7e0221c907aa8b254774a0d06942ac3ed46b2a2af106058382c1eea097504b18238c1c0e0f07051982dcc6a113595954a8260c2ffe0f7504ba8381c154a20b1151c83574664a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98b04258322c1d160d8b0625832ac17d60b1b051d8292c1156091b065d83b6c1b2209151f8083d2416920a951ed48219416da096d05a1820b41dd208830701835a245b7325b0bff4f36e2ffe0a411dd58a16c123e0e1f14458896c64b53f5b84dc8d9947e020edb06258212c43d1335b87a28abc418160e0b04b18238c3fc60f9307b18d18a42b709c51600886f414a1365b87098304c10a62bd11a314c96e12aa2894912dc3bcc1be6096304718384c18263692942dc27c41b060a631ccd833d415ea0a870533828dc19de0d1f07268396c1916088b14b14e66e180209f11d8d8360417021fe1040883424108e094704838b26c1ab20a50964dc252c16960f4b06458362c1f1608db079d824ec16b609b917244ec6e15c20e2f044f82a7c1bae09a70737835647b160b7504ba826e443d20a61044582a2c1316084b064583a2c1b160c4b04a58232c14560cab06d582fac16360e5b041d828ec19960b2b0735820ac1356091b065d83b6c7e0238eb19758393243d70f4d0528826447f9609151d75c219414da0e949975c27c41cee0f11052883d245cca0f089c75c27c41b060c0d050683e3416860f0907828f9e464d60be9073b83c44122a216b077487fa417520865054a485ae1e9a0ce9060c82374115a0efd0ff68220a64d73fd504c8837a419920c990534821c270d70b1115d04a1ae3f9a306b84b982dcc12c608e30ff18344c52613bab84008321466560f4515788302c12c61fe30519833c4158229a9060a4faae180209f1040682dd41a9a0e5b04ad82d6c19160e8b07c58222c17960e2b07a583c2416220a5105c48228415f20f9706204ccae44562bd107098344c16260963047183b8c1de60b730485898aa5c5735451f808d9924c5729a9142c88e92545717ff05aa8ee8a445708010bff83554458a33d91ef483052505739dd065d4c0ae469628cb16e54ff2e13e2088b04c58322c1b160b1b04158246c44960f0896e5cd32c2fa20801077885ffc1aaa22c519ec823c4102a2b8b073289104150223390624826547f9934cb8bff833c41aaa22c49465c321415920ec915e8891041c26096305198ae2a56970f5f04ba8be6246970c85152583b2457a20e1306898258c11c61fe30519836cc14e60f6307598e12a549717ff06aa8d22244970a0d048a8e5c258970f111d998c40414a1384b84c187ffc10620ea507b88d12419aa278893c5c2d8414c2257295c5c5ffc1aaa0965040a4f62e642621e896c5c35541e79358b873183d8c12c608e30ff18344c6d253e8b864285ffc79160b55175e8be0c1e8a0d451e224f22e173e17d7062f8a22c14c6250a9445c20041de20c8507a28abc418160e0b04858258c11c60ee30ff183d8c162624309285c2d844215390b84f88360c12ea20189085ca02c57a20d13047182dcc43d2084b062583b6c13723f011b32825d447e60e9e9405c26e443d2084b062583b6c7e02366504ba83a7c629223f38530897cc535233d91a84497ce190a17ff07cc835144ae617d7062f8298c137221e9054582e2c109629a9074583e2c1896348905cd83a6c1db60ad51f808cd346cca096304ba8398c1c260e9f1b498fb4451192573860083d341b0617ff0531826e44ba621e90794822a419520aa904db828b418ae0f9707888eccc17960fcb0415830ac19160e8b06c58312c12960dab0665839ac18360b9b054d83aec14a20819060c82b5413220cc5077c825744be20ce5054c82d0c1cae0bb106aa8277411460d2306188d2241e7a0bb51568820da766709f115e98362c3fd6263304a58352c19160e8b053582eac10320cc5057c8d5a41931263384f88294413220f09057c820641b560bab0435831ac19160e8b07c58312c1c36095b06958326c7fa92bd384f882d2c1f560a51040c8264478c525d384458262c19160d8b04a5828ac17d60b1b072d820ac12362cd305878ff541ded2cd39909825d45ca630d31bc28384a61a717ff1b498284c19c60d3306aa8dc2276a709f106c1833d415ea0a3710f48298c1116254107264a54e1aaa0a6519ec820527ca734ad04784b94e181e3fd506bb4994e1aaa300c9d29c3a5c1b2e089705f385f9c3fce21e904458262c19160d8b04a5828ac17d60b1b072d820ac12360cbb16008ff527b270e0b04858258c11c60ee30ff183d8c16262cdc9f49c2b841c5d2e9385708375a6d272bd11dc249a4e19762c011ff14aa4e1d320ac506cc48a4e1d3a0a149e49c25cc16e608f304b18238c1dc61fe3068982b8c59b92f13872c83e5a6e2709f104158356c7a8a0d4c9989c222c1316084b123c8322c1b160c4b051d832ec1db627649f09c203478ca298c9b09c360c10c60ba305a14a84e44d208129909c262c4d620d8b0415832ec5e8a36c09c09cef8c12dd2813877882a2419120bd49ff1c20ac1ab60cbb19f28db0277c731e306708385a67c709830bff832cc1566096305b183bcc14162e6298f1ca18c14de0ef104c1839d41d4217e50519838cc12c60b630709832cc181608b305d98998c4ec60a430ff883234480927638be882fd417a92b638ff8822c41e1a0d349eb1c260c19660c0b052182c34480929639fc28300262c70cf11a78823c27cc70c0304564b98e1d7a38b904de4998e2ffe0f5d06fa82c5264c7096306794898e15720a8e9e31c2be41e112c6391528b54268c73d8507b48818c11d12863846a8af9260c708d518224818e100208f106788348419820a809dd1c2004190a0b4d159183f14104a0c25079385f3c182a0a3306998258c19c60e1306598302c14262af11b9183514148a0ef106708385c11e23d490ff8831241c920f949b91c260c2ffe27c31dd84ac8e7b860f4705ab8d88a7a470ab9052b4b48e14d20a0506e283bac13d60c8b06c58236c155634809b11cbef4130617ff06708379c1e4a0c150519834cc12c60ce307098302c14262bd11de1882c44f8738b91a6c4ef0e190a0a450678830c414ad3dc3864287ffc5f060e6704578bd0c114a0c150519834cc12c60ce307318384c18160a1315788ea0c1a8a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf1104e34febe555e31af067082d1c1d4217ff048a835541c360d1b064583e2c1cb60abb12174c6be2ffe08f504ba82d1c10ce0d5507508dfda555f0ea11ce78f2ba455f0db905784f2be2ffe0d5504dc83384168e252f06a6890bc181a080d079d832ec19160d8b05f582c6c10760a3b1fab8d0ba4a5f0e5b04ad8356c19160e8b06c58236c2fd60f1b061d824ec7c263f4f1fab89e3c685f21a9054a490be1b060d4d04a68303416860e8d1bfb8219a6f9f094b05a583d2c19160d8b07c58236c1e76093b05ad89462739f17ff047a825d4168e20fb04334bb3e180209f106c082e043fc208110608828441a120b0907dd82fec108e094706ac8cd3a7e9f0f1b06ed8ed5c1d2a0a9504068fd5a669f0a5104a58352c19160e8b05358236c1e760bab078d83dec1e9a0d830bff89e3c16862b8f045683db41aaa304f067d82c141cd20c989827c32142ffe0f9919ec83a847fad278f8606833741d292b8f846e82ea41831238f8600832141e9a17ff179b82e641f320d4505a289fdc1c4a0d2507968229c3f9e0c2f067785fbc143e0c2d0bfb88d441d420ce1048b8298c2ffe09b910878294412960f4b064583e2c17960f3b05ad8e42c1ede31491fbd4843e13e217ff04c883554781e0c8b05e583c247fee386a9e07c2c6c10760c950606820341d1e0efd19288ffde12ea0f6f1bfbca9ec6e1127f7860083d347eee0f290454832a4118e08d7066b828dc116e0e81062b83e5c1e220ea1067082f9c14c62c4b1d998264417960c8b0465836ac66ae0e311f5589e2a7eef0f4d06c18ed4c7aee0c5d052e839741a862ddc9ebbc27c41b060ea11e3b839e41af20c7710f483c4411160c8b06d583bac10320ae905318d2f278ef21e906708298416c2088b05458262c74a60c8b07458362c12960a2b05f582c6c1cb60ccb0595839ac2fb6082b04d58246c197630b71600827c413723cad1c8582454672e0f091c5b834144cb2326a9c5bc371c1bee2cd2985bc2c3c1dee0a631fea4bcde7a6e0f2f053183a845e4e0a5f04ba8c2f27a6f2a3705dc8235c3f9e0eaf07d78d8dc182e0a6310cb8f62a6c6f0c7111f28fe5c64252a37853183a84406e08c704938229c16ce0ae71ec58865c4b2d203786708d75a7faf0b4d0bff830f44282233919268eea455e123d7851d8322c111623e49aebcc75c41ae0a169cebc35641372335c98ebcc95c5dae21971dcb4bb5e169a17ff11ab8abc418160e0b04b18238c14660f6305b983554102a324d176c4835e775626569fabc30041e9a09c116028219276af224118688ab0266af0af9040c48d5e2ffe0d5519ec820541cca233904ca83654779a0e9706cb82f9c7b152657840082d3448ae17fe992bc2004169a17ff048b8eeac48af0d5519ec8a1ec5e9a2f0d040a4fe5e11ea0c1697cbc5ffc601a0b5506834ee5e5e4e0975078b4ce5e1e9a0a0d05888ebac72e13597847a821ea4b2f08f506a34e65e620e17fe94cbc5ffc620e0b1690cbc3bc413060c7112f382ee410f20a7904fd8389c1a4e0b57046b85f3c3f9e0f2f055783abc175e0a2f0bff825d4165e0d55053283a846e4e08150497828cc1266096304718398c1ca60df306ac8ef9c642e0df6950bc3ac42fb1321790f482d841116098b06458362c12960a2b05f582c6c1cb6082b048d8ff5410ed3be78400832142ffe0c3d1be88a9c41e8a39a492f3cf99c14520cc707ab82b5c186e0d37059b832dc13ae17ff06aa85ffc12ea1fd715cc829941ab20ea110f482d84102a088b04c58d36419160d8b061e8252c14560beb058d8396c1056091b042b8ff54172d3e6785a68260c2ffe37a704e683674173a0d8706b383c7c12ea095f06aa832f41de6225b04b18398c6ba137a78bff88e9c188e300d06aa8381a474f0b4d04c189c9c1b9a0bbd07de821f419ce0c9f04ba82d7c1d4226a784008d62c714e0a81055882d94166a08731fdd831ca714f0831075285f54754a253106d94bc9e52a617fe9b93c345454552727840083bc42ffe0b7504ba8989c1902095106a883a9c1d420d5510e24849e10622aa51713c20c41d4a0bd49313c2004169a17ff12e383f14104a0a6f05b78c09c57a2202707094c09e1d422fc69013c258c14663e3097e3c3bc43fca0a3306998258c19c60e1305098c58a5b8f17d10bfa82f524b8f0ea11b034e71e1c82094105b8822c43fe20bf51bb84db1e10020ef1064285ffc45b633e30779827cc1be6096305b18238c1c260c93043987fcc11660bb30bf98304c548e2dc907208250416820b71045887fc417ea2285044a87f5419f20f7905ae83df2548f08010778832142ffe082107e08288416e217d10ff883c341a920f35052a8301417ba080295c3c3ac410020ef11e438abc445b60ef306f98258c11c60e13060982dc4106217d106188b7243fe20c211adc4f21e10020ef106058282c1c16090b04b182d8c11c60ee30ff18374c1ea60b1305b8820c42fa20c3116e487fc416b20c2111944c41e16aa2f829083c30c4129d3e07853482814127136078600827c41b0617ff157d893ec19ea0af5077a8299c146e0cef068f8297c1c9a288b1ac5891ec54f60e5b04ad8d42419160e8b05aa8222c1e36099f17bd82f0416ca0c410ff282444164a0c94957dc2c9c19ae0c2f06ac826e453d234bc927dc5ffc4ef6089f06af883ee48f63f7b953d8d4625ef70801199582a024ef73cdb06ac8a5ec4af60867041b83d7c1ede3dba92bdc99ec1001397b84388332252f70a9f073782004777609a70433899ee6b16287b05404a9ee14660d3304b18338c1c260a131b49491ee190a294914d24a1ee2ffe0d5519ec8ae2a7f77096305b187f8c122636929dddcf6ec1bae3e8b1445896ea7b77288b1cdd8fa2c4b770d1518154e6ee1002091f112d8d62c13720a8105e088b6c1c3e38bb10f48222c1916094b052883c441ced38bb84f88e4ec132221e905c882d841116098b06458362c12960beb058d820ac1236248110f54e4ee2ffe1ff7061e822f412ba09f107a68360c43d20b9105b08222c1516) (ReplayFast.packedGroup 6 0x4ae110849ab861eaa275ea570d398411e572e18600827c4190a098b04e582b6c12767b6106a282914f4c221e904688334417760d2707b383b9c134e22af07aa82d1c1d42082705d3839d45f063c9310845ed86ccc2081d054182c0cf4c243610773887a286c35d6107b3887a2bac30c0104f88321443d208d1066882eec1a4e09a705138209c455e2109045c82d1c11e60e750618939861dc63ea51835559861cea3c92b330d22841d425a60bd30c329c43d15a618600827c443d208d106688349c194e0f6707738269c455e0b47064283d347e020a83048182c0c1cea08ad0513832b419726e00bfd0c39d4152d5fa19efc83c7adf43388105e5820ac18560c8b06c58312c14760adb075d8dd92e7432ef129d0c222c10960c8b0625884b2bb43080104908c8a29b430c0104f88371415f227bf078483ba44cb20ca11cbd5c68642020caaa8d0c3214103a21090441825cc11e63149051d8258c1dc60cb9064587f8c15c60bcf044582dac613d62a1842683ad285431fdd05868248ab9430b4d075682ab413b174a185a68260c1f3a0e14a250c29942fc978a18600837041f4968a19c368293291430d8706238c032a143099106645828610ea0f16a050c27c4105609ab04b5827ac10b60d5b0fed8e4141e117b2186c5885b2b6430983299085ffa96430a6329105cc8614d20ee8a990c384c16262f2504b183b8c1de6090b1acc5d4861cb208f6aa90c321419f236d0a290c3214180a088d06a45a486130629b905fe8290aa24308010690831a282430ab904475f88613d60d5b1b608253413e20d8316318b54419462368ad10c396415ed6a2195c38db1a94433d9306055c88672520ee8a910d13045d265c213e10c2b841d4d5c21b2609d08498430ae107375d08613727020aa10c32142ffe0f5d047c8e9e2b043080106a08b72290430eb11e435c086190a0f4d0bff97304cb820b9907cc82b843fee0e771fad8f9f443d20f5505458262c10960e8b06c58312c18b6216d076d8b8b47e02082d1989597061d423063051783c7ca58261c1070f83d547eb561c18670887a41a2e088b04258322c189622db051d83b6c44b63f01048f82a0c12063312a960c338451160d16a160c2b84145d7cc1857083c7ab98330630642833841a2e54c1855c8263ac9830ae1064f51306169a09830fff82b94e8820dbd05de83ef410fa084306238391c19ce0ee7075b821bc183e0edf061f85f7ce2820c8524a098d0615720e4ea1a0c222c1316084b06458362c18960a3b065d83b6c7e02594187418ba141505494186708265ae2830a632f205450611ea097504cb89a9c16bd5e4184dc83384132e0ea110f48222c1316084b06458362c189626a7051d832ec1db60b5f1f80825d46ec94c4187aa8ff52e8830c8505a68260ce1020d9d05ce8310c1b0e0d673ac083514168a0a4514d49de0487025780bbc0c3384152d5781840085ffc1e7a0ef306f98258c11c60e630609824cc6bc943818bff8d7441cc6096307798b62aeb0317ff28c083384152e35d107318258c1de60d55065e54606190a6e81067082a5c15720c4eb740c20042ffe0ce1054b8a6a4197a0ef306f98258c11c60e6307098304c12662bd11af2572061de60df304b18238c1cc6365ab240c32141d0a0eb9065c8246454e20c68b840c7ffc7b7e0bdf0fef83a1c130e0e6704b3824dc115e0caf07778237cb4025d00b580c5f4c1066096304718398c1c260c13166e574061d424100b680c3d341b060a8307418370c5d0a0b431f3183d34105a0d6d06b483ba2c203335b0642504063ffe0ce12b008325adc0317ff06aa8cf64647d5601864287ffc41ae0ab9042756806190a17ff0fff82e641f320d4505228283c1eee09b907508338416c221e91b938325c11160a8b04c58212c1b3e0c8b07458362c18960f1104a58232c14560cab0775839ac10560cbb076d8aefc6c2609f106c18d3fc13220f09057c83714160a0899078c82d0c19ba29dc9a7fc27c41b060a51072a8fc045afe0cc5068282c141e120b43066e8243477e2326505c44b5fe13e20b4d07a687ffc1b8a0af9042783c2479260f8913df83ba41cd208ad065687f341cca08150519834cc12c60ce307098284c45020bd1067849efe19d217e9064c4aefe13e20bc904e483c227b7f0c2917ef839541eaa300d17c189d7c1ade0c5f06d385f5c1a5e0f9f04cf824bc160e09b9040083214507e363f06a2885f41d420ce110f48a65c15160b8b1a4483a2c1f160b9b074d82b54669a096307318384c150230ad1f688ae2a6c7f33d91fef8bd341d42323f840082d34102a0c15132b839941582286a941fc321419c237cd14cb4ff7e19c20b1697efcad7c4ebe2f971ccb835bc18be0da70beb834bc1f3e099f049782c1c13720d590531832141d420ce110f48f9f4532e088b04c58fa2c19160d8b05228396c10560cbb1c858bc9c1d3d375f85028fdc24ebf0bbb1ccb82e9a56bf0c85068a885bc1e720a4518b78f97c190a0ce105a38857e157208269f2fcde7c177217fb04938335c185e0ea10531887a411160c8b07758d2f414b20bf70bff8355467b2259e9bcfc3d341b063a9f0716824b41286084707578e67a6b3f0ab905274967e59b23fd69ccfc3a8414c621e904c58362c5e4e0d5f04ba8dc4a753f0c8507a68c47c1a5a0b2d04a38298c723e0d97055c8253a613f0801060088c7c18820bc104b482a0416720831113248c7e10020a41108382a0415623ac49c8fc23d4523f23d717cc4c47e14c609f106428360c403e0cf5057a82a1c146e0cef07268396c1916088b11f28225c15720f8e900fc338447de0c1705f38245c18f60ea11dcb8f62a47df0c85065c82ae41ab2356f13b789a4c1b1608eb074785ffc1aaa0c0107a68b8ac155208c7046b8355c67b20ea1179382054106e0e6505818ff5c7c0e0c5693b7c300413e20d8105c087f84102237cf05284d5be12ea088f05c783a845e4d316f932985ffa42df17ff13298300413e22ecf11c783e0410820e510704824241a4e08e704f38298c7f5e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6923e45c8a6160a25051c12588a616265b2107718242c55e16c29840083bc495c208f10798832c45159782984dc980a2b053282b16005a0a6898221090479886947925602990a191f2280530e7530505ff261f6a4fc9063897f829f930a9737c897e82af934ae10be88a6928f931fff11968362c1056092b0795826ac12d609eb052d8356c3fb60cbb1b0994b241bbe17df07438399c19c20c970750839d48982210904b982dcc11e60963047183b8c3fc60d1305718af44d593084f2564c321415722cdca964c27c4d9120cc520649152411ea097527a485f9c15f221e9053083c24151660c907458332c10e160c994369428281930c713f4491d24c5a24f4987da825d48982081d3c3851d2610020ef13ca48354416a20d67067383404184e454907da913044212640904b98c4c46e714549b4a48360af2930d8323249a52698a27e21339882d0c13e20d832b9882be41b120de905268228c1f220998a324c2004190a0fb504ba91304103a5f8906c38311c12020efb0783884241d62097307b98258c19c61fe3046983a8411e23ac506c2830c416b26408afc4c2d341306498921c482ef41f7a087d05af945041d620ee51ae882cd45fa20d62a1c4d462413e221e9044582a2c19160e8b06558332c11ee0af91ab49368293130ecf06e794626421270090be892b82fd130c85065c82ae41f8e5289226082074d51209753c3883c3ad5134c512b9882be4176d528987da829d4fc420e5522c882e3ad91309f106c1837141bf20a0505828341416860f0907a18383411120c853cf883ed411ea09752260974248c120cb9077d83b3c1b9e0c270667884244c1209d105c4834441f6d5d0987788260c7f7a3597078b8205c152e09971084835cc16e60b63047183c2c1a260e0b0ff88290c55e20bfd04468d0c412454609840083bc418e27df106a882d441ace0ce706808309cc812744107da829d487220fa6b204c84241ae60b6305c98374c64523f38b804c3ed412ea44c11084825cc16e608f325708a69412c608e307718333c3fc60d130571820c457a235d11664823c2fbe359f105bd8f9f443d20b6104458322c11965af0bcf8d0b44149959f187508f9f443d20b6104458322c11965af1047b82bdc1cea44c110848e6241aee097535f056bc61a222ea8b578c2004190a0b4d0fff828a41c520929069482ca414f6097b07a38331c1eae0ad7061b838dc1a6e0b37065b82adc1c020ecd053199d44103a09b925b8835141f0a0a45075083384eea14b71864288224185229a92eb883384dea15d71b71888cb41b16082b04d5825ac13d61fdb065d836ecc8a20c85063890ec41b0a2bd107098244c12c60b6306698374c43d2088b0645828ecd8e20dc505028255c3fb22ea504fe8220ad8e30cc52798825d43fae7871150b8255af0e30a692c38c27c443d20a61044582a2c17160c8b074583e2c19560ccb07b5835ac1dd273b10784826446ebe27bf06f45cec613e2080907d893d42876345b104ab828141b8a0b79316883ed41d427450a2d8c27c4190a09830bff9acc416f20cc5279883ed412ea1fd707589fcc41e12286d20588258c13a60c0b16f485f6465722af10be887fe413fa0b71052189ee410260c130bfa82d8c11c617e30449837cc1d120abd07ae8384281631fe32f185fcc611122de915c28295a9e634c511eb495cc67cfa40a0b398c27c41b0609f905e19a282d6630dc505828341413e20d8304158296c1ab60cbb078482d0c11120e0d16f48258c3fc6513105269cf844a09513187da825d43fae0eb12f18c3a8411e16e31842b83214d5a20fb5047a825d41bce1fd72ee8930c412ae0bf9075885f6417a608e306a989cc298630ef104f88360c53d2232d06c5820ac12560cbb21e883314120a0e0505a183c241e8608890706893a478d21ff104b1822c43fc60b7104e882e241a220b96a1e8c371416f24dd0aee8c32141b0a3db0a6e8c295c1de20c312a288336413ca0cd3056983b4c12c60b6307718384c18162125040987f4c1f662af106be82dc43faa3c19181c5ab4619c20de73e688255cc5a3434110f450b46d7c22504be68c3bc4190a0bf9185489cc47b62096304a98354c2fa60b6304718244c14160bd3157888ca465d208c4b7a8cf48c1bcd4f51846c88972eea30de7073a9d142cea35e51064285ffc17320f99042b82e5c18520ce106f383a8443d20b6104458262c1cea0c8b06c58dc9c12960a2b05f582c6c1cb6082b048d9310417ad5e518614826e45352625107da823d412ea0de70feb8ae64190a0f551e918979ac4a36451262882f5c1cea0ea11b93531461eaa2e2aba28c295ca8a30c3122285914619c20de6a228c33c454260cd8ac28c3ed47b7d68518ff882a041e1a0a9106a458146190a0eb105fc8a74416e16f919ab29ce845ed17791a26087ffc19c20e75064b5ee46d7220922adc8c98c411e16b91844687fc297230c2106345ce468b220e51049390e46505673e0bec8c396c1ab60c8b06c58236c1e76093b129a51646180209f106429cb841b1609ab07d5827ac10b60d5b065d836ecdfc20a3b071d82cec19160e8b06258222c16d6081b06cd8236c2fd6099b06e59684443d208d1066882b441da20e0905dd8349c194e0f67077383024134e0af1108482d1c12e60b7304798258c11c60ee307798344c1c160ae315e88abc46ba20d5907aa9d444148a5910ba88c3214d222225d0513832e4b223566104135a4462ffe0be905e3830f4157a085104ae8271ca8220a19077c8b412ac230b4d0fe682c7464c60972ad08c87a4180209f1046883344194e0f6707738269c15e20b47073a8f6faa8234811040c833147dd20e8d184293f8290230f4d05d4822b4f14209033150830d2bfc37fa1078f5bf86a7c26be0a7f0c300414060e8d065a83ad415420ce4adf0c39d496416be186ac8d2f4e7c353a110f454f86180209f10468833441c120bbb06938329c1ece0ee704d3894d411b60c8b076588abc168e0e752f7082074d5c15ee1864282a0c16060a27065c8209c1862) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb507ba825d46de2091f15e89601483f251f8ac02c32141d727ef8a402c3214188a094507a28abc418160a0b04b182d8c3fc60a930559831cc10164bf935fcc2b84134d4bf9840083bc415c209072cfc83ed412ea36f130808247c6d26482115238e71c150159f9be7c98be4eb7149f98fff9c7e619c20c96a8fcc8b6cd442225aa0fcd530419097ef99ec2972044b0a5368a77cc2b84113d76f985318c2f2adf30e7904bc99de28df34a3905729cbe2b5f3359f06425abe6b1f24af9857082a7ae5f31fff297cc2b84163d62f9856f8277cb1f17cf98fff832bc1b5e0c6f2c7c5d3e6137240f8aa7cc329cd27164f98758831d48ef178f9a87c85ffab1f348f905708347a91f33e93307c5c3e6185239d6a87cc2ff4854160f985319cae281f30a63349c5fde660d617d11cc45bde618b20e0ea7bcc39e412f25779861499de614c639d6a3bcc20041de20c8504c1830c416e21fe304098304c12c60b6304718384c19260d9304e9825cc181608930569830cc17660d0b04198b624d2426279054287fe42ff25c79052187fc4a84217f506be954843faa08c106d2589e61de20c852a3c8260ab8f30c312e505b1e6169a0aed0bfe830e2a8f308c519008a4641ef20a432ed0914843fe17079840083bc4190a0c0b07058242c12c608e3077187f8c19a60f53058982dc4543208210458960844f521ff0a1dcc84247b7d7db995e88d744db730c85065c9b0a2eb730c8507518251455e20e0b047183d8cfd720ae1044f9aae483730ce1074b5fae61e9a72b9069691ae41b2e0ae1355c82a7a8d730db9148f5eae6185222c92c6c5aae66ba20e7514455cae613724338a95cc30041e9a1fff0794822a41af60ac7066b828dc126e08b704db974e4103a5b390531826e4de722f1307749c684b4716f3987da83dd411ea097506eb82f9cdc720836ad9cc3ce4190a0a63219c823d4fa720be6a19cc30a4bc717d39855c8395aba7365390531826e418520d592eac594e61f6a0f751edf8375ab27379a90ff35a4e61852493986ac89dbcb1b15139855c82beac2735a21311c504e68c727e39867082d1abc730d592c6c5b8e6af922108a71cc39441f760ea70614918e613720d592134568e6710258d8b51cc9f1411154a398fff9de44163d523987629be82c4730b4d04c1963641b9a0bcd05de83ef410fa0f8306238339c159a683998318327c8072085f07aa8f62a807317ff05aa82da4100217ff3cd48343c19c20997073a92c84103a366539c882d7c14ca0c3d20ec8af441c26091306898258c16c608e30519831cc1ec60b351ae882ac475e217e4a0ecc3c94d5b235d1376cc398c1ac6096305b1836cc18e60b35073885f52d5b317e50519834cc12c60ce307318384c1b260c530729821cc14260b351a5692ca419e158d9840082d34a6b25d5905e283f14104a0c25051287fec1e4e0ed70be7827bc2ffe30632628829bc12de0b551df154d6614520b57056b8c18cd4515d59864285ffcb5320f99042c83514148a7d99272c8235c1bee0877262888cb442fa0d8b205082be466394e59a62c9716415ca5b99352c93144b452080eb52cc30041e9a0f29045485f5c71820f5527b457166a8b22e932628531661a2a60592a2ccba4c60c60e770ffb8fd6c465a217d072a9ce44f64160598bff82b9416aa4b992dcc99e641b8e65991ece59e66f35208c732cc8e302b7330e7b2514823ea97330f3739945ce663fc60a3305719fa6287330a7529945f666100e08a70fe782fbc98424699163659666b7c2210904b9823cc12c60ee30ff1828cc15c635d13f4cc20041cea0f252570823c42fca083110f251a661cea6829074756a6618020f4d0bff9f4a4e0320e2504928201c114e0bef344c83954fc420d8b050d8355445260e6eb44cd826496422c6d073a93082c133081d3a8c9f8841b160a1b050a839bc4212097305b9823cc12c608e3077187f8c1a260ae31636839d46ba22bd1256483a3aea3308010bff83d5454ca0d6f070e8842412e60b7307b9823cc12c608e3067183b8c3fc60a3306d982fcc1a2609b3057183c94d0320cd506708245c6ba22bd1073a92b242fca09650540820c45c4e17d506fa83df2d03308750532917a2e0330c0107a699da41e5208a90654839ec1e6e0a2d3fb483954f3d2083739f492c8410ea48e8b9f4c3d5411aa17d706eb83c94421208750532825cc12c60a3322f4c3a842fc979e9a4f48280ce1d271e8a4f4d07a4e3d34b211c60839d491d141e986c185ffc1c7a081d0774832ac15560eab06458362c1f160a6b067582f6c1e7609eb069d82d0c15060e8306e182c0c13860dc512bc82214147a0f911549523a611aa0dd6b874c207415060d3b1f9283ba2fed338c12bb48375c9ed37221040e96f82aed30e9d391059da684d25b69072a8fd6ab6d33063070383384dad20d16a9b4c5ffc1d7a09bd05ae83d747dc96d699fad93144e722091f3cb4831d496417969840e8f9f413e221e92cd48222c1516098b064583a2c1b160eeb072d828ec18b60cbb253490282b4d30c8504a28a22a94d3080905418e814e4520dc4a134c20041de20c8504c185ffc15ca29a93a5490ea42fc248a1068e83874421279a904b9835cc16e608fb04b182d8c11c60f3304a98382c98a20d0707928998c14862b3104028846287530b693cd4916a496420ce120149ce4467d221e8a2d4c2074b35179a9870c980a2b3530d8310f48298411160a8b04c58212c86820c8b07458362c18960cab0775828ec11560aeb065d83b6c15060e833680837141e46088505a18270c4af174a986428361c1ace0ea1067082a5cd6525fe1040e931446cca0b9f39c883c9412be0a650bf2824cc54f608e304a2837cc55116b29bfe492c82965309e932405cca6b4520e0ea994cf94c60d56329853a829947a317d2984fd8235c3f9e0aaf1831828bc1d4229a93894839d447f26f91060b5c4a69642081d1084931446cca09730497918a412c60f250519912828c53739105975e8a682420c84ad14c2da4f0516a29b5788275a9453) (ReplayFast.packedGroup 6 0x8e30771828cc15660b33057198cd4ec6a0916b19ac298c5352712507509cae41ab20975047a9e6a41e2e1fe70532820042ffe17e5079283a94e9420a81061e83a4410a94e35870b9d8d614c608f5395c598d610020b4d2dea82f141f8a0825051292794103a0a6304dc930d41d425834a61ac3ed41bca0a752a7c82dbca4727390ac1adcae412ea0b6f381ac3bc42ffe0d550bf2828cc1c66096305b18384c10e63d6305d98b71c56c55bd5864285ffc95ca2109068e83874183a097306b982dcc11e6096305b18238c1dc609e30ff183a4c14660db306f182a4c1726095306398344c14a60ae315e88d744d9aa0a63395c83ed412ea6db9256483dbc85ab53290742973561aaa70d4b66ac298c89aa0e750400890c41de144d5864283ce41d0a0ab9065c9d552e1ab080107789ad54758a5555041885f441f520a810ff882d942fca0f2106ea8fc22d6ab080104b882ac44c120a8104d483a941d8217e5071a8a04aeaab0e7528aa5555610020ef11d62820c42fa20a810ff88324459e15155b95c8356412ea79a905c795954a242375904fb5595610020ef11d62820c42fa26850b52ac20041de20c8104a8835441ea208a725728842414c6097306b982dcc12c60b630471826e43fc60db306398382cc72a72b904c183ed412ea3ac507d383b9413ca0bd5059a834d42faa0a23046189c02c72b0d4712cb820a4638a6238b6cadf084ab2a4205073755656b3ca0ae10537923e41f6a36f10638826e416d20c2906429aa54128a0f451578825d4123e5a6924108263c18627078b54ac298c12ea0b75048f907e49e2a0f4f075883214fe2a0d8504228af441c26091304b182d8c19a60dd3363c95844812b5c7904c75fc56190a098f2ce2993e29e2b0dd93bf283a84fef2358b04c7820041de20c8505a68260c18624215054283614770a4a210ff18204c12c60b63070982d4c10e6089305698a864b9425451056c958441afa08ed06768290c180a0e230ff883cd4126a0ab104ea82a041e820e88a10ac3214a82a6b0117848231416f2335caa0ac3214108a2bd107098244c1a260b1304b182d8c11c60ee3066983c2c1ea6090b22f25df9613e20d83066283814120a232d06c5820ac12560cbb078482d0c1c1a0b6110f48222c191608cb2d78839da8bcb2a1914ae82b62b3cb4ae50570829ba93cb0a6f05319cae41f6a0975047a82dbc1c2e17ff06149eb9412de0b5519cc5eb96190a0f5511318979a95cb6ce50600827c413020b0904bd91d12b9cb0ae104eb5b39610021fff27b2822041ca2092704538319c1cce0b67057397d941d4e40e5846a83dd4e9f15f6585729971489814f658600827c43ffe556504208382412120cc704b38239c13ce0c2935fc82b947b7e0fb50531839d4827155658fff9c594166e0bdf277c82b94d54a3dbeb8b2c27c41b061fff2932833d415ea0c3706778237c13be0c29393282b947b7e0fb505318b0f2e4cb44c5068f549963ffe4ba53b5283ce4f0ca0f57071b82adce38a09d7061490192f0cb46f9061497e941bf60a4718b78381c80cb0a6307ba924e2bf4b0ae12fa29c2041f6a760504f88360cadf20a632b92918e2974b0e55245092a941e727ea5237c830a411aa0f5528d29c2041f6a760534d2831bcbc0969a5853183144ae4a58d8a8d2c387cc452278d2d025fa963ffe0e3738e28235413ad76a5a35283d5c166e78a4a352d2a94a38a4ef93552c39d483714aa5a89293494f94a0a29073d92712f94b09f106c187ffcf14a0e7904bc830bcaef20caebc52c7ffca84a0c29205282f1415ae0a1f3492502968e4a0ab7040f9471414c60fb52b92c26e4ce4b5ec510f451c96169a7d250be68298ce5720fb5047a83dd47cce0e16be92c2b84d4524645307c5349610021fff044083204124e0e6705739a496a38a0a633892c3ed4e5715125840087ffc1caa48a1231282204118e0927073382354bb894625ad12828a493895a258fff9b0941eae082f0617832bc18de51c507da97812d84b7425061491092e84b1fff2a12c38dc15de46f8a212c2004169a08d507aa9a8a4cf8a51c505e283f14104a0c2505128207c14c609b91c0959f161f6a0a633b029cf14c1f246b906cb5cf16c1f20a9f053a826e461822b4aaee2c2004190208a7057392114cb8b0a6307da938e2f38b4b9104005671617f256c52362527161dae52b8b8e2c2b94d5e151c5a0e282b94e10141c5b76282b841c0d5ec5b51c8be62dd8b7c21295c82b84be8956c58605920846f0946c5877883214130617ff06189814416e208f907bc87f8c1486096305fe820f41c260b0b3dc8513163ffe4205046f5631644ba0b6b07b58322c1d160a3b066d822ecb2815f458fff82c7c113e0d1f04d382a7c82894745842391212f68b0c851edf8227c1c5e0d1f06eb8381c828a0d4505a2826141f0a0a45061492c848c8a0f55070f8dbc412ea091f07509fde48b094145a47c919141caa0f55070f988a44f1a6a04b322c23d4112d464587da92914155e3dbf051752916190a17ff2d4282e641f320d4505a2826141f0a0a4524229a11489820e2f078f9c112d08b44c107375211689820ea6b822c298c12ea0c2922608ba4c1c0e1ff7073b8dbc4123e232d06c583a8443d20b6105a5820ac1256091b044d8356cfef2088b064582fac7faa0e1f22c2c263c13060c312510833c43fc6081304b182d8c16a60b0b05698342c52ba0ad92a108a864f1f20a42ad42d13041d4e0f1f07038dbc418e20c29076a9321412ea091ea642c3214146a0a632a608971a890b0c0104f887ffc1b020ee10ff0820441a120fbb05fd8261c1f0e0e4704a39ac141f6a5b0505728f6fab60b0f7504835ac169a0a0b9906149741411aa090720828f6faba0b215b04dc89dba9a0b17ff328283554c4096505ac8282c1c1eaa74f8ac82c3454c452278d350282b945f064105873a8338418f55e0584f88360c9ef260f8bb02c281c154e0c2f06779e816143e60f8ad02df084d40b480535fc93be4f80a620585708241a840b0f752c7c5f016d5f2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x445d87ba829baf0bb0c850bff9de741bf60a472c0682e641f320859047d887549f3b0ae53c145de76190a7d9d04d7831bcb01a0d450522823d4142e439d07ba838ba873b682906475f676190a17ff047a91c7415ca0a6304ba906741b2e0a972c0695db417320f9904dc964e2833b0c8505a68260c2ffe0b6904dc98a741b3a0b9d042e820fc119a0ccd215a83e64d0e9629d864285ffc913a589d2dea9ed1417320f9910849e6a4af920c0eac4ec3d7caf9243b8a44ec32141e9a0d83052283914b01a4ae5063e829f41cfa0f5f1344946828e3b6b1d2c0683dd4153d6b1d864285ffc17320f99042c83514130a0f85052283dd41a2e0f1f054f87fdc1cee7b45040e826e412ea091f0750887a4770a088b042587f8c10260a1306458312c12c60b630671832ac1db609d3056982bccd83a4095058e5b076169a0f4d07b6823b415da08ad148c82ea4e6420f4ea40ec3d341b061fff04ce8317414ba0e5d06a182e1c1bde0c3f05ef823d4190a17ff074b94fb4173264eca9f6c32142ffe4ae53e7695db41c3a0c1d10849253412e60d7305b9823cc12ea096305b18238c1dc60d5f04f187f8c1d260a3306d98378c15260b9306398344c15c657c93976df6e46ba20e85055c97352f9db0f75044f573b68cda44ed06f7830fce75a41b8b276c3e645bb944ed8fff9aab4e1da68ed876b83adc9d9970edbfb68329c1dce73ad3f1c5fdb63ffe476d0bef82bbce75a71f8abb6c3214a75a17fea3b6c30a4e6da0e470670921b418f5736d85b483564bada0c2f060f9e812badb0ae122b6820bc3fde081f2c149cae28adb09f106c195be41372516d053195c92a2db0c850bff960341f320d450522999b41a1e6029064f599b614c64e58a336c2004190a17ff0fff83c041dc20bbb073d837ec100e0c87074382e1c148e580d05cc83e6411f60ae12d148381a90db0c850bff87ffce75a0bc506038329c1dae082f047782bbc1bde081f233a83e64137258293d5c5ceb6137243aca9d6c21641a3a4ae4a1d6c32142ffe1fff381682e641f32085906a282914fd5a0d7b05638335c146e0937045b826dce4597ead87a68360cf55a0e2d062e829741cba094319ee5eab63ffe52ad3556c299c11be0c293b7c54ab63ffe742d3c5687f7c130e0967065783bbc141e72f90572980a2f15b0c0104f8934b410820cd105688382413ce0bc735fc82b9414c6672d073a9c202ce5b081d10849631412e60b7304798289c12c608e3077187f8c1a260ae334c6534b6180209f10bff968b43fc2081106848251c890a0b3d06149741411aa0f55048382c1c4212097304798258c1dc60ea139cc568b6a45a0c2f050f9c8b614c64338a916c27c41b060a632616839e412f270f8a616d5c94f571742d87c383d9c135e0bef041f8383c15c26029078f5c0b6169a09830fff93b34b79a7bcd04ce83674173a085d07c383d9ce1997bcdb5e692b92b79b0adf26465af36180209f10fff9d73410820a0907048259c11ce09e73bc65d7363ffe79cd05ef8298ced9979cd86c187ffced9a0a63043182e8c3fbe0987065783bbc50560b42a766c3cdca57176cd8600827c43ffe6d4d072a9b33410820a0907048242412ce0f6704738279c9f196ccd85a68260c3ffe7d4d26469bd341b3a0b9d042e83e1ce19b09af05f7820fc119a0ccd343a8377ade9b09f10fff92b94b69a0d0904c38251ce9f15b4d8fff98d343fbe0caf07779ce32c69b580d14d492be2fa9b17ff06aa93be2da9b0f4d3a26838b4133a0847047392b94103a7e4d24a6caf441a2608e305b9884249df17e4d85708227c4212097305b9823cc12c608e3077187f8c1a260ae31ae88c30415065af921cc8357c1606698d04e75d1361e9a4c8d3426834b4128e09e733925a136180209f10fff95e3410820a0907048259c1ece4f8da5729de36f11a6bf8abc6c7ffc931a0ddf04c3832bc1dde4ae539c6dcbe44212097305b9823cc12c608e3077187f8c1a260ae30fff98b44159e698d873a9f6e2931b09f12c06834241f0e44853102832144212097305b9823cce9f20963047183b8c1eaa1fe305198344c15c60b0715e88d744a2727e98a646c7ffc150e0a67046f8277cb019788d864285ffc15ca0e1d060e834744212097306b982dcc1ee608f30531826e412c60b6304718338c1dc609e30ff183a4c14660db306f182a4c17260c730689826cc15c6640d1ae88af44fc1a0fb504ba9f6e4959242d504335f8369c1a0e550614968329c1b0c292d069ce441eaa0867319482e9ab41b0c8510af820041de24399066a8219cfb220d4d04fa839d4424e5b91183559036168e0829047a904e2b01b09f106c19a7d419ea0af506438319c186e08ef06778337c1dbe4ae539328842412e60b7304798298c12c608e3077187f8c1a260ae332fa8225c105208f5161e597d66ba22bd1073a92b241f1d69f5b8fa927d6e38a5ce4b8fac2d34130640f506e682ef41f7a087d07c18311c19ce086f060f82b3415c20c9f0531973d4132e0829047a836e4c2715cf584dc8321418520d59341c83ed412ea44c105af9c3d4c68226a6b87acd7441dca09e5376c503d610020ef1233a83c041bc20be10bf0837ec100e0d87048092b94a6ea40e5070354dd6190a17ff05728307442120d1d06b98298c16c609b905c98254c15660c29219c8356412ea5b9907839d9d41a7a2119171883462eceb17ff061e8299410a9467585a68260cf96a09cd06ce82e7410ba0d6704d782fbc119a0ccd343a82a5c10520a63047a836e4ea425a98b43adf3042ffe0ae50531835542ffe0b69395c90ad41f6a097504af966d46ba243b5055e83bcc44b6096306c98394cc90143b5864282e14128a0f45153d8ee143fc6096311a483a94894159b586428398c1ac60f6304b182d8c11c61fe3077982e4c12a60d1315449920457a20b851b4982464f38a0eb105b8830c4189d42b5b7bc92e62f96b09f106c1992d41cf20979061795de2c96b17ff36ca82b94d4aa6635271a92b9442120d1d04b9835cc16e608f304dc8258c16c6) (ReplayFast.packedGroup 4 0x35d13d148223c18623ac5066c83ac4a2420ea906a789cc4465a0df706c5829a45a460a050415826ac12d65870bd5ed6144e5715abd857290b02d57b5ced07da98af41cf668ecb15ec300413e20c850bff87ffce27a0981077082c24180e098707c38211c1c8e448507ba8241caeda0e1d060e8842412e60d7305b9823cc11ea097504b182d8c11c60ee3063d8221c13c61fe30749828cc1b660de3054982e4c18e60d13057195f2457a272ecb89ec300413e21fff2a1e821041c12090905dd8329c12ce0f67047383b9c13ce0f7504d3823d412ea0b4704338f6fc190a788d108482914af91543d864287ffcafba0c8704778237c19be0adf076f932341a8a0a4507c79df741eea0d1ebbeeda0a4cc8957dd864287ffcb3ba0bc5040383bbc17de17ef060f8287cb01a0a4507ba839bce8822109047a825d4122e57c907b756776190a0b4d0bff87ffc903a6add06e6836f410de17df2c0682e641f320859068793e741eea0c9eb56ec7ffcb4ba0ddf0fef83a1c195e0aef0fff82da4a5f20c850bff87ffc15ca09b906ac9e6a4141e0f99257283874183a210904b9835cc16e608f304b182d8c11c60ee304f187f8c1d260a3306d98378c15260b9304a9831cc1a260a53057187ffcd2ba0e5f06ba99972d2bb0c850bff827a493f22bd13edc8d744fef26481256483a141a7a70d4b32ec325c57a235d135645697610020b4d3c2e83f14104a0a250ffd827bc88ba745d047a8385ae8bb097505b783a84e069)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9830fff9aaf417720fb9043c831e414f209fb05fd8349c11ae17cf0fe783cbc115e0aaf075782ebc1f5e5abd05178298cd0fa0d4505229cae4f57a0fb5047a884241d420c1704b98258c3fc62a02b43ec5ffcf57a081d060e83474421209b904b9835cc11e6096305b183b8c3fc60cd305c98254c15c60c29395c835641f6a0975047a82cbc182e) (ReplayFast.packedGroup 1 0x287e82d5c93e950fd840083bc4190a17ff0fff9d5f419020e5105f883eec118e092704538319c1cce0b6705739603417320f99042c8371c9f3a7c20babec3bc4190a)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| neg 68 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| neg 68 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| neg 68 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124)) (b8 : f 8 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b60 : f 60 = false) (b68 : f 68 = true) (b72 : f 72 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 79, 85, 90, 120, 137, 145, 169, 180, 193, 206, 249] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| neg 68 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 120 ||| 2 ^ 137 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 249).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h44, h79, h85, h90, h120, h137, h145, h169, h180, h193, h206, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R0.H1 := by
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
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b60 b68 b72 b84 b90 b96 b103 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7d07bd408ea087400750fdac1f680f6a1bb505da01dae1db40db502da826d006d61eb40eb5035a86ad02ad780ad072d4196a04b408b5005ac3e681e6a07350d9a059ae03341d35069a814d024d601341e35071a818d068d7c1468046a1c35061a021a820d600341fd507ea81f506f5705ea01ea877541ba80bab04ea00ea87b541da80dabc3ff835aa0ad5016a0e6a8335604d408d5006a87d503d5703aa0daa82d5406a83aab02aa04aa83ff402a83cabf072a032a8695414a804aa1c5583150115410aa00541f95c1f280f2a1b9505ca01cac3b281b2a07fd02ca04caf00ca0f4a86ff41d280d2a1a9582a500a54392a0c940495c1128012a1f15078a038ac17f8362a0b15018a0e8af834501454122a01141e15070ac0c28342a0a15010a0e0ae0c140415040a800507f960fe407e50df282f900f978779037940bca19e401e587b903b940dca1ae40ae5c05c839ca0ce502720472c01c83eca0f6503b20db2fe0b6403650eb283590159407fb04b200b2879941cc80ccb86990299404ca1c640c6581190219400ca1fa40fa5e07a41ba505d280e9076941b4b02d204d2806943d481d4b81a906a94154a02a41ca5832901294114a00a41f25f0792039286c941648064a1d25834901494124a01241e25c1c480c4a1a2505120112c3848184a042504120012f0fe207e281f143788178b01e20ee2837140b88138b807107b141d8a06c41ac582b100b14398a0cc404c5f8231003143e8a0f4407450da2c1688068a1dfd06fe02fee19fc09fd0ea283510251601441e45072281910691782910091403fa1efc0efd0e22c1888088a08450022037ee1f840f8503c286bf06e160b8403850ec2836101617c1308030a0afd0f42074280bf61cfc0685067e86a1013f7047e054280a1401f8390b0fbe0642812141ef80efbc36f816fa1f0507820582c06f83afa030506be02bee097c1d0506828141004161e04017d0702879f01817f839f06814140a067c1a7d053ec0408380a0c05013e0e3ee080400050ffc81fe06fe60bf803f90efc831f011f7821f037e40bf2007c19f90fdec1f780f7a01f90f7c0ddee06f81af9017c873e033e604f808f905de803e00ef7c3ef03b7a0f7903bc06de816f609bc1b7905bc80de075e706bc02bc825e403783d7b075e035e86af4157802f3c3cf01cf206790d3c053c809e61c780c79023c80af072f7043c003c87ee419781f73025e03dc86ee417700773f0edc06dc816e41178137201b987ae01ae4017a1f3c0f3dc0e7835720ab9015c0e5cc1970367a04b9045c059ef019e0e9e802e43e701e720d3d81ce06ce416720338053dc12783a720d39009e029cc127002721e3d0f1c071cf818e068e41c7a0a38063d011cc387018720439041c001ce1fd81a3d07ec81f602f660a3c03d90eec837601767808f0276403b21ed80ed981b606b6415b202d81c3dc39b019b204d9046c006cc18783eb20f5903ac0dacfe0b5803590eac810f020f4007b0fee02ac8256402b03cb383960196434b20a58025987160316408b208580059e1f980f9903cc86e602e6407330ecc06cc816641330033387a603a640d320fdc1a9982a600a6439320c9807ddf024c044c8026437b83e320f1982f700f740e321ddc1b19c163006321d1906ee02eec13b803ba1edd076e036ef0d6e068c81464123002330f0c056e8186434301433808607064183202dc1cdd8206000643fd20fe807e9f86fa0337417d203e81de906f4c09b80bd219e904f400f4e1ee80ee9037486ba02ba608dc00dd0174873a033a7813a07d7411d200e81f6907b4c0ed036d20b6901b40eb4e0d680f5d03ae86d702d760968035d00b4875703577c3cd00aba0e6904ae0334869a60a6802690e34831a011a700ae0434801a43f501f5303d40dd482ea407503b53c3cb81b5205a904d400d4c3d501d5206a90d54072ee0aa802a9032e872a032a604a808a9005487ca03ca7fc0e5036521a5d0594052e80ca61d28025d0e2e834a03177022e042e801743f380a5304940094878a41c500c53c3450145202290e140614810a600281fc907ce83f201e7703e40de482f24373807930ee406e48172413900393e1ec80b9d076480e7076741b3b036402ce826743590159380b2073241992019c04c98232003243e921e9c0f49e0e9c07490da482d200d243a9306a4034e86a7412900293879202a74053a0e48064986920292404921c480c49f811207274109200481f8907c4c0f10193a049d0dc405c4e089c03890ec4836201626098801890f44802703a2787c701a241e3a071c1a890d8ec1510163a031d01440e8ee0d1c1c89064481220222600880f09038486c202c27c06100a3a1d09048e068481426090801090f048382004770f0e070e8187434381413050e0104808743810383bc18381812040904040004c3fe0083a0ff103f8040ee001c1bf105f880fc077c60df005f10cf8827c007c7f0f780ff683fb41de00fda06f186bc02bc437da0bec03edc3bd805e21cf106f60678c0bd833da09ed02780478f007800f687bb41dd80dda1aed87dc03dc40ee21b700aedc16e006e202ed0eb806b8c0ae039da0ced04b80276f805c023b401da1f6c0f6d03b6c1ce00ce21a7105380138e1c700c710db6811c021c60b6c036d0eb6835b015b787ec025b402da1e6c0fb181ec06ec4176203b01db1c1b601cda05b104d800d8c3d601d6206b10d580558fc05600cda1cb10d360536832c6026c1c6d0636811b021b70036025887eb4116001630f98079881cc436601663c06603a620d3102980498804c61e300e310318868c028c701180e18830c40860106300180fe883f441f580fa3e1bd00bd101e881eb077441ba302e804e8807443da01da381b406b4415a202d01cd183340134411a200d01f51e1bac0f5103a886d402d4603501d5106a881540254705d600a8879441ca0075b03280d28876b414a01b5bfc04a038a2045102d60428826b601ac00510fc883e401e470dc805c880e443b201b2302c804c8806443d583d23c1d200d221a910756014881ab61aac1c910648812402ab704480156802443e20395b07880656812b436201623e03101d110456802b07cb41e5b0688039686cb416580223878400cb41c2206101d2d834b014b434220a10092de0210012d0e088304010443c5b07160316868b41458045b870b030b4085a082c002d820407f3400221fe00fcdf81f306f34179a0fe007e10df0c17c007c21de106f002f0e09e001e10f7083b800f3606e01ae10ee682b800b8783730738419c205cc04e10470c01c03ec209cd00e60f66e0f600ecd03b082d800d8606cc1d6106b0815802587c02c0359a0acd01660e66879860ccc0e6102668233019870d3005308098438c018c302300430803343e981e9bc0e9800c21fa107d003d0c3740369a0ba105a601a6e1d4c03a10ed08353015360da0094d02d0826800687f0f500750805343c981c9a06a186a802a840542064c0ca1c0940349a0a4d01260e26c1898089a084d00260fc6f07c603c6802843e401e42072186c802c8406421d201b8dc1a40171a038d0ec606c6c12400b1a01210f100710f818806884144202201c210610c0840104200210fe007e0e07c01bc104c6806302f061e8c0e8d034686a302707807002a34051a1c8c0c8d87b003b040d821ac0048dc1118158202c10e600660c01183e1a04c107860386fc3618118200c10fa007a081d061b400b4101a0875007107058601868310408803a1b04200020834341f000a1bc1218021a1e0d05c0070680e061d800d8104c0806007a0707400340818343500341b05060106870340500181be1c800c81024082200103401030f80078081c0436001603820300c043a020d0005018240000343fea0ff407f5e1bf4010105fa80fd077d61e000df50700818006807050002fa867d40400380304fa06008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27c98bff8ecc43d452bc985ec89ec4479308830f1e4f7262f360c2696e4c27b4496135c98bb885c2415260c9106a887d6c11b6169b04cd878ec117609870b3382e1c10ea22010f7a82bd416221eed196885d243ea6089d19504dd261802166704b385a6c3b361f5b0acd8b52616a235498488823024a930b030f1e4e5262b3a091d0ba44c5262d36166690a4c2004173a17ff0474833a417ce39710ae18e98414153c49851987d4a58930b0906528306c12361673047985b2c12162f8986c48309412c9278986648259277130bf31f384ae2610022c610f4048e262df20a849ec4c2a6c2b36169b0ecd85f1c12ce34c098c4ccbc41725218984b98206a7d13097304754ba263ffe099705468595a751317ff0b868590c451317ff0b5a8acc43d4534898fe58922612e6092a9c44c5ffc161a3d71159885ad27e1317ff0ae1832e26e130c930bff8270c6642326105c948c26124a15a89e84c59cc3dd52d098b398d426181639709284ce5c41411390986008d7843b36159b04608244416a21f5b056d85a6c2f36166706138e7825813080105ce87b54134208dd0604879ac7fe3167305f94bfc661c20cda9bf8c5a84197127f185ce823746642177d065c48fc6161a17349ef8c5d243fca24910f1d497c62ce639f185c585f6253e32791046d4c7c62f8a0b9890f8c766c2b353ef1868e826725de3397106044dbc61a5209649378c7f4475e31e8105588362265e31673060d48bc63d021eb11678c2f441b1134f18f6185ffa49e30973050d4e3c618120a090fe88362415620c310f404ddc61622174893b8c59cc3dd63d7095b8c25cc1755337185b9857ac7ae317ff0ae1895c26ae31fc10f40495c6161a16a29cb8c2c24194a17a905d4836227ce31fd105044b9c610021e6105b087a0274e309650ff982dcc13952271840585dcc18552c718600835e43fca3fb1042c8230410ea3db09fd8c5b6417720c390fec49ec62f3a0bd90b7e85b626763176d04e448ec63fa20d889ed8c5e745d621e3d062c85b643bb21619047e87f642f712eb18bce8795412321ef50b5e82f62656308dd0b39879aa79630a2505c94b2c62ce608ca9a58c25cc3d5524b1856d8cb442f361eed1058c309c3b393f3185d0824225e631d9b069d85d224e631d9b061d4ecc6156a2b318af582dcc10552331846e8590c3d452d3185b9857aa6a6337810ba4494c63dbe171104974a4c62e120a93069d8281c104e09671af085d242b3a09a9068e87f9458630c330fa94d0c6155e17110fdf4e0c62e120b510fad82b6c2d36179b0f1d8309c54213bd186008e7442e821fd70fbc8a7843b360cdb05a84e74643a21f7919288824243a326d112288a7843b3636809368cc2443b3608671ba84cb462e120a930fad82b6c2d36179b0f1d8599c184e17490fa9834742b39375194f085c4c3dbe092f1dc8827147ca2159d061385e6c72a30adb05a84a5462ce60b8b0425892827ca317090549822cc4fc21f529d28c766c19b52a518b9287d4a64a30b2f0497827b453c21d9b1af0491461802179d048a82c543dbe09ed0ece899842de9279184cd82e1a7723170905498e2443b3a159d0f768ea442e921e3b059d85a6c10b6080706b387f944d2316b30fa94ea462e120a93068e826a43ea61fe50b33892462d3608069c48c88442e1128918ecd8209a61232e110b84482462e120a930fbc82f94165e162f049787cbc53c21d9b069d8209c12ce35e10ba4856743dda3e11868e87d4a5c230cdb069d8209c12a22a118ba487aa42b3922118be38309c144e169b0bcd8216c3c760adb0f0385d2412a216a90ff249f862cce0d670b4d8216c3eb60b3b1370825426bc3082704b38e78644021d9c94f0c5e74124e08670f1e85c4c19fa08929370c7aa42e913ae1860085e742dd2081705eb87e3c3e9e08f91b4085b6461c31d9b05dd4838616120ac90b648574a6ec30ca50be28361412092b618f0985c4c46c3179d0bd38319c2d36179b0b1385eec3c7a24c10b2c877625cc30c9505ba4d98666820b929330ca284170d3a6184b98312c1971326186b582dcc2c353c61850c857e258c30b9d064985ffc14e627a11a904c186173a0c930bff8302c444227a18b3985a0c3d062b0099d0c5e742d7a09bd04494b686144a0cb89ad0c32942ffe33410b518c2842b4a3ea1850d8786c12e61773062587e2c7f0132a18f92856a2454308011a0082c2259430a750fda4d2862fb22d009250c5f642d7138a18b8c87d625143099b0fe34c286194a0b9d064985ffc194616a30b418ac863b660b929990c2e74192617ff0f418b7026a430ca505ce8324c2ffe0a7306b987dcc2ce60b73047987bac2c36176b1de048886194a0b9d064985ffc1816160b0485859cc16e608f30f75835ac12363bc199a082e4c3b6637410b518b7062d8608dc9ae0c2c243ffe0c5f06c44a70610720b3898e0c5c2418d21e690ba44bb063c760d3b0b4d8766c2f4e09271160c930411253cc185848c304192534c19100856724983179d0f818340c3c7930c184c98362241830b09064987a2417253741865285ffc3b660a430f514cd06194a17ff0ad98270c2d4535418484834242ce229418b9882302628329810bff485062f3a17c7041385a6c3b360a9b0b13830ec17761e3d06848340c47021dd89c20c22541aea0c4d0ae0830427f0317d9065c4be063d221e809bc0c5a6c3c752781846e8ee063d022b818bb5823cc3ee52381860085e743cb216fd04608e6063c420bd894c0c590c12e9318185818776243030c3b1f40c23042ce209089b40c259c44022c809d40c30042b360c3b0460829c412112c81866d834ec104e388185a883544610317090ace876743d521fc90ba449c062ce61e2a9d80c5a6c15352b018f758328a66030ca505628261412c92d01865285ffc3cf208b89c80c3294144a17ff04e187ae27c030a5904604b8062e92360185c8823024c030ca50be285a9415f215f89100c900415253c018528826e43c713401940087a02480317b3043987d4a50030d7305b98582c1b11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36e58ecd88b924dcb0a9305038259c65cb37a50ff248b9619f61efb11b24b3963ea61f250ff2493962e1208070f0385a6c10b61e3b05138e5226ecb0d89066285a3a76cb087905dc827f4178523658b7c832127acb15cb04b24b59642ca0c009ab2ca594192525658ae585dcc3bd5296584258306c5d89216586a882d442f2235489b32c306c4ccb3d090b514e9965b8a0c1a9532c5e741776092715e44f19618020d511742891962f2208c09c32c2c943f221fe51622835427f4b1eb30fa94be9612e617f29bd2c27143ea527a58f7587a8a774b09671e948d782674b1619046048e962e120a9b0acd85a6c3b3608071af08c69610521fe490d2c5c2415261fe50414857143d8a32a49552c5cec185132a58fec87d4c714a1e9d05598f51419e138a58b8482a4c105215c51f92cc6a43d392f258ecd834ea6e4b0d31046049c962c3216d89d92c5c2419b60d3b18b448c963f2217489e92c324c2ffe1f550b9a85f2c1056167305b98306c2bd60b930f6185a8a744b166704b38359c2d361d9b042d87d6c2b360b3b18124a09612e60b4a9812c30042e120d5105a885e443f2233289de2c30041aa20b5105d08288411812dc58b398352a6b8b0c9305058242c12e608f306258246c5d8b0b931b62c32942ffe09c316d04ab16198a15f89962c5c4416a122c5856d8f7243b392cc58fa982bb43d3924c5993082372718b0ac30bff4a316143217f89862c2e4c6e8231f89fa2c2a4c140e08270ff2830cc13392b45842c87762668b1f55142248d16161a17fe9ea2c7e642f712d45862c878f26a8b0b05058c85b62728b087504fa4a51619c629e098a2c5c2452621d9b061d8242415520ca90ace87f94448b0a27042d8781a588b16070bcd82b6a488b0ca90ff24e1161552159c9422c5cd466e2082a9022c5e74136a0afd0bda4de1657721d9c93c2c7cc418513b858b8485e74152617ff0fe185e4c2d66099d0fe4827b4630b1e39059c8fa163b7a0b429742c784416a1368584cd876ea4d0b16210b6c4ea162e120a9b0acd85a6c3b361f5b069d82d44710b0d110ba44a2162e120a930acd8f6243b361e1d069d8259c6bc23d290ba448c1610021761183c4b4163ef20c169a82c2e2c109634a09c82cb36473b12905926089aa2620b1fdb061d858ec2d361d9b042d8589c2cce082705338a4e2780b0887054385a1c2d361d9b0bcd8589c2cce082706338a4e26ff317ff04258232c3fd60cb90f028581413861db10ef1497e6194a16b10fe28581263f30ac3046e487e610020a730f4085a64136220b89d7cc2dcc55f3161b1df44cbe62c9e0c83060085e742dd21ee90b27857642f5a20f98add82eec2f76169b0ecd85e6c2cce08271af08319c67712d7985ce859f43b3125799df48259272f30a7306b987dcc2ce60b73047987bac2c36176b1df488cc264f3179d0fcd88ee410b61703048182c9c3c79287984b98332a60f309610f40481e6691217349fdcc20043d0208e113dcc29cc2ce616f295dcc2f242e9133b993548567247730a9b0acd8f6242d361d9b0bd38259c4d5235e090dcc2de43ef21fce975cc2004194a09b10b5887a0445420a730bd4894e259730a7306b9859cc16e60bf30b058bbc24173164b0465833e42c0937398ba4878747a513b398b3985b2a56731f730f404cce674720800919cc7de43c5d3d398bd48b4e63cd621d9129cc59cc771139398ad087a025273179d0bd6876742b3a26a91b1cc240c2e061e3c9d1cc29cc6c521e80991cc7d6410020b9d0f8c8e28411ba3fc90f404a0e610020c930fff856c42de21e810f4a832d4159a33d986268593415a608ec96ecc302414121eb11d744e766173a17ff04018e46243b30b090f35835ac2ce60b7305f98582c46b132d98bb58237245b32e711e6ccae0468b12cd9847985daa69b30b9d064985ffc2d061e8305514836618621e951b744bd663fca08070b0385a6c2f3637291ca848d661b1239710f58830226ab317790f874956616521ecc9cacc5de41a5d2959840085ad4156a2a590f4a85b54770126598f9e879f411b92a5985ce85ad4156a1695056a8237268b30b9d0bff8300c3ffa08dc982cc2c243cd60d6b0bb5859cc16e608f305f98582c3ee60d891cb88b9c43d6217f09cccc5ffc2b8615ae98ccc30042f3a16e90f7485b626d333be9134cccbc42f953a998b398302a55333d0906054ca662f3a0a9306098584c69331f530f1e8259c3b360926984cc7c743d392099854982a6c2b36169b0ecd82d9c12ce3c48998cc2bec78321e1306424b4662dda0c9d128cc26343f9939198501823725233167304b98306c13d63be90f514d8663b360966930cc21b42f5a080e950cc212c1836390105c94f0662bb60afb04788221248331709054985d243d520d1d0b2887d4c3dda089093f4c2a543d013be986528324c2ffe15b315904f7a62ce6171a96f4c20743e5135e98eec85a6c2b7539e98b8485d241276099b05ad821425dd30bd11b74c5ad444e20a089d74c56c4186222a09974c57b43b3a099d065687c7269d317ad1bd4493a610020b090bff82c347ae230611630857ac72e20d89173882dcc3fe6082b050482ad417a23969866a87a0252d30bc30bdc4c5a62e921f9106a84f9a62e1208db0fe3835443d52099c9534c2d4453e216f49134c7f443fe13c6985848306c1236167304798342c12160d891cb887f44139137a99b40826d43b360a8695d4c201c2c0e1e070b4d85e6c10b61e3b056d8289c710131a98f0e87d4a435317ff058687d54595216a29354c2a4c11261f130be988aa611661f529e54c27241b112ca98f75859cc14560b2b0fda8283261530bed04ce482a61a1227311b404bca610b60b269b94c30042e120a9b0f1d8cca6118216110ba44f4a62bda1f529694c2dcc1a5535298fc28eb824a531fdb0b4d82bea52530a931c848dd243dda1f529714cd0a410013629840082e741926084b0f358237466420d831a14cdfc42d71242985ce8324c2ffe16830f418228a7f931fe9046c4bf262dda17489be4c59cc2f95) (ReplayFast.packedGroup 6 0x1e2118fe4aff62e261f130f5e8338a7bfb277d0f274b7f610020b9d050a8edf42dbd29fd947682e4a63fb24c105ec487f62e12167b0f3d85a6c13361e3b041d8301c2e923cfd92228242259fb1709046d8336c13361d9b0f3d830ec167215c906844ddf6108a317c93bec7d5476fb0ca50bff822547aba17350ed9820ac5a6224ec9cbecd6847a12350498bec5e741526347d1d5e87e8c10c6170f0639821b4590217130ecd8219a68fb17090bce87f74107a0d0f0639821b459021d9b0acd830ec12120d091de2892743eb60adb0b4d85e6c3c760c271c2285d227d7b0aed05a687d4c116617129d5ec30042f3a0d8d1e768e2f43dd20af704368eb82717b170905498ba742dee1df7048782c3c3fee0c73161e82e241a220b510fad8236c15b6169b04cd85e6c10f609c70b33879ec3e4e1607061387f94743a179319744b0f61802170911ee87f94100e16070b4d85e6c15361e3b056d85d241aa22e851b0048f76152621dd1af68354416a2301d0b888f0743ea521dd8b8483294152617ff0bc98234c6aba38650b54826a43dee0d510f3c82b6c2f360c270ace82674195a1eed05078303c2e1a089516ae8f5763eaa2aec96aec5ff45d19355d860085c24194a17ff1d4285d243c76093b069d85a6c13361d9b0fad856ec2ff6174705238354416a22e851e32826342e2208c111a2822943dee0c0f05d087e843cf2089510ce8283c3eaa2aed0bfe8e252433b0cad0f09828b25d3b0c01144e87e0418e6086d1b40882a43b3609db0458892762e1215c9164a4a2762e120c7304368da04575220a90ecd87f942b360c3b04848ef1419521f5b056d85a6c2f361e3b06138de127c3b0d5105a88ba141a222e009d0ec2a4c47da1f53041c8ee12783b1709054985aa42d6617491f8a878ea603b17090b338359c2d36085b040382cec3fca16a90ba448fb615263a2515288a0326bdb1709054987d6c15b6169b0bcd878ec2cce1607167285d2275db17a104604abb64f1a3d249976c5a6c3eb63bc49e76c23142dca0d651876493b62ffe3d251476c790c3d4530ed92d6832b46d023ad516f28766c13b60c3b052387d1c6cda396d0ffb8263478d9396d860085c24415233ad0ee487e041161366d860085e04111e0af70f62822c441513c6d860082a4c675a16f704e287b143ea632d10409878741aa22e85061682e84118133ad8b84882a412121dc911568ef124b5b0c010b848e2b410da368110548766c3b9209db115682d44144208b09156c2a4c15b632d10bcd830cc416138ad865285ffc19ee16f70efb8243c2dae15e7050785fdc161e1ff7057b827143d8a09f71dc688d14545a1e790f7b8ec947e1a1d9b049389302545b170905498bb34744a36751d9287d4c3b36390d0acd82eec124e171116b287d6c11b60adb0b4d8266c2f361e3b043d82dec130e0b870b0385d243f222c709766c2c242e120a930f7b8b18460c23f8d060785c4416a21f5b056d85a6c2f361e3b0b338309c2e921f530514834741b12099d0f18825b45c9a254d840085ffc2b86334510d487a545f012e4d8400832943cca3be9060d8586c2ce60b730f798342c2f960d6b04e48a96415820a109fc6c22543eaa334513c6cda642e693b8d860085c242ffa2e8d06a882d445d0a163905ec856ec2d36218d854d878ec5c012e8d860085e743eb60cdb0b4d8766c1536162705dd8776417b21e190b0c878f43cb208c09f86c3004764a1d9b1386c566c17762b0d8eec82f6410b233a49e86cbfc416a12d0d9738822543e69250d995887baa721b170913fa87b14764a1d9b0acd8f1943eb608db196885a6c133615ad0f1d82b1c2e920bed1f784a03670ca1fe517ac8581c2f22179b1e4a49fd6436a15ad19fa4afd6161a2a5899fac30042e12179d05498f5d4105217c90ee48267416a208b3055987d6c11b60cdb0b4d8266c3b360a9b043d82dec2c4e0a5b04d38219c3fb208790bc88230449820b13067182ef42f7a0b209ebacec943b8a1d9b04fd857ec2b36169b04cd878ec11b630249b3ac5f1c760231549d3ac266c3d352a759b408aea475aa1d9b0acd82eec40e924758ece8a4142b3928758b8489ed4152520758b8482a4c4faa3ab513dac7d4c2e4a1fe510da87f1c184e099b0bcd857ec15b61dc50be482d42436b17090ece8567410520d1d1bea4ead618020a93199a8c66462aa1d9d06198e9542bda1fe50f1d85a6c2cb61f5b06a882d443b72268504484ccd62e121eed0ece85f1c184e169b0bcd878ec15b60d5105a887e446ee13635860085e742ffe1fc3047285ecc44021e671d128266c3dd209e905ee85dec154e296897eac338c2e2537d59daa85d224fab35d518cc8c55478ca1d9d0fad8de0474a935d5854987d4c2e4a1fe50f628cb4463323c64976ac20d42b6936d58ecd82eec63313ad58b338359c2d36085b0fad85f1c16763880926ac2a4c3c4a0c1319724c3563d4616a30b218c7e25eab1db105824dd5617f217c1050c4ed563c761dc50b4d827ea46ab1ec1050c4f556682a16d696aac2004161216e10f7085ae252ab1db10ff84c5562f8e0c270b4d85e6c3c760adb18124e9562e120a930af6830cc70ca1748962ac57145dc934558f6182e4a48ab0cdb1d9282c4416a1305586b68574a40ab0ca5064985ffc10960c1b05c98270c144a16b891cac2c24194a397104b285f14184a0af906c485f4417f13e958f0c878f25d2b16f30f758f5c411c13a95840082c243ea20cd105fc4f25615b60d50964ac2f24458a0b50924ac32443d713895860082f643bb216211f004fc562d360cc70be38c2a24e2b2a1906494ec5610020b9d053982e2c10961e6b046e820643d0217d917144c45616120c9304a282be25c2b0b090652858a46de13a1596b28236c4962099b04f682c4455493415840082c243ea208d10ff84c0562b3a1d9d048e8dce25fcb0801058487d4419a215f895f2cc794100133e585498599c19ce3fa496f2ca214123a3d8892f2cb20443e23c6494f2c7f04141131e585e88272415820a089772c57b41465))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9089f35c242450a60c2c9b35cb1ac2e11266b8f38824243fb6169b047d82bec47112c6b9b658ea0268d709091235c28ec2f3617bb18cc4c1ae121225290b424feae123208c097d5c30047756170893d5c24647c013bab8f10834c45e622a6491d5c31c457721e9c96d5c766c2b363bc492d5c30042e1208610fd885d2417921dc911558766c177609271955c93043bb122ab85498281c104e09670ff289a443d3928ab8fad8ba344157169b0b13893025e570c010bce8e62c3e2617130f5e8340c498225cb0b13823042d361ea715154c4ae100217610b5a8208411b1362b868489b2c12113a2b868187c4a5457173106714c8ae180217090ba4833c41a621ddb1d3a82302505724c10f894c0ae180217091fe5c2e843f62174913e5c572414a13bcb8bce87f6c2c76169b042d8589c14ce313292e5c5e7415361f9b0b4d8216c2f4e0b2718994db2e10e2258a9365c30042e12167116c54cb2e2d661f1c9165c5c2415260d09048485cc41a621749065482aa43fca1e9d1ba5c30cc17d9274b8bce82a6c3f36169b042d85e9c164e36390f894952e13c61ee31a454a52e151a368098a5c22346589214b8433894cc12061f129b25c32942f8a1eb89d25c5c242e4a1fe50ee485d2418e21f91058e856a270970c010b848599c12ce0d670b4d8766c10b61fdb0acd82cec1a12090916c5c230418e2258b869885d2273170c010bd38319c14ce169b0bcd8216c153616270bdd858ec118231fd0f108342269170b9d064985ffc11ba290b0f35878cc4cc92f0b865282ec43f8a20b89d85c2c24194a0ac519808258c180a1fc505fc878c41b11290b85ce823743bc6218904b54b82e1a12090905988e82e18e217489505c200416121fff0fa88234419a20ad10b448575c3f6e0c770f3b85ddc1a02088911e987adc2f5a0845063982e742ffe36330b5187bac2bd6167305b98232c16561dab0535879ac3fd60c1b0ff98237410fa3db31eb985b5c73c62f7312b982eda5ee72b130482878dc3c26253319b9c2a3446e71d9b16404f5ce151a397296b9cc3843bb135739a29832924ae709d504e64e5ce64f23e7304e6891cc176d3e738baa82754176e0c011e028c414136a090906848248468e716710460491ce780a310517d9824242f9a0c8305da4bece2e12253318828766c1a1235e105e48a4c27b670b9d064987ffc15c60d7d05be8d2cc151a3b331f9982e4c2c3a08d30f06832441aa220a9124e8cb42696716d71cf189c4c151a3b330bf18fcce3d9a17ed12998a2442b393b338549858cc4a661d9b04b38d7847a5229309299c5e74124e08671899c78f43e261ebd0b894b8ce2d3616269b19c5ffc5fa61ea3121982e742ffe31f906498888c2ffd243385ce8e31411ba1e6b0b3985aac79a52fd385ce85ffc3dd63bd38b39879ac63f133d386308230247a70b9d0bff831cc76a608dd0f35835ac2ce60b730b5587bac2c361ea30b518324c69e20b931e69c324c3da60cd305264934e3d8638629c69c5e741776092704338ca4c49821e3d0b0987c4a76a7087d042285ffc6a261ea30f75857ac2ce60b7304f982e2c10960a2b0595876ac3fe6082b05618b64c10da2f1310294b14e78c20a369a29c5c142d4a0d049c29c242450a70b470b4d87f6a40a715b7046a832346fc621c3105485fb4493a3d8912588ef125b27179d1cf18bc4c2b6e1fb506468d24c59021d9b05dd8249c10ce1e3d1949c5e7463fa24c10bde8224a69270b9d065682edc15aa09cd05be8b44c14192f13846a8dc4e112a17349389c32941b0a16049589c3294170a0a369189c219c51221e9c9689cfe041b213513864985ffc18863e631c628908c2d461eeb0b398232c14560b2b0ed582bac18360b930b198e38c176e0cad157185b5c5dc627e30f1b4df8e3f6a080c93f1c23542e6a1f151c91856dc3f6a0c8d14948d724141939e3865285a94134a3d5490f1c5eec2f360c669771c32941b0a08250f718241255c70ca51871878dc104a1ee3048282614146d38e3856a85b8c139930e38649823542e6a3b6304998b28410193b638fbe8273416320bb70f09879c412121fdb0b4d823ec15f616f90b424f98e19261ed3066985ffc718a16a31a31827aa44c716730f758f90a58c7163305c94d18e12e61eab05264e18e3c860b929431c586c17253063840082e742ffe2423169185a8c2d6a0ab50f75833542ce61e810f358265411b939a3840085cd4138224c290d1c5ffc1836161b0b3982dcc2f961eeb06b588a8e668616a29e51c5db41b112ca38bff829cc1ae638a38b3982dcc3dd62af90f514fc8e138a0a329791c5f2c105624230b3982dcc3cd60c1b0af589a0a5a4717ff05398988c1ae539238bff8790c112a173517618908a5c4708d5046e4d88e132a39689311c59cc16e61eeb0b0d8df0a44470d6b1e11c2dcc2c3634549a11c2354156924238bff85f2c1056167305b98306c2bd637c39df485a8a4f8708010bff8590c192a0ca30b9a877d415420b75056087a0253870b090f148364243872c811398824225d870b9d064985ffc3cfa0cc30b9a89a6417253cc38bec8fc2259870ac30f618ad0a498708010bff85a8c3dd61673053982cac3d021f2105064ed0e3e520d8895a1ce10c1725334385ce85ad44cb20ab496a1c237419860b9292a1c59cc16e61e6b060d857ac6d053e43856185a8a5c87179d054985e0c10861fb89521cefa474ca17f89121c25ac12e61e8b0665876641609384385ce85ffc1836161b0b3982dcc3dd60d6b11984ee0e2e12179d0bff87f0c1a3a1ea9137287f6476c93983846e8330c2d453183860085b6c2b76398104584da0e2d46268385ce8324c2ffe1ec3186248a0e193208dc9e41c5c246a0617490f1d82cec2d36085b0be38359c3b3a159d1f5e82a4a7607179d1f0182a4a660717090bd38d80c6a612d038b2c878f26a070c010acd830ec12120d090fd88a5027c071fa3043185c4a6c07170904338299c3b36085b0413858ec2b3a0aa904844900e180229310ecd8276c18760bbb0493834241162) (ReplayFast.packedGroup 6 0x2a6517cb8fa52636f09990fbe486de15260bed1f924bade2e1208710f128f7c2756f0c010b8485d243c76093b0b4d8266c2db61ddb04588260419e120b7866385f1c466d2f378f218574a6e6f32cb054949cde1a721dc49d9bc2c9477061fe5119bc7a747a6f374b05494b4de7e7616a29a9bc324c2ffe0b93060d8898c708521379d73878f27c6f170905c48fd5a6c6f17090ee4820a42f9235d6991bc5e742d7a1dbd05ec4b0de2c1a0a0d0faa85872706f0b9d0bff82b0c18462e61046e4bf5e16120c9305c98286c12360973047987c2c12163b429aebc342410760c3b04cd8766c2e7608271c52830a26daf081d0faa8203275af1677051b8ea5474ca20c09e6bc5bbc133e0abf15214935e2e120a9304148571445521e9c9fabc5c24654e1dc91afd49d5e3ffe08ae9dabc223416a12b578bff87eac4a86086a9eabcaff42f392d5786008323414a2095504c08214262af0c93175d8278c2bc62b429b2bc7d4c11a62eba9d2bc35643bb12a57864985ffc172637091b324b15e192628bb0bff4915e3cf2166e9c2bc599c7096169b0b3887f6c12112f97862c8c6026f2f1dd50f1e49e5e7d1209ea9dcbc2004173a0c930bff828542c2a0c9f041f878fc68aa080c98cbc30042f4e0a670b4d8216c1536163b1f404aa5e2c4e0927059385a6c3b36085b0fed834ec3f36362a984bcd7a42c4d209785828a1e414352f1785ce8324c11960c1b0b8d82c141726097d0b994b45e77ce2ce69a8bc2e7472f217fe9c8bc30041182398b14534845e125a179e9f0bc24b43cfd2e178f5b824b4176d26178698834242c76085b0533834c41a121fdb051d85a6c2f3616270bdd8ebea7fcf176319d0828ca6fcf1f63158d49f9e3fda27ea9df3c85041a063ae70f4e85e6c178e1f1c9af3c2a6c3f36169b042d856ec2f4e37269f73c2004173a17e905f489e0275cf0c0105cd85eec11821e590eec4b39e2f3a1e3d1a038589c3c4e09270593857b42d36099b0ecd8216c3fb617c70ae3834ec3f360d091e0d8242272cf2cb106a54a59e2f3a0cdd1dd38d01c2ec615ed15338b46c2e252a6795c38ce841466209905b385d9c3ece169b04cd8766c3c761da7041d8c5ac4f0e0d089dd3c5c2415261793144d832cc11661fe505038781c3b36085b061d8289c5d4f0d0905e487a724d4f1d9b1d53c2eec124e31469953c9c9c454f1fe51e53c201c140e34a78b4d8766c2c4e29469453c2a6c3f36169b042d856ec6e4f0b271d7d49c9e180217091afd834c417920b310ae48d89c2c4e0b270b4d8216c3eb61fdb0fcd8bf1a6c4f0a93174385e4c5c8e32c713e34889e180217a704338299c2d361d9b042d82a6c19b6163b17e3c23047e620a5093e3c930418021f130bd38319c14ce169b0bcd8216c153615db0f1d85eec2c7608c10484829c44d962feb0eec4cb1e1802161305098bd1c11820a9b0f4d85a6c13361fdb0eed884ea5e8f29470ecd8336c6a8e0909051d858ec2f36085b1b7d4d51e580e0c0092a3c324c428e17fe94a3c2eec628f08671d7d4851e1ae63c2316914b91e2f3a1e3d0bb18b81c570e33a105198826416ce17670fb385a6c13361d9b0f1d8769c10763a8113c3c24244d96091295c3c30042f4e0a670b4d8216c15361da70b1d823041212167105388244a5d0f38870bce82a4c3ea634070b338259c19ba169b0ecd87a9c52893887860085e7415260cb31703833746c761d9b066d82944620e090905d0823041536169b0f5385e9c5fa931078b1d8e3ec10b60a669703c30044a663bcb12e58766c121208c1066d8b01e17420a509a03c300415261f530b338799c12ce169b04cd8766c3fb60ba70acd8ea044a6609091a398244a6bf70d0912fdc7f6c1476163b0b4d85e6c10b616271b7dc5eec14ce3afb8bce8930465261f130eec877f43c7934fb8bb185c0c112538fb8549832cc505530fb8bce82a4c2ffe1fc3059c878e410663e8495bdc56e41071337b8549857b43ea61725041c8a5ec3f9d397b915187a8a52f717090bce85ffc3f8615ed0fe48b1ec7d0a1e38953dc5ffc3d460b751244827aa58f717090549857b43f921f53059c85c9410713fbb862a823025f770ca50bff87ffc3cf230250b374ceee3b3623bb866d825ec140e0a510f1c856e43fc929bb855e85fe419d617730ba54baee16120c930bff8fcec2d461eeb0b398302c1836171b06c489c6c172528bb8b5189fac63121eea9f9dc324c598617fe9b9dc220c4a91273b85498209c12ce3e110f4e48cee15261fdb066385f1c2f4e0d090f4e8f8ec2e25213b8678824227c7717d305a682fb26c770c3b0ad38219c1a12396b0b89488ee2e120a93196d89b6c2e921e3b049d82cec2d36099b042d87f6c2f8e1ea70bd38776c2df60d670684824242e260c85067887f4c19c61f5305a6878743d3926db8b848772448d60d08996dc7f946daa0a069e6dc2a4c41b6329b15cd85c4c2fa636d5134d4836e1aca346b0b8482a4c11520aa916ad87f4c186623130b894b56e2ffe1fc3122d8766c13b60c3b0433834242e2608b105a687a742f8e169b05bd8329c67ca0bb90be14916e152617ff0fe187dec2d4e09670b7382ee43ea617c30f594ae6e2e12319b0ecd830ec12120ca9055487f94448a1e9c98cdc5c24140e08270ff2826a43d39269b85498281c12ce2ce4994dc5c2410ce0a670ecd8216c140e163b1e7e4a26e2e1225331de58766c1a120bc9115549c6e194a1625100d4ac6e15261f530b338ebac3ccd2d1b8b8485e9c10ce0a670b4d8766c10b60a9b0f1d8271c104e163b06848242417923c1b93658c26258370c011d4082304114a086105d08b90a40370a1d0b994ffae12c6305497f5c300410c20cf093f5c5ffc2d4617331ef487baa47d71709048487f6c2d361e3b062382d1c2e92098d048e830b25dd7091d0616835343d393aeb8b4d8266c2f8e15c7184c4f3ae1802170904038301c140e169b04cd8766c15361e3b04d3830ec10ce0d09048485c4c545608c10fd885d2472d70b3106714a5ae19221e0c98b5c34246cd6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x430105c185e0c10860b530ba982b743f261eff04bf825bce9020d0f063982c24e7020d890fa49e1043b36604105575e1062e120d3b0fbd85d24164a1f91043c581062b3609db061d82eec2b4e086704848c5dc1a120cb11eab822c415c616191aa25ce062e120a29100d82b8c79d60aaf30c087b142e921e3b069d85a6c3b361fdb0f5385e9c2b3631771eab586062e121fe53e4085d2443fa1e3b049d834ec1672169b04cd8766c3c221fdb0bbd85fec2b362c1b04845f2066c760d110ecd825ec1671748186528e5c4507e09652f0085fbab1030ca5054987ffc12a60d530aff82dfcae023971141f82594bc02081eab80c5c3c18e63b033d80c5e9c14ce169b042d82a6c3c76163b1b1550c063ffe62012680831cc14bd4d01865282a4c3ffe0c730fd985dfc2cfe1f531c2b8783c72e2283f04b2877bcbc030b090652833141b120a1d100d85ac45dde1ee31adf5a8062f3a0bbb04938fa542db162018b8482a4ce802500105a285d14454d74018b8482a4c3ffe0a6d0b3685dfcd0031e9d0be38d29c104d500197ef8c2fc67fe283f13ef87bdc5cbe23051f078203a67ff0c010b848d5fc59fe0a0f0f7b8c07c6bce1749048e82c9454de1f910ad4835c4118216f7117fca2ac3c220a50967fc329472e209650462883fa51ff37af059289b9241ff0b090b8483294603e1749051483624198a3ca70ff282c94135d357f858487d241b120a1d100d87b8c4a963c7f1cb885ac46b7e1f29105c85a443b313c7f8f7b8d79c70fe16f6923fc5e6c2f75387f94558200418020d1112f282944151a0c910bc88203c3c1a08c1066a8b6fe19821e809adfc2004194a17ff1cb885ac412ca1f290b4887a04535e0819041887be417e20b6104e085754157a080d0b2187ed2617f0b090b848329419261fff0f078e5c412ca223f04998c07c4c7e17490fa4836242d621f290648822bc1a22363f9455829424c7f0b09065287ffc1452243e911fc2c24194a1fff138d890fe1b120cc50ef74a0fe173a240f101fc7d645cbe228297efc2bc47c6e3dde93efc2e744a9608dd138d832647e3d3ddf90ef8977c127a3f5e92efc2e744a9608dd138d8ee7a43bf0a930fff859fc552e385712fd893043ea609090b388e37c7316176304494e37e2f3a2a97160f8284c3c793f5f9d2f82b8c2e12227710af897ec7c3e09090b138789c2d36099b119d8571c62bf0aa90f8e4857e552e3e1e9f2fc56e414a12e5f840087d647f92370e9d2fcc47c7f3e0c6f0b978e67c4bf628ab0f088342412120a510fc88b47a7f3f179d154b878f414263e1e9dcfc200410fa3f1f04cc87a0419823407174f8e67e4bf639170684824243f622d1e974fc5e74552e31970f1e85d8c4581329f8ecd8276c187608b106844d27e173a309f046e87a647e3d309f85ce87e7459dd3f1f840082c143efa09a10bd84ec7e2ffe0c0b14b7859cc2c8627a4968fc5c242e923ab7176082d346fcd311f8bff87b0c4fcd3e1f860085e7449821e3d0f898319c7316179b04c08eb9a583f2a970b388930473161f12940fc766c6f5d301f8f1d834ec7fdf169b0ecd8cbba6fdf0801058482e742ffe0a150b0a822dc3d8616a30f75859cc18160b2b06c48287410192eef85ce879ac11ba1ee3178b4abbe19f2206e9977c56ec2f4e3cef84938ebea59df0ca51d8a833145e1d38ef8b848d40c166217489077ccd047a12205497b7c78945d6e1fe5048489cc4140d336f840082e7411d20ce91ab24d5be4bf635af04844e5be112a08b494b7c2e742ffe0c0b0b05859cc16e61eeb06b58e60a54df0a93045d832ec2d36099b040385f1c3cce1fe5161887a7240df0ca50412824125f5f1e2504424debe2e120a93069d8209c12ce17491e9487a725b5f169b0bd34d6be2e12087117988e34a535f168b0465876642c093eaf9eaa85fcc12e60a8b05a58b14c173a0a3717f2832f417f134af94578e2ba495f314f06524e2be5d9e2a0a9457c5ffc16b2384f12e78f0bc525e1eb70f86856dc2c861ea304f5825cc3d560d9519174e4be1ac6164c9497c5ffc191a15b70b21832543d4609eb04b987aac645f164d06b1828da785f0ca50bff856cc3b6617a506328efa44b1e0c1b0578859cc2de617cb11e782a343d6d23cf96e787d842d692dcf85ce822f475ad25cf9b678766c1776092704338ebec5d9f17790beb4db3e2ffe0d3b04138259c6bc2159d04b689e3c2b6e164306ca831342d5629190f554fd3e1802179d0acd82eec150e09270f1e8811416060bb505ea82ff411820d210aec4c53e18ca258e90a7c32942fe2086504044d93e2ffe0bf30ff98202c2ce60b730bb9879ac2bd60c2b1cbd4e13e121a23450f5b8813e6f1e1d9b17c7c2a1c5d1d378f847c8a52a4f1f1709184782a4a571f08f91f1b889da471f17490fd8823025b1f0bd504604d63e681e089292c7c32943cca3be9060d8ffc47aa93e8f8ecd8ba3e124e0867170749a3e2e120a930b138249c2d361d9b0be3834ec12ce35e10ace8c23e13da1eed1f0885d225e1f0d630bfc4dc3e11321e809387c324c1b2609570b3b890a4553239709687c59cc17e6250f9f388b762721f0be90bf487a04153208dc9f07c2a3454e92e0f8bce8d03c4296089305da85ed42bfa0bbd0f1e4b03e17e61ff09a07cd8e42f39240f8400859841ac21e809807c5ffc4a8e1e4316514bfde1002176b169c823cc2cc20d61159c48fde2f3a0a930b098304c4bef1e3d0bb187d4a53ef0b0904cf87adc132e0d88977bc28c452a936f7860085e742cb20a59197bcfeac3c7922f799818a4c43b360c3b06848f20c480528f78b84832a42e9232ed0f1d4bdde17721fd9051c8294276ef0b090f75827ac2ce60973060582c2c795125778f5185a8c3c863f3a98bbcd504180121779b9b87f927cef0a390ff24b9de3fde3db70400499de780216d89d3bc7d542e692a778450832841609227786468a4c4438620a912588b6aa70ef170905468a52c415221c30ecd8566c18763bc519d687d6c628a35309edbcdd543bf12db78bce82eec124e) (ReplayFast.packedGroup 6 0x1e3b069d85a6c3b3615bb04938930463fa1dd90f0c8b512b2e324c115a25a5c67c6e3a0b04845c5c6180261b10b84585c6459608c0a0b8c5c2415265ab10bc985c943fca1ec51e9b919c64e761748bd38c22542d695a71840082c24194a17ff0fff87c0411020ce1057085b8413c209890f7385f9c2e2e0a97062b8595c1aae08d70644988c42cf21e790b328585c182e0b6933d855ec649824790b3d8c31cc108a28ab29d88f1941aa21f911d4254ec618021709174483234172e4ab10f168d79c603e3ca71d538766c15760a7b0fbd85a9c12ce61b1ad5885c943fca1ec50ba487e44770622ff0ad48230410c22f76ad58c5c24a1620a92a558c5c24152617ff299892cc411860ac32b9887d543f2e0cad1af38c07c754e1d9b04b385b9cde6250b18fa989b94138a0b252f98dba842e916f318f0e85c9410261eb2ab98c2e74d66208dd17308325440f16b31a518879aa966317ff2a3087c8aa66317ff05118590c3c867931065687e5c112a1f550506921442e69793185ce8324c754e1d9b3d188237412d60d6b04b982dcc2e56161b0b0682e4c2fda1633147f5e8c6d9a208d50595928c62ce617cb1b89548c615da3f22b118c3294173a17ff05b49cf44136615b31df48306c1436161b0422859cc12e60b730f1585cac2cd60d6b047c91f44191a6cd105cb9734411b947d18fff98544132e2c371c1b96742e7a351d138e8878b4bba27dd18bd68265abba30845065687e5c3eaa3b7d05cb8323493a20c16ace8c305c172e49d194558cb12e3a308453368547462ef20c16b0e8c5ffc11960ccb0b39825cc3dd6096b050d8da0acda30c73047c8ea9c3b36368136a89bd44b1a152d18bce8fd3c11061fbd0bda573462c8658d0b668c5ffc5d1274d1856182354141964d184b6835d289a325770bff5e34671de0d08ac68c32345d120b971730832543c562a7b3fa8c59cc18363be8b7a8c5ffc2c860c17168282e5c191a171105a887d6c15b6169b0bcd8599c184e220116e487672daa30b9d0bff832345d120b9738a88790c3d461eeb1de995182e2a33f3b2a3099842c2a317ad20a8cf0147d1e2c80af28c784411816e5193c7856729ca30ab50b5a8282418121fc13d28c26843d015a51858483294173a0c930bff823741986097d0fac8262c1b16167305b98306c13960b930b228791412c948519be482caae0a308010f3585dac2ce608f304c585f2c3ee61f59055a8c4ac727147918f899ce4411255b918f899f64411254b91859888e3ae723179d05498204c142625f6bec8c5e74152608e30fb1878f43fc61f52b2c8ce10410014591844a825d2f3230b090652879ac1ad6167305b985b2c2c16397117c457a46194a0a930bff9a8442f26691104cf82afc149e1eb704cb8337c3d7e6c910f3c87ebc8c220d2eb648d6444121a4491115387b141a5d4491860085c24152617ff05e2835942e4a0cb30fd78570cda2217fd0f8985e9c10ce0c670b4d8766c2f360d5b066d88aac2f761fc90528821442f421dd8b688c2c242ffe30610b51836243dd6099114a8564464d4e3680b488c2a342e123c0517478766c140e1dc704138d7842b3a08290f0e885dacc232d370bff51846794e17252d08c7b143fc96a11b070824345d120a8d06468267c157e0a4f0f5b85cfc19be1ebf29f085ff4152673611e538d79c754e5ae106b28766c3e260893066d825ec3ff61dc704b38debc3ea61f1d05e98784cce4208a4a9f0c2a4c754e1d9b04b387d4c11a675e0a6f0c2a3415bd75e185499cd84794e35e71d53835943b360cdb053d825ec12ce62e10fa98baec15c65ae10b8982f4c1a5e4f2106888a702b5c317a7063385a6c2f3616273e3058b86194a17ff0f3c87ebcdd420d2ea670c2c2412d60d6b04b982dcc1896160b0bc583624e1c317d904c885ae2c1c35c210ecd8566c19f61efb04938219ceac26761860085e74122a0d151a7482b7a96c345a11a2c5cd8615263ca70ff2857143ea616671ff78259a9ac30cb110a75d5861802179d05498927475aa56210fa9857b42b8a1d9d0be387f1c184e169b04cd85e6c2e761767056d830a47fce0d511b94878f4174209590b7c8584c2d097c618bdd89304d64231fd3a30cdbdc3bb1546185ce85ffc3dd609eb0b39825cc16561e6b04958283411aa7fa1846e8590c5cc16fa18bfe87c4c3c2673210ecd8771c3e3a37aeadd0c344416716ba1865285ffc14ca3971154c85a8a874317fd1a2c87c4c12d60ae304b987c6c2e6565a1906c87a028b43176b10ec9668611e669a18fb98b9c293430ca505328e5c42c163b1f05b9835ac68b16ea1860083444814176a1862187c8aad4317333d508ffc42e357aa1840082c242e661f1b044d8326c12e60b730479879cc14161e4b05658222c1b1216b10f9482c1417e2206f0b50833e4c14308310f405028647760a510b0c89192de431de90bfc53c861526171305e999c86151a0d2f06888f97c16716b218bd3882aca641732185dd8f3baa6430c010bce82a4c2f4e0c670b4d85e6c17f616270b3385eec3ea61dd905ec857143fca08a53090c216418b232f6bf10c5934bc430a0917d287aaa9c430a6304495d8862d620c08ab10c2a4c57523ad50fa9857b42b8a1d9d0ff285f1c62aa169b05fd82292b8433ba505495b086493a20a8a610c32942ffe1e7905478223c63321ec506888ceec177570218b8485ffc3f860d3b0fbd85a9c2e920bc3059285ee2af830c01065285e743ffe4141048a85c543d3e0bdf0fef858fc167e1f810bd78577c18e669c11cb88a0fc12ca5e0105775a70610020b090bff87fdcee821d9b04ed830ec1a8e09090684832c418e20aef346087d241b120a1d17778358c493a0a8d064682b7c3dbe0c950b2182af410321e810b48833543c1968c18b8482a4c2e9208b1059d8216c1ace1f5337a0c7d8c15da174cbba0c2a4c1a7609670fa982bbc125e17090bff8a3fc138a17ed048e8b15c2e92254b0af68d78452960d11064682b7c47761edf064a877a4a283164306b182af28283179d054987ffcb102)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62d9846a823742c866249366cc77d43e454cd98656829fcf29154d98600984842f3944d98b848329415260b450ba28225c3e6e1f8f0f4f8357c11be0b69047c831cc108a1fe504038281c794e169b0ecd821b4195a0a9b0b1382eec17ee1f9f12608c7f45ce21dd90539914246dee08ef0b39829943f4a0a1f051882fcc52a95e59840087d844f721e80bb2cc5ffc3f86323705a1519662ffe1fc305dc821e418b20bc2b92cc58643c221e38b12cc32942ffe5a490b3c879e414ca16650f52876943f4a0b69063992162d0b31dad3c6852166108a4d98b82cc8dcc10cd5059844a85ad42f960c2b0b3985dcc14e60c0b04059f922cf337619055751e662e120a9305a285d143fc94b998b8482a4c14da166d0fa782f7c11fe0aff3400536662e120a932e8485f2c3f96082b0615859cc12e60b730bb9829cc1816170b0465822ac3b561e6b060d85c6c16161eab0af58202ca9320a6d0b3687d3c17be08ff057f9a00410da7e490b07552662f3a0a93230c96fa43fba083d05c185e0c108617530bab835dc3f26096f05579d8643b36159b04ed830ec177615a7043390c6410da7e49068750c661b1a7e4906879b46612120d090658984647aae08b10571858642db20b190fcc82c142e3d6119860087b141a222cfd06989386648ca0a50bb0cc25ecf0821ec52dd0518662f3a0a93061e828f43f46086306a982b5c11ee0c5305b791fa42e2617a7043385a6c3b361e3b066d9bfa4103d481986049a3a414115019860085c2412120d09116592e42dfd317093f249b3a42e1e2d1b0ba451fa610da7e490b8756fa62e120a9324f482d142e8a08970f9b87e3c3d3e1daf0b1787f94100e0a070b4d8766c2c4e0bbb34f8527a6180217093074825041a8215e10ef095ba49dd30a511d288ea9aadd3086d3f248779a8dd30b9d064985ffc1ac60963046e82e4c15861fed0b7185ccab9d31f9917d75b3a616120a290fc88362414a21e3105b687f84139168e9840082c242fa208311d78583a610020c01058485c242f3a79a90fa085ba43dd209e905eb85e04148209dd05ee8223c151e65a933d4961a415ee0c090504832c43ba2714905a79baa43b360d070f838351c3e8e09550fea931a4b8d25a690ba487d241b120ab1305087a3ab4d30a93049d82cec1336085b05738359cb9521f52ae34c2bb43ec608cca634c2c943f22091d0ad4858b410262a6eac34c5c24152631992610856ec1776169b0ecd878ece04278410ba487ccc79b567a98b848c664984215bb0edd82eec2d36099b0ecd878ec158e0a0704139c0842e920d1d2864596a610da7e49057b5e6a6180217092c5485d042da21ed13f54821b4bd517ea9bc5497aa6fc921ed6b754c324c152617ff04b387d9c2dce5ca90fa98234c138a0aed0fb182e4c14661ec33b50572a6192617ff0b199bcc4172608c30f2187c8af15325fb0f04562a61b1a08953f2494ca4be526729049793ca42ded5f298bd787bdc9e533aa71af38c07cd4916729bef8830042f3a0d150b8a87e042c825d28a994c21b43dee16f70ffb9f7c2ba530b090b849fb2418121ff72014833343d1a5a290ecd8336c1a760a070b638209ca19217ed048e85d243e920d1106c4918a614a20c910f94568a616120b9d064985ffc13b60c3b0433834243ba20aef045885934725e1f4905318258c11ba0d890b8982e4c15860ae3138d500a6161217090aef87d548b921d9b04ed82f6c18760cfb0f7d824241a1216f9045882e243e920cf106c487e643c4a0c85040e82b8c2b9945c98b84834ec14f61f7b050385b1c3b8e08270b5399322fd9317090658979243fee09090fed820ec1876169b04cd8766c3c76087b05bd82d1c138e0ca70b3382b1c140e082727a499326a19268c93c64c5d24164a3b82b464c5c2417121ec510bb54326152628ff0f4e85e4c2e4a5a1105f653d2616121709064982a4c2ffe082d0516824743c3a0ae30ba487d4c3e9208d306c482e4c9a931ec3100d5d52610261e1d0fe6595263dee7df10b7b5e52618de7df10b975a5262b36361920245c52610020b090ad888bc282932cf10f405f92618125e49840082c2414121fd1106c8ebc2cc930a95046e87b543d015a49979197422d4933ca72524c766c2d8e08272c2458926161217ff0b218c5045cc216c906085d126100217ff0b218b9843b820abcac24c30042e125f091f1b824244596238ea024c2a6c3f36169b042d85e9c164e6408abc4c324c2ffe67f117389702493421e4310d182e4aa71317a7059395ec2871355892ec45f6263de60c10aec4de22417396d8985c287bba9b135589118298222ab1354890bff5962616120b9d064985ffc99126f090b3982fcc2d961eeb0f5185a8c15861ec3046e835ac2ed60b7304798582c2c361f731cb882e4c5ce20a0906048274c5c2a23b0a644c5ffc8912548992a38290c59454489973898222f1131e730fb9825cc11e6172b0bb595c22c11308010b5a8d88c15695f098436897eade130b9d0595879acae1353f1046e59c26173a17ff0539879cc3ee6167304b9823cc3c56172b0bb597822ba13080105ce85ad4156a0c95054a98fc28a1317ff16518790c192617ff06b98d45c5a460b7306618a18abc1353f13fd05b8261802170904368ea9c603e3ca712fd8d79c7c6e09090ecd85d242d8e08270fd8985c2b81317ff0f518b28c3dd62d0933f8590262b5a24c12dc85e026173a0c930bff85f2c105624230b3982dcc3cd60c1b0af587a8c2c861e4316a159fc610022e710b5a82ad4192a0a95160487a02a7e374d10bff58fc619aa43f1846a89e02fbe352f1145598dc43f220b250528927c43b360bbb04939a7c6b2e27b70a4f8c2aec14f61f7b050385a9c12ce71710ff282a6c3f3616390b4d8216c2b760b2718fe5abc63e862c54a578c59cc2f967a70a978c5c24515663710ba487b141a220a510bc89edc43b361f3b053d825ec140e08a704b39ba8447761fe5054d8d79c2c32337b0b4d856b410da16db13c25edc61802159b05dd8249c1182161918fe58dc62f3a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x167304b982dcc18160c1b058d857ac77d270650f91859e43cf21da50b37822bc96ca08450f6182e4c11a61709054987ffcc6e26f650fa982ecc2e4a71150f62877bc2e921e6305148574c3eda35c0b88ac5ffc3f8623ed0ff285a342c0e179b0423538562e120ca50bff87ffcfaca6fe52ff2821142cd2086904b485d243c1e1e3b069d85a6c3b3615bb0acd8249c498231fd0eec953643bde166f05c2879e48a1278092bc457f96108a47e4b7f2c32942ffe15b30ed98599492c947e5865282e74192617ff0fff974242f96082b3c04859cc16e61e790539879ac15d60c1b0af5859bc115e08dd05618235410fa1f230f2182e4c2c660801054985ffc3f8628ab37b287d4c3f6660e50f4083304e9ca08590bc89a8041aa21d9b0fc385a32e9cb0c010bff87f0cf6e208c10ecd87e1c4dca168d05928ea12c1cb1fff0b9091594f6ca7b70b7b2c5ffc3f8616671d1285a6c2f0e168cbdb2c347c3b361e25137252d962e1209e529b2c59a410d263710ba45f5963ffe5d658fbc822badacb084d1a5887f2aeacb1ec12f2c555961ada16630ae9515963dc631b6bcb2c2e7411aa250d22685259610020b9d064982e4c8a120c1b0b0d859cc16e617cb06b585ad4cc920ab4bd32c2c2419260b593592829143c8a0d450f8b834dc2e6e178f054f8217c3cbe175f054482da411f24f253ed294192e0cb0c951d445419618e6084506529b694ba1217cb0415830ac2ce60b730bb9879ac2bd6080b3852831943cca0a09051887dbafb4b084526d29b696ae721df6a6d2c5ffc5ce21e6105b0829cc3ce61f730b39825cc11e61ef30be5878ac3dd615f3062585dac954a1f39044a85cd44fe216431ccc8328a954b0b9d0bff83644e94a0c95046e82b0cbb120a7506515d296173a17ff0b9a8235411ba16430651877d4c49170a58bff87a8c2d4616431990828bcfbe215aea792c32942ffe1e790ad7828bcf64b08452d92c31ccfbe16b25840082c24194a4c250ba887d4419a20ad104f38575c166e0cb70fdb879dc2eee0a0106809489415e224af05b4823e4ec4a0a650ed287e947d5d7625bc048a82c192a1735063982114695e0cad0faa82edaa44b16d706b487e14d8497c259df492bc418356c25847c95ce2984b6259226c823e4884964258f9087ae2884b0c010b848329416d263c505a085d042da21ed104a4835dc11ee47c51738914242cca54c4a3e2c7b5c3f0a16090fed85a6c2cce22012f8458f16194a72c50b328efa48a120c1b050d8586c5ce2167304b982dcc2f961e2b0f7585cac1ad6080105ce85ffc4f8608dd046a82b0c2e6a0ca3054a829d4bcb21f2129f85cb16108a0d8d24a258b1611fa1dd8a162c21642f226a010eec823f418f174c5b8b887712a98b0ca505ce8324c2ffe2e710f3082d8414e61e7306b987dcc8a12167304b982dcc11e61e790f7985f2c3c561eeb0af985cac2c36176b236c83254146a08dd056187c8c3c861e75053a82e4cce12080d050e83642928b0801060085e74aa720af13cfc834542e2a163d0f4b82f7c2c7e0b3f0fc085904112a0c73043697e14f01217350550979642d820b9d226887d5411aa1eeb04f5859cc12e608ab0f3587aac3d1a08dd1c9782bbabf0b0801065285ffc3cf20a650f52876943f4a17af04979afe4199a6e05055082354bcb216c1056087b04f90a1d9b061d8219c12120cb10f388587c15de5a8506a587d2c2ce608f30605822ac3cd60c1b0b8d856ac3d1a5a28ad42c2e742ff20a6306b185c4c11ba0ae311215f2162e120a930bff8336c1a760a7b04bd8281c2d8e082704b3943242fda1e1d048e87d4c4dca17490469827143e920d1105288324456f60b39062196414196209090fed85a6c168e65050b39878ac3dd66cd905ba5941618160c1b0b8d93d22b20b0b090bff8bf5c3d861f230f75859cc1816170b1da15b8162e120c93054985ffc2e6a17cb0fe5820ac2ce6097305b98302c165608ab0f358306c2e361eab0af587a34b4521d9b066d834ec140e16c704138259c2dce50c92e5485fb4123a1f530ba48234c1a220b93052887b0c52d56bf98aef917243eaa1d9b0b9a830ec2f9609090b39832c418161dab2014597e62c321e110b9c5e7e610020c0105ce85e742ffe73393fbc85ba43dd209e90fa78273c2f9e178105ee8c66418e6086d044a85eec2f360c67387c9e02489a217350f7582a8411aa16732f2c879ac15821ec1046e8590cc37170f9865285ffc3cf2586905475fde610020b09065285e7419260a930bff92ae4ae720b830bc18210c16a61f930639821b4112a0aaf323c85cd415421f553ddc9796412fe1e6b04b5835ac16d60cc10b60859cc12e60b730bb98c65c2d561eeb0f8d8582c2c360aab226887a343d4a164d06268298c15a60b6d0b8982e4c1b120ae326a4591e6194a17ff0be59e0242ce61e790f5287e941196096f3b0c8766c2b3609db061d82eec2b4e0867368c5eee610020c01065282e742ffe0aa10faa82354bcb2097f046e8330415821ec10b218c65cc3721e7904b79d8643b36159b10c0586e6192644d104f5825cc125608eb0bba82af415a60b6d05318baec15c61712a55cc5c24152609530639821b4760617a70fd38219c14ce169b04cd8766c10b61e3b0f6d82b1c140e08270b1d88b2c1a1222270ae4822c29e7316c10f6085fe2ae730c7304368ea9c794e301f1af392e6494917339860085c24128215e10ef085d5c15ae0c73043693ba2aa730c010b84908e412820d410af08778416921757056b8779c14a22e71044a87d6c19b60a730b4d8766c2ce616670be58e9dc4402085706568ea9a847371d90b878583c3fee0af7068782254194a17ff281c85cd4f0121e79063999522a07308010550979642d820ac1065282e742ffe0c7332a4879e4668a08d5226887bac13d6167304b982e2c11561e6b049587aac2fb21e8d046e859342c862e610b3182fd440a971d9973882d8414e61f730b39823cc3de617cb0f1587bac2ed66ad8a36cc5cd4f5b30b9d316c85ffad5b30b9d0bff822542e6a) (ReplayFast.packedGroup 6 0x24550ecd9bcb62b360bbb049395cb663fa24c12a6c87762f65b17ff05868335415694b2d858687c8ae65b084524e854cb614e60d730b3982dcc17e6160b3f26534b6194a17ff249685c34a0b27a650f32829944e1d492d865285ffc2f7e094f063f908b49b9a0c732816878ec2d361f5b06a883244468a2f2332c482ad43bea08d51831508b610020b0906528799477d20c1b0b0d8246c2ce60b73047982fcc1ae6090b1c78540b6d79a7bcd22e685c241aa20b510b0885d2414521f911274821baf79b0ca526e685ffad79b0c01065285ffccd9a1d9b0acd823042e4265cd26e6c79e4eb9b086f3d9282cbacb9b5ecd22e6c7d6c15b6169b0bcd8599c184e7acd30e6c5c2415260cad180a57b36604a086f11a28e2243d2a2b88b366c336c140e52ccbd66c56fcc59a0ca50bd491684ae9952cda16682cbac59b2d392ba650b361802170904229133411820b5106a882e44710944cd8b8482a6c3f36169b042d856ec164e24c105a883544750a0bd90b54858e43fc9574d91a28bc8c54b1474d858687d545e460ab4b5a6dc52418114b4d8586969c2e69b161b048d859cc16e608f305f9835cc12164818baa6c5ffc18ea170d2d389e992f29b0d0d05df565363fb20bb8b4a6c3004a29a179cb8a6c3434172d514d8f748d4a2c29b1f3f04079f93672e2250eaf26c5c2415260d3b04138c70414da166d054e5e936e49a315516b2981344559724d96b28e854493a24b0a126c22a473d17c4d8588824445c016c4d864188dcc1802159b05dd82a1c3bb20bb50bda829847f75704d86b487e141211604d84f687672809b1e6b060d89a0abf1b096738c65be361802179d044385a1c3d0e169b0bcd8216c15361627051d87eec1182090904308dcec3bb16d8d979487e6a9b1b7f0d2286888042cce09670b4d8766c110e092720865c6364402420ca8c6c29843bb1618d8fdc85d9414f17e8d93418b48abd1b1d9b054393a3619061eb4bb46c767413da3302b346c79ac1ad6176b0b3982dcc11e60bf30b0587dcc9031428d8fff8233c2fbe1e0f1a2c831b4197d548d8bbc822bac91b1709054985e4c3dda315f0f4e522362ef2088eb846c5e74152608e30fb18d262fe1b1f0d1347908348a1a1d9b054390432ce1b0a93044987c4c3ec622a8b586c5c2415261e1d048e87d4c2e921f63162a5743615261fb305d987d4aea1b172d069687cfaca1b28250bf9514362b363d890ecd834ec12ce278f1af0544362f3a373b2086c30042f3a17b505da8215418aa560d96c7878f2cc1b17b505da829546f2d5a0dab7a85b7ad41b0b090b64823241899520d8b84834ec8ce1420d869d8209c12ce6e511af053036b3ea17fd047c83294edea39710bd48302c14161e0b0485859cc12e61773047987bcc3c5615f3062585cac3f16091b0bff85f6418220b7506ba8790c1046096d1dcb828342fda29c30f4e8fc24104e0b1916b9567d6194a23393b7a8e5c42f520c0b0485859cc11e61eeb048d94352edeb5cf50bfb55bd6a5ea62f4b37ac324c3c56092b0b39825cc183609eb1b3054bd62ef21e2eb17adadd42fee086d2e7ac30042e123aa72f848f29c603e1d9b04848342419b616c7041388b2c7f963916a07ac2a34d8423876afbac324c2ffe0b2b0b95859cc12e61eeb050d95352b6eb096d0f4e5add686aa0cdf3b3a8efa418360a1b048d859cc12e608f30be5878ac2e56090b0b9682c242ffe17350b118348c16ea09750b6483624101a0b2905065d9d62e5a5675bd1a999d6f4ea7cb504ef5e9d6195a3aa71e538c07c6bce1d9b066d87fec2d8e082704b382c24192617ff06c6946d4172616330f619ced42ce60c0b05958ee5c141a17ed050e832443d3a0d892774825b4fa6a1fe104d58b4a41ae973b58b8487bcc2f961e2b0b5585cd4fa6a659104b6878bc3d3a4171137282474114a17492d709be82a36b17ff060d8286c2ce609730f7985f2c3c5616ab0b9585cd4fa6a659104b687a742fda080d06068208ce3a97cb585848324c2ffe3b7d271a859cc3c5616ab0f759b4d410467d353d9a82e4c3fda3b970b9587cac12e60b73050585eac1b121eb10f665ecd616120a1b048d825cc11e6172b04858db5c1b117d358fe882db418996d3585848324c2ffe0975055182db43d860b93050d8246c12e608f305d58242cfc6b0d890f58820743d994e35864982cac18360b930ff68ee5af46b0b0906528324c2ffe1e4323ea832b413be44d506b6878ac12560d2b0b39825cc16e60c0b0ed587b2c3f9609ab0f9a82134189a16d30af887bc43fa209650f6685ca41b1147d58bff8ea9c794e301f1af38766c19b60abb053d87dec2d4e096720ea82a8c3dd609eb0b39825cc1656092b05069c75616ea0c910ff093ba283ab17ff0ae182ebce2e21e2ea76ac2a4c104e0967166259b56141a080d064885fb46c7e1e9d0ff099342a5ab3681316ac766c150e74d4be6ac32941926096516248f2c2e9ab52d11532553562d4624d30f51513562ffe1e4306b6825d2d1ab16730b7552356170a0ceeb86ac7b142e9150d5864985ffc3d4637ef1c3157d56b8422930b7aac5f1c104e169b0ecd878ec18766858bdaac2db413915b55920787d64baaa08d8b9aacec0c66e60866b1aac2a3468f94355854698542faab0a8d20a85755610020c09050487a842f821e80b2aac2004194a0b9d0bff87ffcc8aa0815060a828542d2e0ab706278327c2d3e1ddf0bef830fc127e16b50be5859cc18363be9262a859e43cf20baf0f1782da4f6494c55864985ffcbd2a27c8b22ac7ffcdd2a17690ff38775c1b1e0b8f042785d3c119e16cf0ee78d564a7294f9585c285a3aef2b1e3b069d82cec2d361d9b042d85e9c124e0d67320454e5616d27c2526ca50e561802179d32fc90b1411814d95865285ffcf32a1e7922cadfa54191d7995a0ca8323c4ee217ff19b78790c112a2288a0cac7ce4fd2b7b250f8757a5649a62422b74ac3294192617ff0fff9e9943dfe15ff0f2b831dc14ee0ccf062f8297c3fbe177f270a8590c192a16b50be587f2c1056))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0130c187cdc3f1e1e9f06af8237c2b3e754d042282e7c8f32080705038581c2d361d9b0bcd82a6c2c4e0bbb056d9f1f48af96183af419ba0c8efa0adeaf41d1df4136d6e83bcbe91bf48efa08010584832942ffe1f3f0b9f82d641a1a68032c0199c0c2f4a3be9060d8286c1236167304b9823cc17e61f0b0b9582eac1036090b2d018fee4fe070ac10b6087fc43d620d8905b68f1a2ce0708010584832942ffe5b5d2fba87bac13d615eb0b39825cc16e60c0b0b85876ac3fd6092b0f5585fac3fe65a031fdc82b042d8209c10ff887ac41b120b6d1dbb85dd4ac07094d0b62833142c860b62ad01c200416120ca50bff822843e420aa10ff887f441b12081d0f94857343c1a1625056182f8ab0071db130015a00e194a1e651cb88aa64b6b96003840082c24fbfa3be92dae87bac2bd6167305b98302c3fe61ff1061887f4414623fb906c4832845e157dfd840082c2418360a1b0b0d8246c2ce6097305b9823cc17e60ccb04a58242c3fe20c310fe8828c47f720d89067c832844bf166fd8b869e9928dfb477d0b5f826fc2c9e0845060097df413026fdd060085e8417224cfd8b8492744e1fa169b0f1d8589c2e92457d05888f432e1fb16bb0add85b643bb21f03068c57df61802374937ee92744847a7e3d046051df65ce20a7306b987dcc2ce60b73047987bac2c36176b3abe575f61462081eb6bec7e64caf94d7d8bd0915f2eafb17ff05869fa32cafb1e250642515f6108a32aabcbec30042e120a930536859b43e9e08ff057f822fc133a17c704138309c2d361d9b0bcd9d534108a0a9b0b1382eec15b61dbf19559f1f61aa20b510bd08d52298fb0c010b8482a4c2ffe65bd355e829b42cda1e6d043b87d3c17be08bf053f82674845a532d399e99cf42f8e1fc7152c85a6c1336170d054d82e1c3b7e7cbd0b9085b5411820cb5048887c542de965bd860087cdc3f1e1e9f0acf87e7cb1da532d2116823e4f97a1721042291e64100e16070b4d85e6c15360adb16a45aaf62ffe4cbd0b5f825fce67a42bdb39e8afd2f97b0801257687a02d97b169b0583532f6d6ba08f9305e922f42f6e0b4f05bf8577c927948bdbb9e82002e17b087b05bd96532c17b09bf056f820048a7a09b70bdb9dcf6a65a633d0f4059cf62f960c2b0b3985dcc1816080b3f265ccf6194a3d3922d058cf62ffe0b0d17919ecb2ba7b179d066e834629a7b167304b982fcc14167e4ca29ed24f42c9e4d2d2116984f2927b422d256e934b4c27b0c7521b6504f6847a08c0bf1ec244416a21f5b046d8336c2d36099b0ecd8261c2c4e0b870f9382eec10ea6edd18fe508f62e120a9b0f4d8566c2d36099b0ecd87d6c13f6080705ad8915416a208513e6e82c442d5208d30ee287f92dfbb0c010bce8354493a21f5b046d8336c2d36099b0ecd82a6c130e16270afd82e1c3e4e0bbb043a8930463fa1dd9376e823043cb21e3d191b87ef43dea0af5058887bb43b8a35ecb76ec30042ffe1fc304888bac41a4216f50f7a87bb42e854add8f9f91974108a5b5d3b4e85cfaf9bb1709064982a4c15361e9b0acd85a6c13361d9b0fad8201c16b60b51042887f8414521ea90b548f9a47e8a1fe504b687d4c118a3c69163156d76ccba17feb5aec5ffc83da525d0f9f85cfc845a465d332e5757611f208452c88535763cca3be9060d8586c2ce60b7305f98262c1ae65b54b8aec320c108a1f12b0aec29841769415d8b13878f2fcbb0a9306a99cd52dcbb0c0b0ff98362c72e25b54b32ec343489a1465d8f75857ac2ce60b73060587fccfc99525d8b8482a4c18e6779d0536859b414ae08770fa782f7c11fe0aff045f826742f5a17c7041385a6c3b360a9b0b1382a1c9f3b340f20865de761802170938ce825041a8215e10ef0835242eae0ad706cb9767411f20950aecec7d6c19b60adb0b4d8766c2f3616270b338219c184e0845149c5c676f53a16bf04df8593c136e0adf047c82114ed3b49d1069755a76bf1a1d9b04228ea9af53b179d054985eb49a3a6c9d041e85d4c1aee08f904229b132d93b0c010b849bc7416821e49047b823e4108a0c831d538f0142f6a1d9b066d8d78419ea3b56b78ec5c2415264b1d05a285d143f1e7b1d846f96c7611f26b1d842288a9a963b631d0422823e4e6a9631d934797474da397d1d865485d22ba3b0845197c5b476681e4d8ca68ec30042f3a0915068a85adc3d3e163f059f97a34bf19711d858889142a23b0c010bce82a4ce03a24550fa98766c3dda159b05dd8249c11822d650bc8821643eb608db0b4d8266c10f60b7b04c382e1cd03a1fd905dc82d943bb22f9711e45a0762e220d431ca25c0762e4a0c010bce891543b36159b0493823045aca1791042c87d6c11b6169b04cd821ec16f61e7b05dc831e43fb21dc316db85c443c7a0ce504a1878642e7179ed846e967b63cd60d6b0b3982dcc17e6160b1284507b610020ca525768799477d20c1b0b3982fcc2f960a090fe088d142d694aedadb68e5c41816160b0485859cc16e608f30f75835ac123644ecb276c2114973144ed91a289a0cd74158ed85cf9a3b62ffe170d32aa5c3b62e121d9d1c8485f1c184e169b0bcd878ec15b6576d86a882d4417223770bdb6c2114c1595b6d840085ffc161a364f17918a7942d69436da136959b4dcda1fd1040082c242ffe0b0d1b278bc8c18120ab53d968235445421e811831824a43bea4388b736c5ffc14120b0d1b27559b6194a0ba90bd48e5c445420c0b0b3985f2cf659526d85bf832b47605426d8652941b42f52397106058582c2ce60b7305f985f2c2d560c6b06b9832ac80d9506d8bff82c3441b1406d864987ffc18621e9504048a0e43d1a33d8b3d6c200418020b9d0bff82114c15a0b6f0f57891543b36159b05dd8219c7606081f0656828c4cd1a0b7f050494cb417e6080b0b3985dcc15d60c2b14ac8248c16467cad0f40833043d2a08c1065a8216415aa16d9046e877a41ac629babe56c3004173a17210b6a82304196a16190b4a85b6411ba0b190fcc87df42bc6089eb056d27443f9e) (ReplayFast.packedGroup 6 0x8f93b39525ce10da1ed72931859e410ea09870b4d87d6c16a14e73862287822ece708452d3982d42cce70ca50bff825e4dbc55a738fad8336c15b6169b0ecd85e6c2c4e166704338309c48e94c73865285ffc11f20b510fad8236c19b6169b04cd8766c2c4e0b8705dd8219caf6653130f3c9facc186d57b384228ebeacf670c010b84825041a8215e10ef082f842fc20d4905a48279c3e2e1757056b823e412a21f5b046d85a6c13360b7b0b138599c3cf60b872d598285afd67179d1260915f4108a0bd9062c878f43f7a32370f7a56ace2f3a0a930bff902cc3ea67b330f1e821f4161a64b30f0b85c9418b20bb8b259c32942ffe1e7917918b18497c62e710ef387e14e67140b38f768350c13e95f338bce9eccc3c7a0c5905dc9863416ca62c4bd99c250c3c320d38b599c30042e120ca50bce85ffcd8a616790f3c829943b4a59d3048a82c542c7a0cb7054f87a7c17be163f059f87b742f5e253105a88a9a43eb609ed0b4d878ec117616670ba489e3c44020a29059287e442b520cb11bbe9e0cc16c21e61173888a8494a60a72bc19c5ffc108a67d304a887d6c15b6169b0bcd878ec2cce0c2730e68577c5a7242bcb3e9c5c242ffe1f91058690f4c2d361e3b0ba49974ce23943d386c387a9c2dea1eed06768338c77a265d386568577cce7a2958ace9d874c3f1e1f4f05479c24c48a961d38bce82a4c84a678d305c185e0c3f0608430ba982b7412de343105579d8643b360d0705a88236c13361e7b05c3834e413ea1ef50b0c833b41aa978d3a3a99034cf6da17770baf831cccf5a377ca069c30042e120a9305a285d143e8a16533f29876ba8ea7179d0549831ccc2a6086306318354c2eee0b6f1bbe8b9c448aa084505398766c2ce61efb043382fccdafa526d040f8bbdc113d6153bdb69ccb42c5d7e538b1785c4416a21f5b046d85a6c13360a9b05bd8329c3cf65252a529c59cc3fa22c0ea929d1964e4b22464a129c23fc15fe732d0f975b14ec8a60c732989823e4c9d96453a5c9829142f1e0a9f0f2f85d7c80a60be539c98880280a74f930efb9c58c3f0a2b8ea7c9c3004a4c6450d2fc689a3c3b360bbb047c99c4a97270c732ac95ce4e2e12166706b38dd242d36085b0fad82cecaed97593843083562ab271709054998c4ca6265e9305a285d143f1e1e9f06af9ec7283270b9d334985ffabd276a930b1f82cfce23a24b13d4959a4e460a4d892a495ea4e11f2253105a85aa4e173a17ff2c49879dc11f20b0d17918211468fa2e713a49d3224a9271f731691823cc158632d8ac49dfc4c2f9e5f8d3849c766c177608f904228c662fe276513047c9bc4e59021d9b04338211476056713b8769238c13da09111258823049afa0d50a989d498cecc56313a2898575c166e0cb70f3b85ddcca26526327315944e11f2569ca289d5b8c15e271e304369844cd82609cf24b15844e2ffe163f059f9c47449620c4505868bc8c91860ab50aef8235449ca08f925f182d4475aa17af0b888ccd450e96c138bff82c345e4648c3055a8235497c608f938098311468f970139d6a8b204cac61d9b0ace876742b3608670f7691f8c188a3b02a3f1c2a4cf49a1f530f0e831ba97c70b9d0bff8570c58c2306330448931477d16de385ce85ffc161a2f2326c482ad4e0a22e22acf1c219c3b3608273b465c78e2e120a9305a285d143f1e1e9f06af8237cedc7086d2d8e55b8e8dc678e305fb51b8ee6c66ae329319f98ad5c70b9d0bff9638c77d20c1b0b0d859cc16e617cb06b9835ac161a0ab530448b88af1c741ed2db15638e11f250e2b471c7b143c7148e385a88b724e1d950e38bff82c345e460ab5046a8c18c3bea1ff532c48343c2e1e0af72b4e56d8e10020b9d2eb185ffae6c7080105ce85ffc3fee41ed2eb1c2c345e46633d264490fc4156965638be38309c2d36179b056d9530a92c717cf34a65c58e10da1df6a8b1c5ffcb4e2170d05cb5f98e91860cad05075b98e10da15e6a731c21b42dad766384368583c3dae0bf7047c8ddf2b4c71f250ba45a98ecdfa17fea531c5ffccdfa0c0ea931c2c2419260af12251829143c8a094506a282c5c1a6e173706c785e3c193e0a9f042f8597c3cbe0b5f0baf8267c2ffe0cad0bcf82c343eaa79a31738829cc1ae608f93aa6821142ce60b730ecf85f2c2c566fdd0b9a87ed4192216952ec45e68ee1860ab50ecf85f2c1056167305b9829cc109608cb0af5823e4f94615af04229ca8c16321f99060f876c42c0972a3b7ee927443f227e3d267e5f28e10020ca50bff8570c7ae22e290f32996828947080105ce9c48c2d0217690474833a417ce09d70eeb82e3c109e174f056785b3c2b9e1dcf052785ffc161a0cad06a78f7f411f20845063a85ffcdfba49d106489210c191e15c3055c886a4189624f11df45c48e173a0c930bff9888c12ba16830f418255c2cee0abf0656879fc161a0ca30f75919742ce60a7317385888e2ffe4c230fab969c4d8470b0d04cb5308e173a0c93286182d74134615a30ed182e8c16ee1f7705e787d7c1a7e0cff05ff87afc195a0d7f23618798416c22e710539879cc11f208450b39825cc2f9616ab05d585ffc161a1f5504e685cd42d9a1eb10f78822542fda22a10526821fc3e92096d24e89bf74133a7e3d0be385a6cb18546c3840094cb4f9861e810ad885b54139a1dab269e82eaaf9870c310f4a85934fc422d090b555530e1aa20b512261c2444162258c38600886342e1148c3a3a685ffae1870c7534765430e10020b0906569450c150217510fa88234419a20ad10aeb82cdc196e1fb70f3b85ddc1a0208890f5b892bc176e17ff047c82c343eaa2f230b9a85a5447a5594386189788492870c310f4a83132a287080105ce85ffcaf060815060a828542c2a1e15055b8313c2d3e1ddf061f824fc19be7c431cb89d10c18157c438bff9910c77d20c1b3a21c59cc2f9623f0b221c23e4108a6f830b6f9a10e93a21e2ea421c3004744a7e3d37ee85e4482797f838fe885db418996f838bff831d42e1a5674abc1d31f411f2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6edbbef883234f6d976db865282e7419261fff37cd82a0c2d061e8306c98255c16ae167704bb87b3c12be0a3f0fbf877fc2dfe0b693ead859e414ca16650fd288d14feb64b5b2fad5fd6ee0b6090eafadc20042ffe1f230f75857ac2ce60b73053987fcc10564e50a5adc5ffc5ce20a730b3987bac96597d5b8bff9a56caab6090f32ad8b9c2aab70c73322d5956e14e616730f7582c341945695b86529796c3d0a7e5b048782e1417dd7e5b86399116abcb708010bff831ccc8b6090f11a28328c3dd615eb0b3982dcc14e60c0b0ff9820ac72e24e50ae2dc7bac2bd6167305b9829ccdcb9645b86229116e11f27f9abc2dc32942d4a178506c29416ae0b70c45202d5416e19722e2905cc5016e18e67f9b84369a4acae716f9b8fff9d92c3dfe15ff0b2b8795c18ee0a7706678317c14be1fdf0bbf9af2c11f260eb04229966a9b37170904848f8dcfa39659b8fff82d64d5364dcb0f1d834ec2d361d9b0add8249cfd3731fd19559ba6efbd608aea74dc5b2c1396167305b9829cc18161ff3240c5aa6e2ffe7beb063a82c34194a1fff204d9426c2cde6f2d0ecd8281c12ce24552e86948ac3fca0d850f128347aa137352117389382a813717ff0fff8783caa3609b32e868259c3b366f2d0b378bc8c9c163d710ae187bac2ce60a2b0fda8e68c3eaa167f0f568e15aaa370801060085c2415261fff349587ab42cfe2f230faa9230c2e6a1e952f2c85c8419421f212ff5859bcde5a1d9b066d834ec3e760a0704b387f942e4a0b250fa985d2416221ded0528830a43b720d31046082a6c3f36169b042d856ec164e457caff5c32942ffe15c32b35876cc6b423d09138a5efae2ffe1fff05df9a3b42e1a450917389d7ac3c1d7deb8bce9edc43c321e590f1e5d7ae194a17ff0fff87f0c5e464ceb04d982394ba1a5b5d38158599c12ce6f650f7585a6c3b36166f0b39856ec2f0e092735458570c1096457d0b468347c16320d510be28925299d717090fff822542e6a1f550b3f87ab4b63a301f1f1b9698c43bd60eb8b8485ffc3ffe0ce5057285b941aca756b05df9a3b42e1a450917388783c112a2f230b9a87d542cfe1ead180f897ecd2e1756b8652831d4ab560c650b8485ffc3ffe0b5905868bc8cacd6166f2a3585c443d8a637111928d8faacd717ff0fff9382c6a4215c31eb88b9c43dd61e0f0b399a4ac14561ead0fda859fc3eaa39a2aa35c200415261fff37968766c14f61f7b0ee38259c2dce1fd93be58783cd2561ead0b3f9230c3eaa17350f4a979642e420ca10f9091cac435208c3043c9e1043f2215c50b8e8fe92ab5708010fff9a8ac15e2662b04868bc8cc096692b0f56859fc91861f550b9a85a543d2a5e590b90832843e42472b045785c24194a17ff0fff87f0c2e221ec53db88d8fc3b360d3b0b5385b9c4dca17490f5487e443d66166f046185f0c6a42254d1ad0821f42b4a1eeb0b398d8a28e571709065285ffc3ffe27570b8887b14f6e2363f0ecd834ec4dca1749060987e441a3e166f0ae185f1472f9692b860085c246bce301f12fd8f8dc121217490fd8822a4118209112774598ae3ffe49d104575e8ae1776092724a55a8ae3ffe1e0f23be9e38aa4570b9d0bff824348f962e7117919d24a9857166706b385a6c10b60807059d9372c3fc9682b8fff828c43bdd702b8fad82b6c2d36179b0b338581cdf975d0d0ff253f2e9aba0ca4bbe5c32943ffe67cb85c2877ba8f97090d179193224df156bcb865285ffc3ffe16790f3c859942cde08af04229972a9b9717090b34821a42e9165cb8b8494d94ee9617113f658d8fc2f227b710ecd8259cba197ecb860085c24f996363f0fc885e44118216193db88766c1a7670d511dd5cb2e180217910edc89c9411817ccb8b8482a4c1536159b0b4d8766c3eb6167b0403834ec12ce0a510fc885d243d8a1fe50b92856e43ea60d43059c5dd2e2ffe1fff05df9a3b42e1a734aada5c336c1a7609672d585cd2e2ffe1fff0fe1953143c1e1f8528a585a342f0e1f870b4d8766c1536162705dd95cb292971dd92a6c82f62a297414b14558f192829717090acd8ea143b360b891d925d92e16d25d8b048683234b4e27a65214587b7c18fe15b704a782e7c3f7e1dbf0ecf85e5c18e6644aaa25dd9648729644b8422832942ffe4b8b3825859e49b99704b97919012c8715604ba0c9999ca80974c8937c5823e4b7156f8b840082e74156a16b52db1823543f8279ecadc5cb9c46a4275cca5c5c329411f26e0936c49298a87170c0f047c9b822bb175c8b21459458cd4c61edf063f8253c173e1fbf0edf8767c2f2e08453f455862e10da3e37117b5fa2e194a17ff047c831ccb222086d253187bbc170a4dcd28615aa2e2b360bbb04938caac6dee31fca145c7b9cd4c61db6ae45c30042e120ca5063a96dcc3d0a1fa506329edccf6160b410ba085b443da20d77047b823e4194a0c73338595c2e10da78a8b385c7b5c8e170b850b1b5ec2e2e12660b044b87e3c3d3e0d5f046f8312418020c73047c91e64100e0a070b0385a6c3b36179b054d8356c2c4e0bbb056d8b5941aa208510bd08caaa9c1717ff05868bc8cc415660b85499082c16a61757047c8329468fa520b85c285fbac417342325f15082e194a0a933df98254c15ae0c7333f985c3c88170b85040f5e02e10020c012ff9823042e420a590f4085a1418624d60aff9c200419825d7d0f40856c4429d67f384369678c76057bf3863985c24194a0a932179829b42cda0a570fdb87d3c10be0bdf0524826742f8e0827061385a6c3b36179b054d8356c18760adb27798583c170a15eea779c5ffc11f20d5116b282c3410a20a6f1a9099dcc4a9a704d0556829fa85e70c012a7982bc489e60d41047c9cce2a9e778f30ef3913ce11f2317cbc79c3294170a08f937b9523ce1802170904a0835042bc21de12d3982542dee70917057787a3c93a2082eb3b9c300417420d50bdb9d2d342ffd5b738bff92d341802170933d99accc168217410f24825241aee08f706399e5cc2e221fd6bcb9d31cc92e6) (ReplayFast.packedGroup 6 0xcb338ae5359e2e620d312a939b2f463054567860085ed4176a092119e95259e18021e8737c68216c3c421fbb05ec5799e18025667195588e04eb25566786bc9bcb2cccf6267154b89302f4cf1fff04ff8b1842cdd4a6785ce8324c13061fb4b133ce15c552e7b0123c85719e3eaa1f34b633c5f64c38d4c678b3982dcc2bd66546b233c570cc04d44678b84834ec104e47a6b433c20043d220ca11cf89971ac0cf09730bb98312c3f1624a0b7d3de3243d394fa784ab87d5cb4e157a7970585c22cf4f0c8d25d351e9e5f921e9cbdd3c78ec2d3617a70b8952e9e11f20c73378954e9e2ffe0d0d368850e9e1a3216d8bed3c5ed4176a1dd905ec829841a4208c0b2d3c5e7415361f9b13a585a6c10b6088705938d03c2f6a0bb5042a857f43c794ea78ffc95f02ed4f09090bdd85e6c147546a78bb882302f54f179d0bff87f0cd78d4aa78b39887e2e54f0b9d2dae87bac2bd6167305b985a2c3cd60d8b264387d6411b273270bcc8237419aa0c95045a5429e804e17feb053c24b4141d40a7a0838f5c2fe4f1709069d829ec3ef60a070b638209c2d4e3b370ba456c9e2b3a1eed18d452c9e191a3634b993c2004173a097d0bbe82a645a462423045a820843d015527860085e74130209210eda857f410694927846c95f1c3eb15127869682edac24f15e511008d8645b6d5e27864994f1c2ffd4e27840082c24194a0b9d0bff8570c2f8a09650bec8b8a42d720cb90f40826443d320d89046e87b24159216430bca85dd2f04f746105ec5609e17760927153290c1ce8c15027866282592c04f17c51fc05009e3d4633410b218790c54ad4fc78bff8570c6c9557c784008e43c173947c786399de1af78f16190f0c884dad78f08fd05e152f1e2c3e0985057754f1e1816090b1d8f859cc11e61eeb048d8a7f2eb8f0c8b06a58a312cb8f17ff0ae182ae2f38f177906575671e194a16c519d85271e194a1625060e87ca2c38f0ca50bff8570c184a16b8b763c324c761646c6bb63c324c660274472363c278c17257ac786bc8ea9c794e79470ecd9c57414f6096728635f31e173a30d50bff5b31e16120ca5064985ffc12ca1fc504128362417261f6d179b5c31e54ee0800a863c7e643c4a24d506098584c3fb2736138105dd1e10021ea105cc59d1e10020c01058c829643d7208c10f488b6faa68f0b0906528c07ca4f66b1d051482f144f120d88aaa3c35e4f28d65478bff901342d4579478bd38319c2d36179b0b1385eec9295614784938219c6b1d7e4785038209c6bc2159d0b8482a4cbeaa29310b598c692b48f17790b575a91eb0066702a523c30042b360bbb05438249ca5a208c12183985742bb174478584832941926096519808331417260d89060e95a82a08f0c010bce824541a2a09b5056f5be1ee69a0c1aa7c3c83e43db17787b3dd96e1ccf0f164f054697472f70f22ad06a856e1ec70e0cb70f5b9ce1e151a08452bdd58e1e1802179d203d98a1c122a0d153ac3d378415be08f91bd45161e2e1209b51bd48221c190e0a870b4387b943ef2169b04cd8766c2f361e3b0b338796c19b608271af0828ec2b3a0d0905e489062c50f0845328350a1e194a17ff0f2182b147fd54c87901f82e72e90f0c010bce8a52c3b36159b05dd82a1c124e43072843c5ed4176a6f07069087ef4ac196f0786009ec1c13b20a61046059c1e10021ec11fdc5ec1e2f3a43070bda82ed413b216553183c2ff43c7943079b9d85e72fa0f0ca30b21823743d3235a0ba83c2044139155078ed89f7f2ca0f0ca50bff961ecac0e16790f3c9e1ec3f5e6edb06975041e3dd615eb0b3982dcc3cd60d8b191c5581e194a17ff2a7d856cc3b6615a50bd287994840e787b04cf5081e192674fb05c98306c1436161b0f0d8246c2ce6097305b985dcc11e60bf30685878ac3dd60c4b0b95835ac3f16090b22fd96feacff71faf0b9f82de4f1755bfb847c9f5543f5e3ca71d538d79c603e1d9b066d82aec14f61f7b0b538259c82f545fb840082c242ffe687b2eae823e488b63aa7048683234101e1d9b0b9f8209c2b860ca30b21834bc2fb227f1171485ae45712099106c49f9ec57ca09c10b3a99b52e9f7787b055f553ee11f27d5504cf82afceef558fb865282e742ffe0ac31f9d823742cc616c50ae957dee10021f21055087832eef70b092eae9116c603e090d06468203c2e7e5b5d3401914243dd609eb0af5859cc12e60b73060582c2c12561eab0bf587fcca4f60a2906c49b9ecfcf5417bb8b8834bafcf70a090be885bbadcf70801065285ffc3fa20b6d0ff8822843d0209c13e3d9580c57c9527b8b8485d243e925e90be3dc200413820ac10bba531ee2b361d9b2faa8a4c42e4a23a4bc3dc2a34af75587ba43d9a1ee151a204ea43dc329488b6080f303dc2e142ddd407b869f87afc151a57bb05b283394b63957bb847c94b52cf770b9d064987ffc186a76db04d18568c2f461e9304c987d5c19ae0b770fbb82f3c3ebe0d3f067f82ffc18ba09ff05b4823e4c37551bb864697e32c3775cbb0f428329418e67cbb275dc2e143fdd76bb854d8566c3f36169b0ecd8216c2f4e0967059389304c577089311fb87c4af977445b0587572ee93b60c73229d532ee2e121fe51c5285d24123a15a8bc5dc32348a1a7a4cb45dc30042e120a931372893543d8a633b0ba482acc3b861f9112e5829442b521e1104b882302d677086d065682c3c8d860d7eb19dc5c2419b60d3b05039e1042e921f9105928f9dc14a1453b85ac82114ff360b0f3d1d8b9c43cc20b610539859cc19160d4b36ed832941ade2e950bd28b9daf4770ca50bff9b76c1ade5ddb04868323410fe15c33ded8f5c42b4a17a50f32920ec14e6167306458352c5ced483b84009576c2ce60c0b05c58212c2fb22e290b5c87a0413220a9517748f302f7b708010f75857ac2ce60b730539820ac2d6a7b2d13f45776e89465910b6edc7ce4ebb54ddb864689152ebb76edb0b575576e10020bf30be5828242d6a7b2d1ab85276e194a17ff0f3c835bc2d5e7edb863997b6e108a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17a70fd38219c18ce169b04cd8766c2f3615db05fd82c1c188e0b4706738796c2bf60ac7066d8281c2f76604eb167c30042e1240570ecd8256c2eb60cdb069d82aec14f6097b0fbd877ec3ff60a070b638209c114e16a704b387d9c2dce53f70bd38319c14ce169b0bcd8216c153615db057d82c1c188e0b470b1385eec2c766e8f0bfe9613c2da21ed104e8857443dce1737055b825dc3eee0b81062085e24109209b70f048d1643dae0d6b0bb582dcc11e6160b0fb98e5c45ce208f9064683294f09e5ce9049b83614ef2e1636bc27c21449e1d584f8b8482a4ccd1e6667047c9813e191a489718fe9e09ce12e4b8f0f4e9ae3c88ce0aed0b76877144d356b8f84c694e3a971f091d0f0e91b5aa71f0a93064e9b63c3ea608133d075b63e18021709054985e4c2bda0c331bd787f94195216a92774858849e1d618f85ce823743c0668d50f355ba3e2e120a9327d39ea3ccd1f0b450ba296c72f51f0ca50bff9e23ce61e16790f3c9923ac51f0b090f75857ac2ce60b73060587fcc9c1e0d88b247c9304a12e31fcbc47c30042e1216d10f6882adc12ee1f7704db878243dae172d3b2553c3e2f3a31fd19558294411221e190f1e8284c17fa0a2cb987c2e74861e0b5d39cb50c3e10020b9d348783054142a16150f0a8327c107e0ca5064695e5ad21f710f23e35243efb2e0abeb887cd8acec1e08f918fe89304e12e172d0b7b5383e2fa20bf0bb07c23e463fa24c1384b834baf41f17090bce886dc131a0b89168c830b4a3ae17d50f7e87dc41a4a1eb2ba07c5ffc3cd638a306b55103e173a17ff060d8586c2ce60b730f1587dac3dd60d6b046e8590c19461df53a2487e34628147f7a0539ca9af7ef1fff23e387cb43f567f5115ab54fde194a0a930bff82d64fcae5a770acf8265c19be1ebf055f8267cd92e57b133338589c3c4e0d27040785a6c1336179b0b5d856ec120e1e470eed85c1c2e8e16472cdb82634ccee1f5304698323411f2173f3b3b85ff43e060d032c3d90f5c3f5e1e790ae18c1846a42680326bb85c4c14c617d30fe996c74633616ef05e2949ec8dae0a310bd28efa479ae0a1b0ef4825cc2db20c4b33a3535de2e120ca50f0991b5c14520b89048e8a7dc416e0b6d0fe896c742d520a510ff09bf5c198a16eebb3bc7c4c8eae0892b33bc204c3e260d0328eb569de10020b9d05499f6dc182a0a150b0a87854192e0c9f0b4f820fc3c7e66670bfb85cb4ef6e1f530409878743e2617130f4e85ff414c6096d36b285cd2ef6f0ca50bff8234c191a08f90b6f946d477d266750f3c82ebcf64a1e2ebedbdb6dcf36e4fa6b6dbd2adc148a66670efb996de2e5a47c73cdbc5ff4eead59b7860082a4cb56e1f53276a87d8c15da670d358685c4c3e061dcd0ba687d343eea092104aa56ade10263a2b246b52adeeeae17fd126087c0c1a0616270f138349c164e169b04cd85e6c10b616bb0add8241c3c8e1ddb0b8385d1c2c8e1f9b3dcb8200416121709065282a4c2ffe0c8d047c99eec8f322a972d6b82634a3ae1f53046985cb4121e0c0f044a90f5c10725f290f3c8570c60c266f5179191f5c56c21713236b857dc15c60a2905c4824742f8a0d89105b82db43fca0ca90b54820b414a217550fea87f84116a172106ba979642d8209f706629bf5c3cca16a3162b8d4dc3dd617f512f8883badfaf0c9304e48eddc1a16334118c451f5e2e120a9305e987f4c2fa6319b0ba496e84f32d43d78b849c5c4fe4e4ed705c49cd841a261e2534eb87dc43faa0a2cb4ebc30041302085921d35475e180208130f0e87f34185a0c610fea53b5e2ffe1fc338b89abc4fe4d46d78b849205c2e915ad78b8482a4c2ffe1fc3246b87d4ce11a4ed5057685c4c123a6b0d0ee685d243e86174d2da5834445aad48d78409878742e261e9d2233835345dd61fcd06b887f52eeaf1f1304498204c8eaf1e132dab5ed5e2e5a47c6adabc3004152608f923cc9b25caf621f530b1387f4c2ec617d30b4d87f94633616bb0add822943bb20bd938b8876e41a32162105285f95e180217090b6887b443c921ee70b9b82adc12ee1f7704db95ec42c4e169b0fed939cc3dae172d3a2b85ff4a0ad7457865287c4c3c26093706c2858dc146260571a2c9415e191a428ab02bdbe5c2ed5405785dd8249cbf2f08672ecb5be5e11e669a12cf65de5e2e5a668cabcbd68342dbe1e652cfa5ee5e3ebe5396adcbc32942b4a20971df45ce5e3d7e5397a3e39999c2e5a0b0ebecbc5cb4121d5d97847c8ebeadb2f098b0b398306c77d2098b26338362af32f16f70b96834bad32f09a526065265e3ef21738b8cbcf85c157d51978b138249c164e169b0ecd8216c3eb60d3b0fcd8c092cd2f0b693c3d51a5e63827a978f1d834ec1676169b0ecd8216c2f4e092706b391e42b92f159b2c135b25e15361f9b0b4d8216ca711649784008770414317897840085a845af168979bc0856ea912f24c13ca35c25ef78e179ca84bc5e74f28e7bc70fe75fc5e194a17fd1a2c82c4c3cd6176b169c85e9c2ce608f306c285a6c17e61f73044f82a6c15f6780aae8bdd85c18ea4ab9063985c4cdeaa17a70fd38219c14ce169b04cd8766c10b60a9b0f1d82b1c140e163b280c5d85ecf4e0c7eab0bc30042cf61e7b06bd85a6c1336179b054d878ec10760c070fe387b1cc2e16c17938683002982f0a9b0fcd85a6c10b615bb05939779ab02f75e7046e5a05ee02e0b08a40bc2294e6c17017860582e2c10966c6706c45ff9e3d861fed0b995bf9e2e121fa9053485d22afcf16270bdd91f9e194a1fff0eec9e09c16320d1f0ef785f14660237091fc05779e2f3a2f971f4a82f62ebcf0b9d0b9e82cf42ff145e785828232c1996167304b985b2c14362578b0f3c30042e12179d05498ea9c794e25fb180f8766c12120d09053d825ec3bf61ffb24b3820e4eece398b1c8b9c574112617310698828843c42092117d58c60c3b6a0ca90b4d857f4d63a16270f1e87f4c137a2736bbb3c30042e120a930fd8829c410c217490eec877242f761fe50bcd8229418ce) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacb1df4897e46eca0964e200c300415263aa70ecd97c24603e3ca71af387fec2d8e082706848242445964bff0460896ac3f621793236b57ffe194a086d1d538766c86de1e253c3f51ffe9f2a0cf6bdffc5e9c2d360a9b3ca352ffe1802356f05388dc92c7ff0ca53d7f9f3fc2b4a0c651df48286c12e60c4b04228d56416d261ff337f906547e120c8eb0ffc33dc10da3aa733338c07c3b361dc70413939facdff7e7f06469a1faf5ff0ca50bff859e43cf20c8f0f8798bfe108a42ff85b49bb6af9ff0b6905ac82114468a40ff0f16821b4195a0cf706a78f7f4194a0c8d27ca9128ac1ff0d8504c7503fedcfe08f93f3f8793c2e5a70c3180f8ea9c794e35e70ecd82aec104e096721bf8f7f41a9d437fa2ca83004194a17ff0ae18ba543e1e1673042582ae419720c9105e285f14997622ff23538263afcff0c8d2c88579fe1462487eb73fd116c19ed4e7f8b8493ca47c6e5f090ba48d5bc12120d0926cd8263c2d1e0cb10fd8992343ba2436f17958231415c615f91cb38d5caf0ff098f04c285a3ad0ff1e2d2931521fe1412650d0afc541fe2cce0d670b4d8216c3fb665beb7dfc23942dca087311008599c3cce0967259385a6c13361d9b0add859ec2e4e177b0acd9512adb7f0801386393ce43d0155bf847c9745acb7f0b3b2bd3516fe100e49bf0503566fe2f8e082724dfc5a6c3b361e3b061d95e9a837f0807050385a6c3b360a9b0b1382eecf04d66bf8f169d92a8d7f6c5f295f91d7ab57f0d890f40820742d221f28a95fc2004194a0b9d0bff87ffc115e314b0ef782efc2b867a3f0b398322c1a9616cb0f759ef7cfa7e15a51df48286c2c361e1b04b982dcc2ee60c4b06b9835ac3f1617d91714832e43d02167d3f6f5f4fe194a0b9d064985ffc12ca0aa30612828941a7a1e4305c99f3542c36091b37c385f4416e608f304a58242c4c022395324b87e3478d17a3f858483294192617ff060582e2c1096164b060d8efa4afbe0c250be2828941b12311505c985f443c861f6d0551827ac76ee0973040882a2c169615f93af382862afbf0ca504b28959494bd7bdf865282e7419160d4b0b6587bacbdbe17c504b28efa41436161b0f0d825cc16e617730625835ac3f1617d91714832e47f721e993f6fc20c4b02d5edf865282e743ffe0d1f2e4b8766c4dca1633226f8569477d20a1b0f0d825cc2ee61e8b062587e2c2fb22e29065c859f4173144df840083294173a0c930bff8259415460d3d0f219f354172617d10b0d82dcc12962355130051d7e3ffe166f2b338766cf9dd4b5f865287ffc3cca09a504328e5c418160a0b0b058782c2ce6097305b985dcc1a9616eb0f758312c1996094b06b587e2c68b20cbf262f8766c19b60d3b362f9297c2cde6cef04575297e173a17ff0ae182a8c1a7a618f0b3e8fe02d8bf090d23cf5317e3ffe0bbb1d539aa2c3bb216ad068f82c642cfe1db1138982c1419f215e305189d79c3c054f9f8652876c42f8a3a710ff851e7e2ffe1fff3ecf8c52cf2994b9f8fff8336ca33e639f8ecd9599c2cdd7d9f86008354416a2509f0f1d834ec2d361d9b0add8566c54ca1dd90b108ebb2a33f0ca50bce82a4c3ffe1f5b046d8336c2d36099b0ecd8589c134e0bbb04338ea9cd5162a65195585ab4175a0d1f058c859fc1b0a1db10be29c27c15c60b130fe985ef419c5709fa2f383292a13f17090bff87ffc1aa20b510be4834342e920bbf05c8951bcb8de0911223785a6c3d3616ad0b5d856ec110e099b05ec974f42e0e0d19041a821542b69791f8fff94bbc2cde7a6718308e5c4115e0c0114559a87c17b21dd90b1c829442f427b710ecd834ec843d6a1f8add82eec2d361d9b0f1d9087e10020b090b84832942ffe1fff0ae1822bc3d8a26e518a585d243bde163305df828a4170a0d890be89b7bc2b4a3be9060d8286c3c36167304b985dcc1a160c4b0fc585f645c521e8104089ed52dbdf17ff28538d4dc3dd609eb0ef58790c3eda167304b985dcce81e3b7705c58212c2c960a8b05a5824ac163615cb271388384102231150afc8798c143152efab338766c19b67cef869d89d5cd9df0c010b8482a4c3d8a09c513729305c2e92633b0f9982acc3b861f91052888bfc147208c1042c8916aeedf088d122a55dbe3ffe60eb0f169999cacdd5b6f8bff87f0c3f22363f06a898dbe2e22168ca1b7c34ec140e096737f39bf2a9adf67bb0f16821143ffe666f04b49c5bcccce38572e865c5be3ffe566ea8b7d74342cce09670b4d8766c2b7609270fff9fa6aacdf092d0b3f599be2e5a1e0ea337c7ffc88de0bbead37c766c1a764dcaa537c5e74860e17b505da8776410aa6306ae37c30042e120d513e268ed5aa8df0d5122618ed5a88df606f2e8682114cb4e1fff064195234d15d606f8b338259c2d361d9b04438566c124e4f9cabd7c32942ffe39d90401879ac12d60d6b0bb5859cc12e60b73047982fcc131616cb06658582c2c361f731cb88efa4481e76af05f8826c42d623ee71ae085d64198a0a0504b25dabe10020b09041885f443d020d89044c897e413f21758a957c784c865e167ea157d44bc2e657caf8b8485d94124a4caf9bb88ed5ae95f0bcd0489552be18e60c8304229969c11f268afa3978221c2d0e1e870b4d85e6c10b61627063387eec75f5772f8bda82ed410aa3796a397c3004ea5e17b505da85a6c18aa15bb28c682302865f0d2d17fb5f4be1a3209d8ae97c23e4c6a96d2f8b4e85f941539752f854d8589ca219652f9378830228a5f0bf3263387fcab25f0a9304138259cb64e35e0a897c30741b11612f84b38766cb92d7e2f865082e62bc5f669704cf5b8be194a0c2538705d8be2e1217492c618247446117a2f85ce82374f2ca3af906b55c8be10020b09316782a042ea21689059b87adce85f7dcf3de78589c3c4e09270b4d8266c3b361f5b040385e9c1976177b0bfd82a9c1a760a7b04b39999ccb6e16d6bde7c9304f52e08f922e78599c2d3615bb0bd39765afb9f17c7041385a6c3b3616270b338219caf6145cfb64b95ec4ccce) (ReplayFast.packedGroup 6 0x8191cb464d86100217ff48d08c03c5e4608b5046a9e8bc19aa16430f409103c10323be9055e89e5cf98d95618b8482a4c3eb61fdb0b5d856ec2cf608070be387a9c2f4e0d09382682f243b9215c90f4e87f9414a20bcd0adc876e42e263d570b6c82f4c16720d18e730c3294192617ff0f3282694174a0a65745098744beea91a118078bc8d2742b3a13e638e5bc3dd609eb0af5877acf2ca167304b982dcc2ee616430ef985c2c2d160bcb051582bac2e3608eb058d8362c2b96556505c98fcecaf8184618b928204c3c3a75491f3582d1c2e8e1f470463831c42d36099b0ecd8316c100e17c7119d831ec3cce1f7b0bed88693df430a9322df966fca0fe9ba137a087d4c2e4a08130f0e9d5243fca0b471c5285a6c46759ba18f238251c2d36099b0f1d820ecaf4db3a185f99fd448a5d93a184859789c11e6091b1df460e86102675490f898b6bc168d9da1840082c24c0ae0c090b58826c48291b5a18f169f91c3b3609db05ed8351c3e8e172d0ffb8870c4152249d58d0833c470ca1f913dc36c686ea920c713460646863cd60d6b0b3982dcc3dd6161b1df496d73bd430845779067a86b6ba300f229797dd43dd609eb0ef5859cc12e617730b8582f2c14561e6b0b8d82c2c15160b4b047582c6c2b96e4a17150b4a86194ae0a1064978a8616120ca5064982594d98e1fc5041283624c51e0b930be887db4100a1e6304e49925c2bf1e4a1865282e742ffe0ac31f9d82374158a1e6336637a2861836161b0b3982dcc3dd60d6b1a2c9f31b21430cb105f878286154a0ac52f0082e4b014367bb1a2c85dacb342668ccf90d0a1c1725ef21f990abc86b4de5666e790c5cb4c14d8f21865283614170a176eeb90c78b54e420af1248769c86121e666738cb61c863c5a172d0b6b9999c5c2d9b21b02b87f448b41ab218ae6825342fda5b74f990c7ffcacce1d9b066d834ec3e760abb053d87dec3bf61ffb050387e1c3b8e08270b538259cba1a8bc10b7f827fc2cae0c775210a64843c1db9218ef7b64879c420ca4cc90c32943ffeea214710878b4cf7634590f35835ac2ed6167305b9823cc17e6160b0fb98e5c45ce21def6710c2e1490318e218b8485ffc3ffe1fc31af38c095b44217490fc882944c6de08aeed10c7ffc3d8a08aef510c5c24194a1fff0ff287894164a0d1f0ba4836143e92172d33dd8d1643cd60d6b0bb5859cc16e608f305f98582c3ee635c11cb88b9c4ec41a4218b848324c15261fff6de087f94178a1e250b9282c941a3e1f530ba48234c3e92d7c10f1687ab4cf76167f1a2c825ac1ad6097305b987c6c2c16161b41208d703af830c010b84897ecccce0d0904848c8ac2b922c06ede0c7ffd578208aef5e0c2884722dabc18b8496dbce1a98bc1faa0835950782a3c104369bb6c2deda3c1bf3f9116cca9183c18b8482a4c15e2fb416ce087e650b82e4813b5d87d4ce2e21fd90ee285ee410520ab30f4e617063c5a67bb0bfebcd03b38308010584a5b0411a20cd10b44859dc16ee0d010f1ba7b043c5a67bb1a2cac1043cd63ff11cf167b06fcfe7e4772409d0bd55820bb70bfe82cb4cf7596c1c9609f9fcfc8ee4810486aab042ffa67bb059698b3cf291aac1ea408935c3e2617a70b4d82a6caa8d92c18f16832b4cf76eb8105ce8324d2e82a4c10ad18768c17460d7f359d876c43c6a2e7104e68adc43ce5a4c18b8482e7419260a9353a087a0c13061e7f6ba0829443f2217490ae287d4c9bb6390d0bdf824343eaad741052883244141a0b2b0b95859cc12e617cb0f398b433ae8349f1065765d06163e1f1f53a0cd16500821fd1302b7ed06194a0d8505c2828dd3a8267bb0bfe85dbde6831f990eec856ec2d360a9b047d9c5c4e17a16f90bc887e4466319d418f1682cb4fc8e090d3167827bbea831709054987f94178a1e250b9282c943ea617490469857b43e9291410bfe99eec3c5a7e470f4e82435870191418652b4e043c5a086d065699eed8c82b44106c28345c163e1f1f0f1b8247c68b230590ee8830a41a220c2ee320c2c241926ec4137318283c2bee090f05878d16412d60d6b04b982dcc3e36160b0b0d8362504830b931df48278c183a34f10b997b1062dae4e6333338985c52ce2d16da20c200416129b810468833442d12167705bb834043c6eb0413b6d878b4165a59113a1782edb6083345904b5825cc3d160ccb16bc89c4b00831e2d065699eec68b21e6b06b585dacc0ae45a10b3982dcc11e6091f05f98582c3ee60c311cb88b9c45d720c08cdc0eae05d7036edb060b6ae069bb652f13aed832bd0702d3818f4e8d79c6e6e79473b3b70e06e45e3736c1c0c78b499b24b6133dd7760610020ca505ce85ffc3ffe17690fb4823a419d20ae905f387f9c13ae1dd705c78213c2e9e08cf056785b3c2b9e1dcf0b0082c043cba0c7331ff85ff4108aee810b3c879e4191e42ff0f877ba06194a355905b4a3205cd0247ff6b40c21b4fcfec400f340d599c3b360cdb069d82aec14f61f7b0efd8281c104e16a704b3b720579020cf704369effcfcfe1f1372408935da901bc81a7ca83293b9030ca50ff297ffc3c4a60ff067b63207f1021f39376d87c3ba9037f2734a49d313c903170905498571418666fa6fc40c323c194af1010f16821b4195a0cf706a7a0c057e02098f0be2876c42c0a0acb05b98292c7e11bf01858485c24152641bf35458766c1a761f3b04b3a8c041aca0d25049287d4c2e9208d30fa4857b46aca35c506c4859cc3d620bf30ff88774418520d110f8768c063fca08c55e8060c06194a09a510a46f4062d1e0b090518979fc2bf2093506a582d2c3e96167304b9823cc18160c1b19b785fcc3d9615ab1df48258c3fe2094d170a8f28be2037e7f6200833ddc402098f3b5d906fc603e3aa70ecd8336c15760a7b0fbd87fec3b8e16a704b3aa805d4020c130f8985e9c18ce169b0bcd8589c2f767826f500c9b943e1daa018b8483494124a17491bd796b84ecee3736f100c2c24194a17c51bfc8fc244292167306258292c2d96097305b98282c1436))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178b0b0dba7455461f6b1ea58b9944c316722f05db79ac72962c4b10bff8580c3ffa34590f35825ac1ad6176b0b39825cc16e608f30f7587a2c18961f1b0bc58586c3ee63be91738b52c4fcfe591173988303d8862e9d10f7b752c7ce62d680ca58c2d65ce62d8b16258d1f1c88b6cf21391796443b16334590f35835ac2ed6167305b9823cc17e60c8b06a585b2c2f961eeb0b058586c3ee63be96b409f9fcb222722f5398b10c4181e092d044a9719bce631f39779069cc6754e301f1e538766c19b61f3b055d829ec3ef61dfb0ffd8771c104e16a704b3b48c3c6630ca505ce8324c2d061e8304c18255c2ceea93144988243c921e7e7f2c8885efce45e08950f3f87d543e6a082b339e82dcc18ca15eb1a6c6a4c76262090f4498f90c43e72d680d898c2c245ce2c6310539879cc1ae609353f3f964442ce6097305b985efce45e1e2b0b958582c12ea1e7f1b6b82db41b11c631eb9091f1b0c6315bb0bdd85a6c2f36162706339902354630801058487d4411a2872110a7748c6194a39717a18856fc13de0b856e18a2f0418dddc31865285ffc2b867d3f0552a30c6198a4ce0fa18c2cb5b242f8310f77650c62fb2785af218ee7443cdda431b5a6967b38863722f0507610c6165af8318faa8b43370630b090649859143c8a0945058b834dc2f1e0a9f0b2f9f554133eafd14fe8877dc2e5a2e711e6c91f1b3fa335e712fdaaf435fa323456be885cb4422e66670efb75f468f8e34593f3f964443cd61d9f75e8859cc112a17cb2e337af46e45e179ed5e8c3294ccce704d06848845c19621f6f0ee892ffc8f8e0c1f0bfe8d164130a1e6b04b5859cc12e60d4b066582fe42bf216050531877a41632089310f185b6373a30b596f507674723424c86cce8e6b44101de9d1840083294192617ff0ae182a8c3c8617d905c98db14144a1fed065085ccc13c60b98cf68c282cc0ce1e0ad768fdb443fedced18b0c87c44d1c5f6d185cea6b4412ba0d5d0f67828fc3bfe40f570a882afb75a32a971a079899b35a3b2d10bb48213c3b9e40f57968f7604149db2d1c1c8b0b44102a0c4f3c5d973d385a3f8d104869f91c98f62ba910e1882a4493a1d9b061d82eec150ec4d118cc8ceb451ee1fe4e268c5ffc161a5046fc68f23442fce0a97207a82d65de420996e468c30042f3a85510b7487ba413d20bdd18cc9a5342b761dbb05dd85eec151a0c8d0b4d8266c3b36179b0b278253c3c7608bb0f3d8281c104e0a3b06338342412121dd1065882255eaa20b4f049687d54cf7617fd1a2c8224c3e261e6b04b58298c15c6167304b985aac1756ab20faa8c5c24749670210ae49a38c111da5518f388784c60d58551d0a8b45443dbe0c8d199a8eb545752711d196882d442e222874e8a8d03d4cff6e15185acbcc8342a30c757f2882d65c721fe51860085e74122a0d150b8a832dc3f0216410f6e836350ca1d6518f388e14d2721e6518bff8580c125a7786c328c5c2416b27587061abd145c4a215df6228824b4cf7617fd560882e25af21e2518652ab145f8a22f6f25e37f146194a95610b4d82d1d27224bc6d628eb0446c6e31494ab07d147bf22c45165c89fc9c3b361f4759c8711462e120c930aef824b4cf7634595608879ac1ad60b890ae2820a42ce60b7305778ac6c1a36161b0b198efa53e41df918b84ab0441712cb910aef824b4cf7617fd6bc8fee443b361dc721b7b1e462e4a37371bd77ee4617b60c3b05dd824243bb21f99067872e472ac2169b05a3ace472722ad910b0f64e463ce2219cf1c8d03d5de427df1069760e462f3a0a93061e828f43f4608632e8b6b646194a0b9d054985ffc199aefa1044aa1185a222dc114348856cc2b4a17a50b328efa52342300f060d8286c2ce6097306a587bac1996081b5608a55842d3616670fa98d8dc2bda0aef0497834446bae1dd15048baf841886b091065161a4758220ca505ce8324c152617ff0fa4a55842d361e3b05a38599c3ea636370469857b415de93110f5287694125e0d111aeb87745be220b93060d8286c2c36167304b982dcc1a961eeb06658206c1ae60d6b5048baf8418861f235848c2b0c11ba1de306b19b6fb41230a93053182f4c2ff21de95d7077c462ffe1ec35388859cc1a961eeb0f918310dd7c2bae105319bc834e230801058485ffc18160b2b32828362419620a1d177797dec2c860d633ab28a6eb26230c9348d08c03d2742b3a1745098744beea7cc7175d8fcec17261eeb04f5857ac3bd60d330b39825cc16e617730ef985c2c2d160bcb051582bac2e3608eb06c58572c9d4dd111858485c24194a0c93054985ffc2ffa345906b582dcc2c16161b1df4ab0443e92956106c485a6c3f8a16670fa98d8dc11a60b930f61828748742086706338299c3b36179b042d8336c86de17bb0b1d877641a121db913e577046d64ace616608ab046653e7f26e608c329415261f494ab085a6c3c760b470b3387d4c6c6e08d30af682bbde3c290110b328bc8d26c208b506b182354f45d90118400832942ffe83e10b398352c2f961e2b0f75822d4b6ba1da50497834446bae1dd175f08310c3e461df522c882dd43f1a7d890ee085fe3d7c32c550bb38239c1336179b046d8301c1af60a510ff2856e4167183e1840082c24194a0c930bff829cc18160c1b06c482e4c3f8a1ec3050eadd84ca0a164306b1832c43e46590549b085a443b4a1e810498a5d83e3c30b0906528324c152617ff053182f4d26c216650f5287694125e0d111aeb87745c5c20d895d70877a42ff20d4b0b398306c17261ec34a706eb86477649970ecd879ec1776099b0b6c8236c180e0a510edc87f93c5c30b9d06058582c2ce60b730f798352c2f961e2b0f75835ac2ff208b53d6c820645c4594e1840082e742ffe0a1d4bb087c8c2c86b7610b398352c2f9675c70bfc822d43b821de9046a9f214932e08dd0ecd879ec12d60c3b04cd825cce09a08db0f85832c48c51b761b282832c45ddd9761840087bac13d615eb0b39825cc16e60a73328282d2c10560cb10bfc822d45dde) (ReplayFast.packedGroup 6 0x1f731738b88a61002172d044a9815c18121f3506189e9433853172d405082bbb58530c010bce85ffd7062c589048a834542e2a163d054b832dc147e1f810b2087b743bbae02904869f91c3b360a87058693a3415bde029d8a491f1d7f92172d26f099d837f931ff757e482b7c9bc24586d7e4e952418ea93a12284bc5242f5e0801065285ffc5e4691a10ae1b0b25459217c56da487bac13d6167304b98212c16560a6b0ff58306c12563be974e4824b4112a15df52e485fb458ae1e4306b6b3b24116a0cd56f6487a034b9317090fe682d1c2d361fdb0be38ba9c4675e9c9c764820041612092d044aa5b259d9208b5066a87a05bd920b6d06c482644d02ddec98bba825d410220bf5340b73b262c6a9ac8c764c5ffc2c861e4312a58d4db2d930b9d064987ffc12661de30b0e82df413224fc6cd64c200416121e0d2fbdbb823159317ff21438d4dc3dc6254b1d8a945034593fcc90b0f70b2615c6bcc97e64f59455491bcc98584832941526161f0be2aa924199a0813044aa0d243ea608d3337abad243e120b6d6da487bac13d6167304b9877cc109608cb045582bac18360b4b0f5585fac3d1a3be9162ba3d24116a08d53d17857d462818f498400832942ffe68670f4085b04f8f61e4d0b2182d8c130a349eeda4c2e74fa0e17fef5a4c2c241b122ebb04c88efa414361e1b04b985dcc18961f8b363360d262e1216670f338359c2d36099b042d87f6c2f8e0ba7059d83424121274af11d5695262e121edf0646946ece23a1d9b1258830ede2920909212683543e2931f3957686c5262ffab2493f23883e43b3609bb05438219c3d6a1f13056f8d1643cd60d6b0bb5859cc16e608f305f98582c3ee69a490b968b9c472e2d92105776692662faca495524c24b42bbdca498f098c5f56b423a56d924c20042ffe0c8d26f087b7c3ffa0c031a2c8580c3cd6096b06b582dac2ed6167304b982dcc2ee608f305f985f2c2d561eeb05f587a2c18961f1b0b0585e2c2c360aab0fb98efa41b1a089546c487a342bbe83a153c487fdc5ce239710b96b64843e6a0cd50f40830c49286164d06b682d8b4f1317090652b59442c3ed1114ec485ebc163217c50eec856ec1776169b0ecd824bc3c760bfb05a38599c4dca08a5065493d233b130ca50bffb4444c8ce17aec6c4c24b43eaa1f351738ba7443feefe510bd7716261802179d7f0485ba43dd209e90af485f9c2bae1ecf0bc08290413ba0bdd1d7082435d9120b4f4f4491f1c125ab108cf44e24242ffe0c8d05468253c2c9e08950ffe8d164125a1f550f35825ac1ad6176b0b39825cc16e608f30be587bac3d160c4b0f8d85e2c2c361f730f9a8efa45ce2e9d1057bb0b44151dec8986668363551121e1d0409b44248f8ee7093dfb830d42db215bb0b4d82c1c188e0b470fea894635113a70923e3b9c2415eecf097784824742db2a551111d856ec2d360bfb045287ce5eda1ef09cb84adc242db1cf09cb8485b64179ab70986388a07c17759709bb5385b63ce13172d588469c262e120a930bff87f0c2ffa1ed90add876ec177617bb0b4d8266c3b36179b0f1d82dec17f60ca70b3387b6c2e760a070413828ec18ce1f530f898224c3fa61e130be987f9463361e9d0ba482294179a0bc330c683144185209090f98624262ffe16035884c2a342c9dd1098bfe87c4c18ce247f0f6c704269f0e17fd3dab7f8276f62f6090486975733c13432f1cec7b82613221e8106c482db4f8f5f609beaa8265c3d6e0abf7d0482bc5ad021f394ce87e826101e0b594504768262ffe16a30f518590c3c865a50c504d7574fcfe722f0b9f87cfd84120d2d23e370826194a0b9d0bff85ff569e269493bca8ea9c794e1d9b0b778336c15760a7b0fbd87fec3b8e16a704b387d9c170a86310eec82f641632bcf10fd78570d4de21e1f0ed885f1593e2527b0514b8fc58fe2e7f105518590d6be2618f050d831f412e60ccb17aa79fc63dd62d09314771fc616120ca50bffab9c43be2b5f1055187bac3bd616730bb98302c2b96502706c478fc6173a17ff5b78ab9c56be20aa3723887bac167a167330c78232c18fa2f54daf8c324c152617ff06218590c3c86618f069782e4c10fa16330fa99c234a461c9f18400832942f4a3be92dcb8306c1436161b0af1859cc12e60b7330c78352c18960d733af387ae410622f80db78c32950de21e6537c38efa34de30c0113d5b81c30de30ca50ed885f145972b2f10b398302c18363971274d9db1b65e3080105f98853c181208311cb887a043d229ed0de78c3004f28e085933868230488ce16210fc893ba369e3750d065282e742ffe3aa7180f8f29c6bce1d9b066d82aec14f61f7b0ffd85b1c3b8e08270b538259d56e21faf71b88570d36e289710f0f836143b6217c5232e82a8c2c86618f0b3e831f4160a08cb0665859cc12e60bf305059853336e30ca50632908b356e317093f939e51c17121f13126bb1e443fc9e371858483294173a17ff0fd78570d04e2618f0b3e831f5c4e289710f0f836142f8a1db1293d8bd54145208cb0665859cc12e60bf305058e5c444d20d88c4b8c5c255402e0710ff2949ec17123d370f4e948343d52176305288224c43c63894d738c329418360a1b0f0d8246c2ce609730bb9823cc19160d4b0b6587bac18961f8b04858e5c42fb20cb91b6282a942d4a44df0b77789c6194a15a51f508efa304e30ca505ce85ffc127a1643059eb81c43c3e0d850ed8b91c43cca7dfd1df4791c62ffe0aa30f75827ac2bd61deb0b39825cc16e6177306058306c16361ff30ae58e5c53f61e0718549aa80446c21fe50f898224c3fa63298cfd8c32941b0a1db1366387fc4118a5346dbd8c200416120ca5064985ffc186a23457198ad6c413c24fa70b018300c68b2e7310f35825ac1ad616170b39825cc16e61e2b06258586cfcfe0b97044a913541726370905128b5536b63e6b10bffbdac42dae172d23e3892bc2c061ffd1a2c879ac12d60d6b73989f9fcb222742f0b39825cc16e608370adb82edc17e61eeb0f458312c3e36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2590ecd834ec15760a0704b3b89642cdeca598ae182a8c3c860b930512a30c412c9e2598f129a2ec3fc9c2598fff94abc4295fc598fff8efa41836161b0b3982dcc13160d6b1ceca91a368b3b8594dcc822fb28b343076a8c85ed43dca4a470b2a8fd3b70b3df9943cc8567b30b30b692d8e7a1673c12091f4e74827bb10b309e33ff37c166db2ed9d0d82cc30042f3a1fff048a834543d3e0bdf0fef82da4eb0ddf998639ad7a33f330ba51cb88302c1416167304b98352c2dd60ccb73ccec265a1321e02e3ccc31cde5d18799cdcc82115b731bb9984afa7663b733d599334b66e662e120a930536859b416d20a8d474cbb6642d39939984f287794c5aab598e1ccc7d7c19fe9d98feccc566c124e43073d156766616d27386f6ccc5f1c5c664306e6ccd67b43fa221d8faccc35e43cddb5998bf297933ab3317090549b9666168a174505b4b3a630b33a199054d87a6c982e169b04cd85794198e17c70ae3856743b3a1f1d40cc82fb343333c651d28b54630333179d054d87e6c2d36085b044382c9ccc19ce99863996c731d330a8d047c9b4bc2f8e08270b4d8766c1536d518c34cc200416120ca50649828c43fe20bf30bf987fcc2ce6097305b98302c2e16168b0465879ac18360b0b05a58772c3d560b1b04e58e764dd8ec8990552820943f8ab09905c983624850e176d04b19671c129a0bc10fca7226616120ca5504c8324b61330a313af374266173a167d0af182c134133096519808bd54198a0b933c4b9271c1b11ef198f758ea6410020b09065287bac13d615eb0b39825cc16e6164b05a587fcd0631db19840082c24194a0c1b0b0d8246c2ce60b73047982fcc1a96094b0485a0c663fe23115045087ac4ce0e2ac506c46b46668b2764ae68cce5c45ce2f5198652836153b41d5198600ab8642f39e5198600b78642f39c519865285ffc136615b30ed98319477d20c1b050d8586c1236167304b982dcc11e61eeb040d835cc1ad6090b7b0c778666d021d9b0acdab86617760a8704939421bec33179d0549a2fa42fba1fdd05c185e0c10860add0fc98211416d208f943f485afc68b2764b46f48343c68fa090d0646836343f7e092d04bfbe06412de8819054d8566c2d361d9b0fed8201c198e17c7069d9e10445969560fc0ce43a42fc6171f75a48784c3ce21f4911f56206612ded0190ecd99e63a0330c01061d82eec2b4e08673826834246c5616710f1d82304ac2e3d570b4d828841a621e2105e687d6c416e2677055761fa618020c8305468b2043b36159b05dd82a1cfb4d8be98bce82a4d6bd20c3d0fd18218c16d2ede90b878211411f27e5d46f4826fbdbd30c452adf6b7a616d221b95254637a65ce2172d21166d7a6108ae6e8eaf4c30042f3a1fff0b7487ba4102e0bd70fc787d3c199e09cf0be7b1ba42ffacee906398211503d2488d0f6c9a25da6d181e98f1685eb410da0cad0b2782bddeed20b4ee774c7a14194a0c737374821b54dd20af6f374c2da561d1a6e985c287a3b8dd39ae906398211416d208f97d9466ba63c5a17ad3b258593b95d333b91af062ba7ce621ef6f974c2da565d308f92479a92a325d30c010b8485b443da278a90f6b7f3a6170a0916de74c7dcc720a4508ce74c79ac12d60d6b0bb5859cc12e60b73047982fcc1a16098b06658582c3ee68768dc74d691d0f51d8e9860085c254ed208f90b6887b44ae161ed6d874c23e54951d0e98b969db6b21d317ff0ae1b6d2341d30ca50bffba284b6ba9ea10ef58570c2f8a53a70bb9833147ac9f769cd908d1636ed3175104f387adc16d2a7698422823e56f618769840082c24194a76af05f885ac413620d890f4082db4198a7506e9b4cc705495193698493a8ea3c6d317ff76349a00c1a1a5b5d1807a4684bc4e1eeb04f5877ac2ce609730bb982e2c10960c1b049582c6c2b9608f90422aa5a42fca301f26e56a5a62e120a930fffa31a41906e8697d348347c9c4e166f2b338766c12ce5d0d1af39e51c11261f13053182b8cd98e08c5131f9ac742e9217250fa48d95bf4d317090bff87ffcd51641bf0ecd8336c12ce5d0d41d49eb1c2cde15c337178d7043e921749049287f94118a421ef634c7ffc177e088d2337631a62ffe1fff06868c03d23426d975234d249c3bddc4698fed830ec2d361d9b0b338281cdf95e869859d8c07c10b60d672e867c1a6d516efa90ecd8342412120cdb069d8259c605608712e868beac722defa98fed828ec2d36179b054d8589c2f7643073c1379ea63ffe4d6f065f71ea613ca4696c3d4c2e741926a4a905ae85d742b461da305d187a4c3eae0b770b2eb96a327530b9505b6879334753614711fb8852b0753179d054982a6c3f36274b0b4d8216c2c260c130bd382c9c3c7a34fb0fa9796a6faaa1ebf54d4821fc191a51bb13478766dd3530bbb2fcb6a6a62ffe170d05ac820042ffee73106b7b5a04161e172d2c889c8bc1afe1f550ae1a6aa472e20c0b05058582c2ce6097305b985f2c17560d7304e68b9c42b6227e90f9a66aa6112ac2a91738b2aa614e61e730b39825cc2d560bab04e687bc42c99c2a98f9a85f2c185616730bb9829cc1816168b05c58212c3b56080b04e69c52528620a08d254c2004194a0b9d0bffb9ca5f6520815060a828542c2a1e15064b822dc189e0c9f041f878042e029f290f3c82ebdc6521e2ecf94c32942ffe7d553f3f8337c2dbe170d2b7a87994d32de7298bb48363c109e7d5579687eca6194a17ff5614879e412f20a650fd2a38a54652178f0ad7828bdc6537e7f3ef868ca70a52e529061aaf8a5da527e7f5ce8821bbda530c010bce85ba43dd2094f0547bf8a4191ac108f294ee4a4191a5d1d3f3f614a618eaa9295c94d9e1cfaaa0d2f2d9287ebb525317ff061a85c355c52be295094820ddb4529e28d094f9cc42baeda297f14fdb4415edbe298bf3b85442c2d9e298547b5a043dedae298f67b90c39c530b2d5218638a61802179d048a83454152e0cb7054f828fc2f5e75874e14abb43b4537b571a2c879ac2ed61673047982fcc2f96) (ReplayFast.packedGroup 6 0x15c3638285c7c3c261e71048488fac10760b8904cd8b46c134e3d56e382c2004194a0c930be2abf643d02930505c985fbd1592093175a489c6c693d93058bff8790c1ada7c7b6f64822d3fa0b080105848324c2ffe1fff04b7af8142e3ee1050b1aa24142d261e432143835b4f8f61e810f90832845e160d890b0e963ec3c19890586528324c17263f3b041293a9bc20b08b5046a9e8bc2fde0d6349b06f8163c261e251335678175c0aee05863992e635c0b179d0549a3014186a7a654502a681418e6c5890fd18218cba2e172d0b877681688160ca4cd02c237c18e6722f049687e7b140b17090549ab015a40b0b450ba28237d9d31a2058fff87bfc2bfe0a5f0bbfb9ea4186ab404f602d482c1949ac05a5d3831cd0f518c05da2caffe4137db4058fff87bfc2bfe177f6bfc832fb880b08ff057fad163f00b1fff052f8357c11beb458f402c30042e120cdb069d8f873e00b0cdb069d8c093a00b0c010bd38319c2d36179b054d85eec5619bff9854987ffdaff20d53056b823dc2bfe0a8d05b492e9baff31fff50dcb6fe4148a1737062f82d7d77f3084563cc76fe63ffe8bf9066b87ddd873209fec5fcc7ffd87f20b5704bbaee642dfde3f9a89385b5b47f30ab7797470fe6194a17ff0fff823e546f21e797cfc8795c14ee0a5f0457859bdf3721d9b066d834ec9b96414b17dd7e7e618021709587ca6be42bc21de105f0835243c2e0a170f289849c16d21f5b046d8336c15b6169b04cd8766c2f360b7b0b138329c3cf60a8716db8309c860e0bb50bda82d9419ca9cf96adc8567335f3b4f905b49d21c186e1fd73093821145b6e1d9b04138259c1906cae9107c85e9c5c665de6ce7cc5e742f720cd9062c824e42b7a1e3cda7cc5c2415261f370fc48312410a616530ed7858bdf3720b690ecda166419b6430736c68f19361f30b694bbc952bc186e1fd718a585c443eb608db066d85a6c13361d9b04c38589c170e0bbb043a9facb2ef30c010b84857843bc20be10f0b8285c62961f5b046d8336c2d36099b0ecd82dec2c4e1e7b05dd97ccb46f30c010b8487ffd44f215e10ef082f841a921e5706c082105b4f209e50af283395ecf21e510bce87d6c11b60cdb056d85a6c13361d9b0bcd82c1c2c4e1ebb0f3d82eec150e0c272183876742f6a0bb5483c8215411ea0835059c82ff4fa5df6798f288236c15b6099b0bcd879ec3e4e0c270ece8c3ec142dda79e53cbfee43b360cdb0f28729e63ca21f5b066d85a6c3b3616275edcb4ee344f31fff5cdcbc1e418ee0a7704678297c2fbef9b90ecd834ec12ce08452e86919bc190625fb1af3831d5d0f21e0f0bff834357a71e879b7f3834241212496722b37c1e62e12b4590f24bbee320f3179d2c978766c150e09273b977fee617760a870493929bb3f730cc511ca7bee616d20c73042285e745f1e3c050ecd8209c12ce35e10ace8320c4d520bb50bda883e42f4e1dd905ec85a6c17fa1fbd20ae74ee6860e179d068382a1c54ca17b50fde82d537b73179d05dd82a1c124e430705da85ed43bb20a553183756e62f3a0a930bff87f0c15661efd05e17e6e62b3691b8dcdcc7ffc3dce17170b2b952bd2732d1b927d385ff5ca31d1b9b8a685ffb23730a870493a516343731fff0486a9ae4151a0a76df5cc2164bca1deb9854985ffc3f861ec55b5c9ba843ba60b42db5cc30043d8a0d1132fc938634d731fff7d5c82a343cadfab98fffa6ae4151a0a5ecd5cc2a343ffe16ff04ff8595c18ee08cf062f85f7c108abcb8d15cc76c41a5a8698c15cc77646d0a1edade5cc7ffc111a0bbf4b9caf4e43c1e0969047cb52e3697388590bff752e61906e8697834ac2e411ca16e5623490dbc1a1209090ecdaa2e62b3609bb05dd8249cbccdb0b9860085c246bce25fb1d53aeb44c3ce79470684824243b361f1324b39359c19b608c10fd8b5ce7af821748cb9cc3294152617ff0fff859e43cf2166f04579599d5e42637114558320c3b364c1704b39e51cba1a1f132d58832ccd9de5b1cde9cc32943ffeef590641823e5d0d24dcb529c99f2c3ffe1def666cab8e34a730ca50fff87994134a0ba51cb89a00de2725d0d04b3b6b64c73df139854987ffc6bce3aa70ecdb6b642cde79470f89bb8e419664b5f2d8e7b8e63ffe8838d71cc5c24194a8fd904d9856942f4a3be91e538d79c754e0c1b050d8586c3c36091b0ecd859cc12e60b730bb9823cc19b60a7b04bd87fec114e0d4b0f758312c12961f8b0485afb64d63ab8390ffc83494124a31150ba496b8411260a63341582fe370731fff068fbc0e521d2166f0b92a20e6b69608aef81cc2c243ffe08af0beca4b6414520b2506c4859bc2fa23f093af387a64c31dafd98f4885a643d718fd9a8b785c24794e35e71d538766c19b60a7b04bd87fec114e09675f6c9ac74178a83d90692824942e925ae1044987c4c47ee1f05184b60f66194a1fff068fa07652742450959d096d74beea1eeb04f5877ac2ce609730bb985c2c1716084b05e5828ac1836171b0495823ac163615cb2713b928412ca330106628c55da54181d98fffbbb64115dbed98462835948d7e791ef76cc2c24194a17ff0fffa4b6414520b250b378570db5b20d8906628259476727a3eed6cc302c14161e0b0b39825cc2ee61eeb062587e2c94bd92d98b8485e74152617ff0fe185d24dd420d110452820e42f263184e66cc5c243ffe1e6b06b5859cc16e616cb0f758346c2c16161b1cb88efa562b2166f2b338766c19b609672e868d79cf28e7ac704498347c14c66cc70457823144c7e5f30f7acc329579d217851207b2d643ffe17e50fb282b943bca4dcb2615834ec3b369369068f877bcaf5ef058e5acc7ffdf8b2e3690bfe8e7643cd60d6b0b3982dcc17e616cb0f758582c2c3639712eb2b856411ca5d0d0f338259c13361d9b0b7d833ec3ffe1def0b7c95ebc1a3e432f0b3f8784c146290a105426c566194a0c93652c85ffbc2b3ce590fad8336c2d361d9b0b138599c10cec25923c8ba1639cb30ca5064985ffc3ffe1def2bd78347c115e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7f047c821155c09e0e5840082a04196e17776612afd9618e61e2d5bb467d96115abff8f7b2df8bc1001af658fff876a56eca0b690aff6dd963ffee76505b485dfbcecb1fff5ffc878b576ca0b69052f6ed963ffeeb6505b4831dbd6cb1fff45b282da418bd8b65865287ffc16d216570bef8783d2aca9965068f836157acb1def065287ffc2d5a92650b3fa8ae43b62b5658be2a36956b499565865287ffc18ca3be90b56859fd1b4a0d1f4cb2d372c5e4a5c96d4b2c5e7415361f9b0b4d8216c2b760b2705ec877643c322d02c0b2c2a4c3ffece656b3282d4c3dfe1fad7a627399615261fff0f29a59942bfdd665ce32bb1132ccbfa650fd6b299534cab2655ffc7e9962e1e1de70f6bb119334cb170905a4b5b143bcdca658f4b85adc167e8264d932c2bfd38c9d265861ab7d1324cb93256fd2878b5aff1c2658627b57a304cbb0590fd687fdb78cb93a12284bcd1338cb1fff043bb33142efdcc6585f2984bcba19f4658f16affe368cb0c356ec0751962f3a17ad6232830f57ff1c465ef62b8b1308cb1fff6fd2830d5ff4aa8653b25829db50cb1fff78329d92c18edf0658fffb57a4ec961eff0aff8297c3fbe177f73d47fe963ffe764b0b2b77e963ffed7a50bf382a5c18ae165706abb7d14132dd7a585ac87ffd774a15d7065b87edd5d8a0c76ddd2c5e7415261fff6af4b5495274a0c3d0f298254dbe8a15fec9d2c30043ffe89256ed285d0414ee0d776fa2776963ffecda50fef858fdbd89cda5c592ac6931b4b0c1b2a838b43b6b4b0b0906528324c2ffe0a3127cf87fc4158a0cc505f982e4c2ce609e304e18302c2e3642aed8d2c32943ffe0c830422affe5464a17ad0b568297c2cfe08f94352876a4134a39710bd48302c2ce61eeb5c92859bc3ffea0a4c352c7ffd954a166f5790bf6643b36776f525272a96194a1fff63929372d394a5d0d04b38766c3bde6a8b068f876c42f8aef24ce52c7ffd714a0d1f2e4b906fc3b360cdb7c5287f94f95ea4a585df85ffc1a1aa844fc52db17d7db1b8a58652876c42f8aef2548528329412ca4f9f0b65830c4954d90a58fffb4095414b08af0bff87ffc5156314b05df8570ca74def2586528324c14624f9f0ff882b1417e61673060d85c6d4849c7258fff878ec1a76169b0ecd856ec124e2a65374d87763164b0a930fff85d4d758a1efec992c7ffdc58a177ed192c7ffd7ff29c450bd68783b7a4b5ce9057d85bec2d36099b0bd38789c3cce62bada92ec16568b1d5258fff832fc15be16bf045f826dc137eba24dc92ff6643b361fff3bb796d74177dc9258babb3f13124b1fff043b82f7c2efe08ff057fa0494cf76e2c4c092c32942ffe764b056f85afc2b3e08bf0b278265d744a16790f3c87ebc1a5e0b6923e3ac894191a7b24dd12ee165644a090d064685cfd2742450947627c89610da160ed912c78b5444a165f3b258267b444b0ca50bffb10942cf21e79561299eec2b3e8c24d612d9eec15bdcc25b3dd87adb184b0c7305b499eecba3a1faf2f6d834bb484bb4b905c971096cf761eb7055f8265c4c320b696412832b43e7dc82586528333418e6607b2bc174096194a0c930fe885b143fe20bf30b398592c11960c1b067c91b1c6ec1cfc5860085c243ffe094106a0833842bc21de106a48279c3e2e1e5705ab8335c15aed3c50f16acf14186a764ad9e2c5eb41b2dd3c5c1e2859e416d2a3c58639821149dd183c58bffbb714121a0b0d45fc8365bdb8bf5c546e285e5b9b8bbff906cb63716191abbf8fae2c31d5274245094762830d4f4ca0c7305b485cb43bce0c45047c93ba3d38b17090549b9665bf3189c58f4b85adc3d3e0bdf48e2c2cfdbf31e1c5cf6287a5c2d6e163f059f82b7dbd8b17ad582c67b171d8a1fb75762c79dd9d8bdf450f5b63b162e1284c54062a5b13ad8b1fad5ffc65b161526aac505a985d4c2eae16bf5d62c5eb416d20845047cb5e13558b1709596282d25be8a0d96d962e8b1415fe08bf7162c5eb568b1a2c5c602878b42f5a0cad130c87cfc72e2a4c54422aa113998b160f0fd6ad163e98bf8055ffc8343c1ad208452e9769316194a1785782261316194a17a506328799477d20c1b050d859cc12e60bf30f8585cac1756081b0b84a7d15018b094906bbafd16136edf458bd6affe33e8b08010584aed141b2ecb450f16832b44c324fcb0f9f9f934aa0e5a033f8187a03768b17090bd6b2d14169217575ffc72d17f00ac405628c7cd16194a1fff0f7f857fc3cae0c77053b8333c14be1fdf0bbfab11413660c650f328efa418360a1b0b39825cc17e61f0b0b9582eac1036aa454d22830d5d28b0801058485c243ffeb4050f1685ab49f96167f3f269541c108a08f906418347c837e6a8b0ecd8336c1a764dcb5f6c87f94124a17490fa4836243d621ff10b609680c3d019a458fffb43a4197daa458fff8783c188a09694e22832fcedb61e2d5122c23e44bf63ca774349366caede1fe4ce22c30d5d88b0c6d5ffc6b1163ffee7a9061aa51143c1e0c6d51026511672e21fff5102878b42d5a167f065287ffccf96f0455422d6d74d48e465cc422d81ec1949f04592079716c5feeda08c822c5e741526a2054f0285f742f06084305a985d4c15ba15dd0fc98294d2f0a16bf6bc2c31cd0fd197858652830d4f4ca0c734ec2bb0141a1e0d8d0496825fd170a09850bf762e162e12171f0f09879c447d6090905c4820ec5a36099b0b898269c19c59d85d1428e5c45ce20b2d04bf96d75234247f70f75827ac3bd6167304b985dcc1716084b0b2582d2c125615cb5f42825bdc30a171f507485fbbc30b1e130f1287e642f7236e50fbd6fa1616120ca50bff8570c9c4e171f37178784c1b121f4963428298d3f7217eee342c30042e127ba70b8985d242f4e0b71048e85a6c11760b0705a39d8bc2c5a09810fea68a162e1217ff0687ba284b6ba61d12fbaa468567420d8d0f75827ac2bd61deb0b39825cc16e61773044a824b43be6170b0b458212c17960a2b053582bac2e360b4b0495823ac16360d8b0ae5825fdfa0a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39711738abad418e6b5e90f16832b5ea32d9210aefb7ad7486216a5775ac2c350d69aeb58639b5ad42e5a08011c7882c23ad6b0ca50f4285a94170a0d85465a61ad610020b09515a8853de96a0c310fe8856643d020d890b6a87cd43b42178d12ac68ad6100209f10ad88c1643d020c190f4a830843e6a0acd3506632d62e5af8b4fa5ac20041612214f061887f443d020d8905488b7a3f16bb5e9047c832b5ce6209ef785a9dd1c798609aef85ac20041612214f061887f44b57da0b5840082c2415021f51046882b44196eab551a2c831cc3cd6096b06b5859cc12e60b73042282fcc2d560bab0b0daf4d56bd20c930f16832b4429e0bb70f1a824d4189a09cd0f668593412660ad310606f4d62dae4e6306b48bb3d0f51ad35c69a832dd9d898d35da9ab119415bdb535c06a85ff5a8ca0cdf5c2c878b44c320af1042282d6416d20ca55f1a831943cca3be9065687cfd36e255070b77828c5b6318135840083284c849be358639832b42b5a1f3f4422b48d43c3e1db10652a28d4134a0ba51cb88302c1416167304b98352c1996d09930c7ac2642ddd8a35865285bbd6acaa2b8e91ac7fe539aa9bd50b77828c5506a08f935458766c19b60d3b055d829ec3ef61dfb050385a9c12ce1fe50462a3f54194a17ff79a087ebc2b860a25441a6a0d79b32532d46ea620d62e120c936d8cbbc64172608d36fea82d442f921dc554b2ba013bfab17ff04868323415461e430b9f63f56194a09650b6587b2c9d36167304b9b6c642c961e6b0b8d82d2d91a99bd5865282694174a397106058282c2c16090b0b39825cc16e608f306a587c6c12960d6b048d8c4542ddecdd58518a23531bab0801058483294173a0c930518a9b54154a09a512879be1c17e617f30b39825cc1816164b0ed582c2c169631153af3979fc17f2618f04b1831f414fa0b930b1282ccc1b1215cd0b66856c4171a1e810ee0827234dab0ca5756a93a6c72b209650462906fc3fc9ead5865282e9472e20c0b05058582c1216167304b982dcc11e60d4b0f8d8252c1236c8d4ce6ac5c2415260d650bb287894124a0d2535458766c1a761f3b053d825ec12ce1749041c87d4c2bdaf0d5069772356622a88d5a37482fe3e1ab0c0154b2b3b441a2208c113c282965057180d5d5aa8337c2f5a9d98efaac337c18e6b5e90f16832b410da09df0bfb85ffc16d287550b6f85c345bf9875586528323491aa44a2edaac5ffc2dbe170d2d066ad5726aa0c010b848790416921fe7649264d5618021709065285ffc3ffeba9504d9856cc3b660c650f328efa418360a1b0b0d8246c2ce6097305b9823cc17e61eeb0f8585cac1756081b06b9835ac1216e6550ba085d4412921ee70eeb829dc1aee08f705b4b39543c5a17ad33ddb54939cabf6556bfc826dbecab67bb047c821142e5a92e8f32af1e54186add8133dd878b570aa0b69592a82a4c16a6175306ab879dd8a31b255c92aa37949f4d92558549af155d8aa095306a985ddd8a31bc55865b87a7c17bef618f62ae3154166e1fb75bb4631562e120a93522abd86414da166d7e8a691562e120a9305a285d159d31b8558fff87bfc2bfe1657063b8297c3fbe177f6bca87d9415ca09e50ef29372c12d24c2b0f1d834ec3c1e169b0ecd82cb42f4e09272bd8859fbaf2b1fff4d228783c188aa244e3cac5ffc3ffef9950f7f857fc2cae0c7704678297c3fbe177f065fa8c9415e2bff90f1685ab416b2167f0422a369411f20c83068fabd95d28a41bf35458766c19b60d3b7c5287f94f95e794cfccac2da5932a084f0ba785b3d532bd265052772657832a1717054b8315c1aae08d704cb85eb4e70dc1958bcea7a543fba1e775da285afb3d2bf695674a85eb5aa49ce95e5a282cfd6a49f695859b832dc3f6e17770f5b85eb5ad8a9f6571fc96e1b752b08010fffb725419021751059b832dc3f6e0c770f3b85dddf92a1eb7614ac2a342f5abbf8fe4ac30d57eca67baee4ac30042e121fff644a85d043c9209490eeb829dc1aee08f705b4afd14186a764b0f16831cc2e5a1ed70622b63a3912b179d054987ffdf62a1fdd05a985d4c1aae16cf0f7f82da59fca0c353b25878b4108a172d5b8a823e468f9b7158486832343f7e780949d09142411f29044fd8ac5c2415261fff6a8a829b42cda174f05ef85dfc15fe0b695a8a830d4ec961e2d0639bf4563d3a17c7041385a6c3b36162705dd8219c108a5d96da8ae4c94117dd5158fffba855502a1e85548a82e3c119e1dcf5a328293c16d2e114d48aed85416d2c1150b8b8235cf6e60997708ac31cc2f5ab2e8e08afd855aa4af0650f16a27142e120a936902831cc974ea768fb0ac30d5a8c9b6158fff857fc14be1fdf73d4830d4194a1fff5ffc831b4cf961e0ef50ac7ffc121a4fa747f287a15702abc150aff8297c3fbee7a90446af194177dbc1585b482a34191ac4157832878b5138ad415046fba713a82b0c73520a831fdcdd1a415847ca7813882b173f49d091425c389b8158fff8233d68ca0a8d05276a057e02a0b8f0b67a4f93e02b90150f4f858fd27c99015854987ffd1fca84650ba987bfc16d2cfe5047c821142e5a347ce7f2e2c942d7d8fe5e0f2ba795cfca17690bf3b0993cfcb1709054987ffd27ca0b450ba282e3c2d3e1e9f052f8237d08ca0b690639878b4b63993e58fffb2b9416d2dde5040a8213c167e91e4eef2fd7943b9e093f4232878b4974d8de5b61185ffbebcb0b9d5cf287d7418e6b5e90f16821b42f5a71230bfb6e797a4caf2d15912b7e63d3cb08010fff8320415020b37063b85ddd23cb84650639a87963c5ab5e8e0f2c20043ffe090d27d3bdb94190215d7059b831dc151ae0e4fb72f5b942ed2c264eb72c7ffd35ca0b8f0b4f87a7c14be08df4232878b5d3899ae5d57282da545c9aae58fffb2b962bfe08cf0bef87f7dcf528465061abd19345cb080105ce82a34191af2d17472a1194102a0c15050a858543c2a093f066f85cd418e617cb047c82114ff3616732d068d4242fede8e58f16a2394127edf98c472e2715bf32) (ReplayFast.packedGroup 6 0xd395f5c85b63745b0c010b0c858e49c31ea2d8b84878ec16f6174917218344415b2bae0c916c7ffd045a177f05b4bb813045b1fff5ce6b50b42bfe1e57053b8297c3fbe166f5a02830d5de41d42d860085c255f9a17410f68827443c9208f7061bb9634186a0c73781685cb4df35f02d8bfe8d1657a4a1e6b06b585dac126e167305b9823cc17e6160b0fb9b2a335f9b0c010b84b1f341a8215e10ef082b5c16d20c73277471f37b79a1e9f059faef3618e6e6e8ede6c5c2415260c7359e682d142e8a08df4c2c6cf362f3a0a9305b4ab7a42dba0c5305b787abc760667a70bd387e9c10ced0050b4d8266c3b360a9b0653879ec3e4e0cdb3d53b7ae4c675b9cd8fff82d5c12ee095f051f877fc2dfe1e6f334bbbc84157d91cd85ce8324c3ffe80cd5b66a3b34150616830f418360c16ae097779a663b3756aa17fd6b666db3611fed08ceb66c30042e121fff756685d042c921e49053b835dc11ee958cf566c7ffde59a1eff0639bfd33e59b0a930bff87ffdfe9a09b305f2831cc3f660bb30aff8795c14be1fdf0fa98599c12ce169b0ecd856ec2b3609275a02830d468b20c030b01879ac12d60d6b0b39825cc16e6e7310b658312c2c16178b0b378e5c48fcd80cd8f67b57a3fe9b0c010b8487ffdcc9a090d63a685d042c921e4904a4829dc12ee0d77047bb56338e9b0b9d064987ffd5c9ad08d61a685a0c3d060d8305abbcd3612be0a3f0eff8217414ba96f50b7f70d362e1217ff0fffaad542ffa17237aa6835243cae0ad75dfc7d5362ffe1fff4f26857fc14be1fdf6146830d468b20c030b0182cd43cd6096b06b585dac2ce6097305b9823cc17e616cb06258582c2f161f731cb8a9a333c9bbe0d11a2a02335c9b179d054985ffc3fba0b530bab82c359fc9e64d8bce82a4c3ffe904d0fee82a0c16a617530bab835dc3dfeab550bfea0935a49b39710b0582dcc1ad6345967f260937164a16bf1a2c879ac1ad6176b0b3982dcc11e60bf30be58582c3ee62e716c2683294191a1fbf2905b88a3b09b0b69047c9c1643e26ec056714825fc3c26ca8d0b8f641362f3a0a930fffb42357b1a0c3d06a982b5c11ee1dff0aff8ec0d56aa17a70b4d878ec6382e38d43c6b1e36186abff8c3c6c26fc68b21e6b0bb5859cc11e60bf30be587dcccf4e2e71063fb6815c451e38d9cb88582c16e60d6b1a2ca02337b1b0c010b8487ffd4b1a17410b248792414ee09776ac6ead552b1bff0d72c6effe4136da58d8bff87ffdf91a16ff0f2b8297c3fbeab550bfeb0a34186a345906018580c3cd6096b06b585dac2ce6097305b9823cc17e616cb06258582c2f16161b0fb98e5c477d22e715346c7ffc11f2e7310b379df2d9c52167f45468347d951b172d668c62a36ed761e130f8985e9c18ce169b0bcd95f9b851b1fff5ffc832fbf91b0c010b84af8341a820d4905abb3f159b8a0ca51a2c879ac1ad6176b5dfc859cc16e608f3064682fcc2f96160b0fb985e5c72e22e717e74b88a3a11b1fff052b821dc2efe0aff5f0660237a8ca09beff86c32942ffe0c35060187ff42c0634590f35825ac1ad60b6b0bb5831cc108a167304b982dcc2ee608f3067982fcc191617cb0b5582bcc3e161e8b05d58582c15561f7360868b9c472e2f50d0f16832b59a32d9216f5a85edbea1b950d048682da57219950d85b4ae434e45e0c8d0bdba10c43b6db90d865291c2c10020b09671487a342f6e7dcf0ece825b42e5a59433297967b3821b1ed706b4821b5b1d1be0d8b8482a4d681a0a6d0b368315c3f6e174f0eef82f7c3efe0cff55aaad45468b21e6b06b585dac18e608450b3982dcc11e60bf30b0587dcd581a160f06b4821b43d3a17c7041385a6c3b36162774d46b0365ce239710b96b64842bddb40df2068213d281bb46554ca79036173a0c937dfa82d742b461da305d187a4c3eae0b770faf834fc2cba87f50f5f831cd7fea0b0f06b4821b4188ab8e8dffac2114194a0b69047cb96a43c5a0cad33dd835fdcfea4ebb236179fd65ce21e35049ab2aa30feb17ad61cc7efd610020b0978fa822042dc21ee104f085c5c152e09570480aad5587eac29504cb70fd6194a17ff061a87ff468b2160304b5831cc12e608450f458312c2e560b697374823e4195abe290fcbaa7d43c462d5518f882ae353eb17ff0ae187d541419f1f585ce8324d3eea095d0b4187a0c1b06167704af828fc10ba0a5d4b7a8243c1ad20c73043683114f38eac28cb7af1bd4157e17ad43cc71bd62ffe0c35063982c342ffe0b595af4b7dd43c5a0cad0f3fb93d45ce2dcf5055187bac8cba16730b458212cf0b5dcf586528569418ca1e65339e8943c17e61673199c87a54b8cde4f58652829cc3ce60d730b39825cc16e60bf30f7587a2c1896160b1a6c9e16c72e215a53f26832e5deca1db10ff8828c417dddf75faccab8a33eeb17090549bd5d4168a1745059b85a7c3d3eab550bfeab5d5daea34590f35835ac2ed608450639859cc16e608f305f98582c3ee63971173882da59d3208f90f1687f95ea3241bf050f7b5d7c58a159ed6bac2fdc1ad20c733b717d5d62ffead35061aa82d528eaf47555aa8d1642c061ffd0f35825ac1ad6176b0422859cc12e60b73047985f2c3dd61e8b062585cac3e36178b0b158586c3ee63be97b3aad1d43fedf675863988d1543caa2755af4823e4195a086d73988283c3dee1f55040085ffc3e6a08950f4a9299c3d0215c30f488283344eb0b695af4823e4195a086d73988283c3dee377d0646ba744181df4758bfbad1d618e6086d5af4651d610020ca505ceb8ed4102a0c15050a858543c2adf550bfe831cc108acfb573da82cd416d208f957da85b7db6aa1e651cb8999d418162701226a6bed6191a6842e7dac78b41a6a0b2d51fc8277d8f52722ef3daed7a4195a09df058485ffc161a1f350be587f2c2ce609730605876ac9c6a1eab3fc19f8d3c76b0ca50bffaad5468b21603060187ff43cd6096b06b585dac2ce6097305b9823cc19e60bf3064585f2c2d560af30f8587a2c18960bab0b0585e2c3ee6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca50fffbd374102a0a970fef828fc2c7e0d3f059faf8343f4a17ad056f9db6c68b2086d065687fdd364215defa6ec3294173a17ff0fffa8fb561ba0b5d04d187d7c13febe0d0b3c879e412f20d6f528e85eb43d7db0dd8fffbcc742dfe15ff0b2b8297c2fbe1fff05aca3674197e08452a4687ffc2d5a0c8305d6831b42cfe1e0f065285ffc3ffebd9d4dce87ce43cf2ab5561ae826cd98ca0d1f4790877bc2f8a1db14fccbbc9386bb0ca50fffa2174cf960ca50fffae974134a0ba51cb885ea4f3220c0b05058582c1216167304b982dcc11e60d4b0b758346c19961f1b04a58246c98be1d9b066d834edf4babe5d188ab37543bddbe5d8b8482e7419261fff0ed8b9e65a1328a5d30c782e4c1a7a08d32ab289a6c995e0bbefd2ec359496bdba5de392aa974118a4b9f7c526a9763ffebd65762e62976161217ff04e18278c2e660c1d06c48282c2c16097305b98332c12962aeef62ec5c243ffe0d1f3545906fc3b361fe5066d87cec14f6097b045382494f95e08390ba4822bde1aa0d11187d6217610020ca50bff87ffc2b4a17a506328799536e23be90b118306c1436161b46d2859cc12e60b7306a58312c1ae6094b409a8c4543d0267070b60857e43bdd9b9d8fff859bcacce1d9b066d834ec140e09672e86822bc982e5b4b0b929b3bc3fc9bd9d865285ffc3ffe1da973b2abc8448ad8d9d865285ffc3ffe0c350422823e5ce62166f0f3caad5418061ffd1a2c879ac12d60d6b0bb5859cc12e60b730479833cc17e60c8b0be585aac15e61f0b0f458312c1756160b0bc587dcc3ffea69d0b3f87ab52539a69d865285ffc2fb2b29d1cb8b34645ce2cd993c2db64842d4a1e23435a6ca763ffec29d0f0764a763c1e39711738ae483853b0ca50bff87ffdce62166f0f3caad5418061ffd2146879ac12d60d6b04b4859cc12e60b730be587bac1a361e8b062585cac3e36178b0b158586c77d21fff04578a2ac2fb21fff6d8e82435ce3a1def06528324c850e0b931b84828946d8a2e295a5c82e63ce3b1fff253382efc2e220a510648aa7d3b63b1fff24e882efc468a089574e89719be63b0ca50bffb74742d3e093f5f06859e43cf20baf71f6878bbba3b0ca50bffb14742e2e08d75f06859e43cf209790b0b9f7454a3b0c356f5071476194ad11d04af8237d7c1a0a650fd2821b417eeb11d0bd68567b623b80a1047774476194a17ff0436ae074186a0c730656ad8742e1e090f5f06abeb42cf21e790422a2ba36c3b0ca505ce8324c2ffe0b590422bc8742d061e8306c1877fc10ba0a5d6fba879e52de9f21d865285ffd583a9c1d71daa04942cf21e791a2cb9cc536420c6ece0ec2dfd3642ad18d60ec32942f3a0a930fd2821957c1aab550fd18218c18c60b7f116c9fc5b703be81d5f0685eb4137de81d865285ffc2cf21e790bd6acfb3603b3a2528cb90c1c1802179d4bf69052c2c321e1978029447411821e3d0ecd82f541a0e0a8705aa856d32fdb0c010bce9052de00a1d9b05dd87c1c150e09d9062c821643c7a08c10b2a8bb5367db09bf0fd7834bdc7db0b693f6d68fb62f3a0a930fff82a0c17061783042185d4c1aae0c3f05ff87bfc10da0ca50bff8343d13da16790f3c825bc155ecfe5061a9d92c2ffa08457cb6627b6194a17ff55aab4bb55f5a0c030ffe8d165a49a1e6b04b5835ac2ed60cad0b39825cc16e608f304bf833cc17e60c8b0be585aac15e61f0b0f4582eac2c161f734d90b2bb79a322e710b5282e15dd69d2ed8bd685afb25db179d054987ffde35aa16d0fee820f415060b830bc18210c16a617530bab835dc187e0bff0f7faf2b41a1e0d696c76a05942d7dd8ed840082c24194a0c930bffabeb4108a0c73047c8d1f4121a0c8d0fdfb65b556aac519745085ff43ffa34590f35825ac1ad60b6b0bb5859cc12e60b730bb9823cc2d561eeb0f458312c3e36160b0bc582aac3ee6c56d0ae182a8c2fb21e4305c9828946d8a16b91714826443d020b9906c4833042c62b4b90f46825fd275231972710715b612de0aaf7cb6dd8643b366c16ecb6c32942ffe1e7904b782abcec321d9b0acd82eecd82e852d6096685b63ffeb66d0fa78777c2efe0cff6846af2b42cf2160f05b487e15dc09b66df336b59b6189e0bcf4066799b6180217090fffa09b42e8216490f2482adc14ee1f77047baf2b43dae0d6972c68211418e6c10d0b3ca4ba304db1fff47d6827fc2bfe1e57052f85f7c3fbebcad0f07825a4188a08f97434b21b411ca16e5623490dbc1a1209090ecd8d9ad5171c86d860085c24754e35e712fd8766c1a120909066d92ffddf5a08a90fd8baf049dd1efadeb9c85c235f5b0ca56e5685ffb1f5b0c010b8482da5f75a0d410af08778415ae08f951e27eeb616b208f955d687a7c1a7e91c4d5d6c32942ffec78d6ed685a7c3c7e093f5f06879e4175e1e2f04229befd6bd1ddad8b8482a4da40a08450bce82a4d8b5a09a30fd18218cba2ee6ad0b87716b6194a17ff5f06879e414ca1fa544d6835bdde421ebec4d6c31cd4651f1ad8400832942ffe1fff0440833843dce17e70b8b82a5c18ae165706ab8235d7c1a16790f3c8585d8f1ab9d104cb79ab6194a17ff0fffaf2b4102a1697055b8313c2d3e1ddf0bef830fc127ef1f50b3c879e4175e1e2f05b482114df7eade8de56c2115d959dcad84bc8580d56a9ecad865285ffc3ffe91cd0b3c879e412f298ad040b82f5c3f1e1f4f06678273c2f9ebbcccc56c5e7415261fff491687f7415060b830bc18210c16a617530bab835dc3dfe096f05579d86416d21d9b0acd82eecd82e17fd7e9685afc151a36751e3287d6c11b6169b04cd878ec16f61e7b4996823942dca17b9056c824e3265b852d1406821e43d8a30811c187f4b62e120c3537cd82cb418e6097f4296ad8b5825a169b1b3a85674501a1e3b048e9c3530a5b170906b282c94e596ea2d0b4d87d6c2cf6b6b9049c85d2415b2093b17218266c2ef5c12d8b84ad8b42d361e3b05bd821e42f720c510fc882b64e1aabae0db16c30043eb6167b040387f95745a) (ReplayFast.packedGroup 3 0xb695af4823e43c5a0cad043685e7c3bee2e710fb7828c4429e1db13ba38fc242b5e6edb05176a0f6cd7eb5e8e41ec30d42f5a08452f176c0f725da1e2d501e85f9dacd9a03d860085c24194a17ff0fffa57743c820ce105a485a5c3cae0b570bab8335d9f8a17ad06cbabeb418061ffd1a2c879ac12d60d6b0bb5821b4195a167304b982dcc11e61de7042b833cc17e60c8b0be585aac15e61f0b0f4582eac2c161f734d908e5c595d995dd860085c243ffeeedd0ba08792412921ee7055b829dc12ee0d770fbb823dc2f5a09b70436832b43dae17b73b2583295fe1a34590fd2a6c83ddbb0ca50fffbab7418ae1ddf0bbf87dfc11fe0cff6846829943f4a15ef4d6e85eb4117d9addc050bc893d5bb)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e770bbbaf8342cf21e7904bc820dc2faea51d05b487add7ff20a8d04d6822b56039893d858483294192617ff0fffac0f4148a1e4506a282c5c3e2e17370bc78327c153e085f062f8597c3cbe0b5f0bafb20f4133e0c73751e859e43cf215af317f828bbd47b17ff541e87ff42c0634590422879ac12d6176b0b39825cc11e60bf30f458312c3ee6) (ReplayFast.packedGroup 1 0x3ffeb33d0bb48363c109e174f046785b3d2819b33d840082c24194a17ff0fffa24f4150217510f448279c2bae0b37065b87edc18ee))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124)) (b8 : f 8 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b60 : f 60 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 79, 85, 90, 120, 136, 145, 169, 180, 193, 206, 249] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 120 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 249).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h44, h79, h85, h90, h120, h136, h145, h169, h180, h193, h206, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R0.H2 := by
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
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b60 b68 b72 b84 b90 b96 b103 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
