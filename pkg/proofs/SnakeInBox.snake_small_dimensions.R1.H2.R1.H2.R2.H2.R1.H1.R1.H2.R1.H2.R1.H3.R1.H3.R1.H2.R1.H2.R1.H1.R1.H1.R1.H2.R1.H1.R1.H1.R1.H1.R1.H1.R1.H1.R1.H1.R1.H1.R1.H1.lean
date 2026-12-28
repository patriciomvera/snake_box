import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,true,true),(41,false,true),(48,true,true),(31,false,true),(7,false,true),(31,true,true),(26,true,true),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,true,false),(41,false,true),(48,true,true),(31,false,true),(7,false,true),(31,true,true),(26,true,true),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963))) (.fork (leaf 37935634227203) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022322917507))) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42334217674757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))))) (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 114908697059465)) (.fork (leaf 114908697043081) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46732801187861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327047) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 13745439023113) (.fork (leaf 18143619768329) (leaf 18143619751945))))) (.fork (.fork (.fork (leaf 48930482233353) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10671579283) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236557)))))) (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454287))) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 87046200935750735069642768) (leaf 123708011454623))) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 55528894275589))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125905692565637) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628003266567))) (.fork (leaf 56628540137479) (.fork (leaf 127005338427527) (leaf 127005875298439)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 22542605918217)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 24741897609229) (leaf 59927477723179)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277))) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 1433647)) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 131403384971407) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 106114751783057) (leaf 106114751766673))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773)))) (.fork (.fork (leaf 64324987412517) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 34638307581975))) (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001260109979) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566992417901034094726)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 40136939708425)) (.fork (leaf 48933703852103) (.fork (leaf 48933703852101) (leaf 48933166948361)))) (.fork (.fork (leaf 48933703852041) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 128106595131529) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 1679437) (leaf 59928551710789))) (.fork (leaf 51132458688525) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))))) (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724033677) (leaf 121509793800333)))) (.fork (.fork (leaf 130305886822541) (.fork (leaf 61028197556295) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 62127843434573))) (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 62127843418129)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51133264076869) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 121510330785941) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232775721031))) (.fork (leaf 65427317923927) (.fork (leaf 52232775720983) (leaf 48934106488855)))) (.fork (.fork (leaf 65426915254295) (.fork (leaf 103367511432038939215151174) (leaf 103367511405016791359471638))) (.fork (leaf 122609976631495) (.fork (leaf 122609976533143) (leaf 135804653068439)))))) (.fork (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 66526426882073))) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 119311441666201)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 119311307448473))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 1826911) (leaf 69825364418639)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212113) (.fork (leaf 141302345490653) (leaf 141302345474257)))) (.fork (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227497))) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 147498100659037338362216616) (.fork (leaf 147498100659037338227769512) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463)))) (.fork (.fork (leaf 149311710749391465442230478) (.fork (leaf 1974385) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 136905641074869) (leaf 139104664461525)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975031351))))) (.fork (.fork (.fork (leaf 140204444672231) (.fork (leaf 136905775440087) (leaf 140204310323415))) (.fork (leaf 135805189939383) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393817) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8255332459))) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 17114816755)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 68727731888189)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4210975))) (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4243797) (leaf 4211031))) (.fork (leaf 4276567) (.fork (leaf 4227417) (leaf 4276569))))) (.fork (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4227441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4424121) (leaf 4473273)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4489681))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))))) (.fork (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4456943) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))))) (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 14362001443) (leaf 14362632278))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 11543207980)) (.fork (leaf 11543273516) (.fork (leaf 109962706092076) (leaf 117659287601196)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 12080078900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 109963242962996) (.fork (leaf 117659824472116) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 123159664394326))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (leaf 15034179680)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763)))))) (.fork (.fork (.fork (.fork (leaf 1925235) (leaf 97)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939949187)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 81922811273347) (leaf 39033669476355))) (.fork (leaf 78624276406403) (.fork (leaf 91818818592899) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 118482109776551452418818180) (.fork (leaf 42333143932933) (leaf 112709673787525))) (.fork (leaf 43432789811215) (.fork (leaf 96217938911367) (leaf 45631544647683)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 117110136283269) (leaf 17044108140551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 48929945346069) (.fork (leaf 48929945346057) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1812094987) (leaf 10671579275))) (.fork (leaf 18143888236565) (.fork (leaf 15944730714125) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 34636696870935) (.fork (leaf 1318945) (leaf 35736342700049))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 125906229502117)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))) (.fork (leaf 127005875364007) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 59927477723173)) (.fork (leaf 103915460010125) (.fork (leaf 129363770408741611181998220) (leaf 61026049810471)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 106114751783085) (leaf 33538661834789))) (.fork (leaf 29140480991253) (.fork (leaf 33538661720085) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 34638307680295) (.fork (leaf 30239992635415) (leaf 65424633258023))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 35737953542185) (leaf 67623924949019)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 12953575585) (leaf 12953559201))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 117111747289221)) (.fork (leaf 47834058006599) (.fork (leaf 56630687899719) (leaf 137221566992417901101244610)))) (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 48933166964805) (leaf 48933166964745))) (.fork (leaf 57729796874249) (.fork (leaf 128107132035209) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 59929625468997)) (.fork (leaf 59928551661581) (.fork (leaf 139035177109791426989342916) (leaf 62127843385361)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 102158438020455122562727954))) (.fork (leaf 64327403610133) (.fork (leaf 134705007206611) (leaf 134705007206597)))))) (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511432038389123694614) (leaf 122609976631447)))) (.fork (.fork (leaf 135804653068487) (.fork (leaf 142057860602721072089546950) (leaf 48934106603593))) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 103972048137830297584173128) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776))) (.fork (leaf 103972048137830297449857048) (.fork (leaf 136904298930391) (leaf 136904298930389)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (leaf 138003407855771) (.fork (leaf 51132995575837) (leaf 143871470702081848601313436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 144474900589715786290544798) (leaf 6644326435)) (.fork (leaf 16309379299) (.fork (leaf 64328477483107) (leaf 131407277777123)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 127008828350631) (leaf 62129454243913))) (.fork (leaf 62129454227529) (.fork (leaf 147497805479605312215908520) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 139104127393965))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 149311194236051052899713198) (leaf 149311710749391465442033838)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 62129856913457) (leaf 70926084186217))) (.fork (leaf 67627683438675) (.fork (leaf 68727329300565) (leaf 68727329300533)))))) (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582258228) (.fork (leaf 112434528969722038816768052) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 69826975162455))) (.fork (leaf 69826975162423) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))))) (.fork (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 152333840858011647692439736) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403))) (.fork (leaf 17114816747) (.fork (leaf 16846315739) (leaf 16846250171)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067180221)) (.fork (leaf 69827243532351) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4309251) (leaf 4243725))) (.fork (leaf 4292881) (.fork (leaf 4260119) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4260127) (leaf 4342047)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4243763) (leaf 4325683))) (.fork (leaf 4276533) (.fork (leaf 4260169) (leaf 4260183)))))) (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4260191)) (.fork (leaf 4227429) (.fork (leaf 4260215) (leaf 4227453)))) (.fork (.fork (leaf 4292991) (.fork (leaf 4358527) (leaf 4505987))) (.fork (leaf 4473221) (.fork (leaf 4424073) (leaf 4489613))))) (.fork (.fork (.fork (leaf 4489615) (.fork (leaf 4424085) (leaf 4473239))) (.fork (leaf 4522395) (.fork (leaf 4489629) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4456871) (leaf 4506027))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424133) (.fork (leaf 4440525) (leaf 4522451)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4456935) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4489711) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 4522489) (leaf 4522491))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 483347)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 94568200896536))) (.fork (leaf 98966247473176) (.fork (leaf 136349643374616) (leaf 16643981347)))))) (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 95669054717996)) (.fork (leaf 12550766636) (.fork (leaf 13087637548) (leaf 14698250284)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 13087653934) (leaf 136351119769646))) (.fork (leaf 13087703092) (.fork (leaf 136351522422836) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 136352864600136) (.fork (leaf 14698594390) (leaf 136353804124246)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1158015a1f2d07960396c3658165a032d0e960696e052c092d0096878b038b6062c1a2d05160116f0e160616810b41058005b0fe607e681f343798179b80f3077341b9a05cc19cd8273007343d981d9be06cc1acd056680b3073360ccc04cd0466803307d3707a603a686d341698069b0ea606a68153025378053079341c9a064c1a4d829300934389a0c4c044dc1098009a1f8d07c603c6c3718171a038c1d8df836301634331a098c018d87a303a340d1a1a8c0a8dc0518391a0c8d02460446c01183e1a0f0c070de1b0c0b0d0186874303436050c090d008687830383703060d06828340418381b06060206820300037c3fe81fea07f50dfa05fac07e83bea0df502fa0cfae09f401f50f7a83bd01bd61af40af5017a0e7af067a027a823d401e83eeb07ba03ba86dd02dd701ba0eba835d40ae832eb04ba00ba879d039d7f033a0d3a829d404e838eb063a023a821d400e83f6b83ed01ed4376a0bb403b5876d036d40b68336bc1368036a1eb5075a035ac3568156a02b50e5a065ae04b408b5005a87cd03cd607341b35059a019af874d034d40a6a09340135878d038d40c6a1a340a35c0468386a0c35021a041ac00683faa0fd407d5e1bd40bd501ea87750375605d419d504ea00eae1ed40ed5036a86b502b5602d41cd5066a026afc11a801aa1f5507aa03aac36a816aa03550eaa06aae0554195504aa8055079560e5406550d2a052af012a0e2a8315408a810ab002a0fca83e540f28372b82e500e543b2a0d94059586650265403283d2be0e9406950d4a82a500a561c940c95024a8225002570f8a078a81c543628162b018a0e8a8345014578245004543c2a0e1406158685028540428382b830501054102a00141fe583f901f9437c817cbfc07c83bca0de502f20cf2c13c803ca1ee507720372e1ae40ae5017287390339604e408e500720fb2f07b203b286d9416c806cb0eb206b28159432c812cb8059079941cca06641a6582990099438c818cbe04640865003287e903e9607a41ba505d280e90769706d202d2866941348034b0f52075281a906a9782a900a94394a0ca404a58229002943e4a0f240725c3648164a03250e920692c0a48124a01241e25f838901894344a0a240225870903094084a08240025c3f881f8a07c50de205e2c07883b8a0dc405c5e19c409c500e287b103b1606c41ac5056280b107317066202628231401883e8b07a203a286d102d17c06883a8a0d4502a204a2c02883c8a0e4503220d22e0a4402450e22831101116084400450fc207c2f03c20dc282e1407083b0b06c202c286610261700c20f4283a140d08350b05420142872103217f02420442802143e081e0b03820d8282c1406083a0b834101414120a01041e058381018143408140bc0408380a0c0502020402c00083ff20ff903fc0dfce0bf803f90efc837e017e619f809f900fc0f7cf83be01be435f20af802f9873e033e409f208f800f9c3ef01ef207790dbc05bcc06f03af20d780579e1978097900bc879e039e606781a79053c013ce1c780c79023c821e001e61fb80fb903dc0ddcfc177007721db906dc02dcc3370137201b90f5c075ce06b81ab9055c80ae072e60cb804b9045c005cf0f9c079c81ce436701673019c0e9c834e40a701273804e078e41c7206381a39828e008e438701873e04380839001c87f603f6607d81bd905ec80f60776706ec02ec8676413b003b30f6c076c81b606b6782b600b6439b20cd804d98236003643eb01eb381d606d6416b203581d5983560156432b012b3fe01581e59072c8196069660a5802590e2c831601167042c002c87e641f300f330dcc05cc80e60766783660166433320998019987a603a640d321a980a99c053039320c99024c044cc01303e320f180719f0d8c058c80c643a301a33028c048c804643c301c33818606864143202181c1983060106410300033c3fd01fd207e90df405f4c07d03bd20de902f40cf4e09e801e90f7483ba01ba61ae80ae901740e74fc19d009d208e900740fb4c1ed00ed21b6905b401b4e1d680d6902b4865a025a601681e6907340334f0d340534809a438d018d302340434801a43f501f5381ea06ea4175203a81da9836a016a433501353e01a81ea9075481aa06aa60aa802a90e54832a012a70454005487ca41e500e530d94059480ca074a7834a014a4125201281e29838a018a434501453808a070a4185204280829800a07f241f900f93f86f202f2407921dc80dc9817206724139201c81ec9c1d900d921ac905640164c3990199204c808c9e00c81f4907a481d206d260b4803490ea483520152704a400a4879241c900c930d240524809207127c18900892084900240fc4c1f100f121b8905c401c4e1d880d8902c486620262601881e8907440344f0d44054480a243910191302440444802207c270784038486c24161006130e840684814202427e01081e0907048182068260a0802090e048302010270404000487fc41fe00fe30df805f880fc077c7837c017c433e209f001f187bc03bc40de21af00af1c05e039e20cf102780478c01e03ee20f700771f0db805b880dc43ae01ae302b80cb8825c402e03ce3839c019c434e20a700271871c031c408e010e3c00e03f620fb103d80dd8c176007621db00db1c0b60336209b100d80f58c1d600d621ab00ab1fe02b01cb10658812c022c600b01f31079881cc06cc705980198874c41a600a6304980098878c038c7818c068c4146202301c31830c010c4106200301fd1c1fa00fa21bd105e801e8c3ba01ba205d019d1f04e800e887b441da00da30d68056880b4439a019a381340234401a21f500f5181d406d4416a006a3c3aa01aa205510ca804a8c02a03ca20e500651c34a014a202510e280628c08a010a200501f91f83e401e4437220b9003918764036440b2219900991c03203d220e9103480d48c152005221c900c91e04900891004887c403c4607101b11058880c407447068802888244402203c2307080308868402847c042038220c1102080408c00203fc20fe103f00df0e0be003e10ef083780178619e009e100f00f70f0770037086b8415c005c30e70067081380238700700fb083d840ec036c305b001b0875803587f02b00cb08258402c03cc3073003308698414c004c387180318408c20860006187e803e840f403743c174007421da106d002d0c3340134201a10f500750e06a01aa1055080a8072860ca004a104500050f87c803c840e421b200b2180c8074841a4205200921c02403c420e2103100d10c144004421c200c21e04200821001087f003f0607c01bc105e001e0e1dc00dc102e086700270601c01ec107600360fc3580158202c10e600660c0980118200c10fa007a0e07401b4105a080d0075060d40054104a000a0f0f200720819043480148301200e208310408801083801007e041f0207801b8182e000e043b001b03e0580198104c0806007a060e8006810d4082a000a070e40064081204110001030f80078081c006c0782c000c043a020d0005018240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2b04358386c1692174904ea85ba41a8a0a0506dc831e43fc937c98f6485ecc6d920b4b0f9d825cc1d2a20410bed87f6c11960ccb06958386c2e9217a904ea4db2612560c3b0ba4831c410e209529164c5ecc2de60af3068982f6c2e961e9b06a64c326100237210bc04fd261226338105e64dd261b7a0bbd0bde87ef410fa3c0919c88fa44169217490ff8820043d921781068882c44179225d112248314c10a634d106b887cec16960c2a9224c5ecc2d660e3b069d82d2c11961f3b0bed825cc14c6258895c4c2eec18f617bb053d8359c152e2c4092c4c378c182539898b5989744526131898bed886261196086b06dc4ba2619960c6b06dc49a262d660e83049d85d2c2db522898fff824dc165a0cb69a44c2c0c12c638f09c44c7b2466a209289844c38b41cc63f0984c68f3841a2537098ba587a6a4e130de304024ec261bc621d09584c30ac1c7629d10b594f4266a122bb110e84d4262f6609e31ce08a426634209729884c5dac2eb639c105024b82616960dda9b04c38ec2e760b4b0b6587cac2e563ff09e04c20043d920981055885ac41452088f04c78fcc27fe330510ba44bfc61106170313f8c5acc77e325e106894afc615660ac3071d82d2c3db52df18fdd8d7c610f6080692f8c31ec198139f18b598320c1b7131f185a5824aa43e317ab06dc4fbc6154208049778c26a4125136f1874a8278c18260ddb0fed82d2c19961f2b070d8c14413a938f18b5982ee41c760b4b07354fdc617e2094897b8c5ecc175608bb04b982f9413ca09d891b8c5ecc3e560aab05a585b2c1bb60e3b0b5d8304c2d662e7184f187bcc12e5267185f8824a274e30a7b063d4a9c62ff209b89938c2a6c2d960a6b06dc4b1c616f21fe49a38c7b24152a0855049487ea417e520718b718aec41c760b4b0bb5820e418092bb18bd982acc2d6608c30f69830142ed61f6b05a585d2c4e6208bb15c84bac62f660d4b0fa582d2c11960e3b1398832ec6f212cb18bd985c4c131e16b314c8838ec41630b4b06a54fcc66ca20d489798c25cc3da6088a9398c376c1c760c131998c350c156523318bd98f8c418260d43067182acc52630973071d884c616961f3a9f18c5ecc1bb617db05a58232c3e760d3b04b987b4c15652c318b7482812686317810bf887ec4125128318bd98352c3e960b4b04658376c1c760cbb06098cf461566090b04b94f74612e616cb0b5d4d7462e9608ba92e8c3a5413c621d094e8c214c18a60d7090e8c28142ed61f6b05a585d2c1bb60e3b0fad8304c79a316b31668c2c0c11f934d18bd982c0c17260973074a8278c18260a0506ed89d461696176a9da8c378c145a091299a8c5ecc3e560cab055582d2c119616cb06ed838ec11b616bb12484b9461cf20bb89b28cce442dc63a518bd9824ac1a56172b05a58232c2d961f3b0bed85cec5f2130518f64834641c32092897c8c304c6f230ab30b5987b4c57230af304b94ce4612563de10b958bc442d960b030b9d85aca5323080105b0833842f013e918bd98352c3e960acb05a58232c2d960ddb071d832ec15b624918b59823f416060b9306098fc4613c609729788c5ecc12560d2b0b9582d2c119616cb0bad87cec2fb6173b047e8304c2d6609e31f08c2e4c12e52e1185a58232c2eb61f3b0bed8c882642309bd04218290c14152c118bc982fca68230bd906ec82c52702308010fa5821ac7f8217809ff0c5d6c11f92fe18fe5820ac169616cb0bad87cec107632209ef0c23f41696175a9af0c304c4bc320e1069d4e78617a608fc94f0c2d2c1c7531e1871d88786169609ea9f70c232c5dc3086b04dc4db863ece1ebc9370c2e8415913ae185f4834c255c30a7b07034cb861b421f309170c3a3479c317db04658226a69c32f81047e493861aaa0db89c70c36e41a2630e1843588386119617da9fb0ca6043d512f6184e487ecc3e0e0c270bb382a5c4f421ea90b5e83064147a1f350605823ca62c30c270f9a4858613921fb30f7d82fec2f760e7b05838225c3ece1ea90479828f42d7924618746826e4153616cb053548186172a08f29fd0c362c11e52fa1853d85d9a6f430a3d047949e862ece0a97160087af2674309b30b6182eca7b431fb50ba64b6862f66204112e08344a7343174b0fb582012634308db0465832ea7d4309c90fd982c1c1d0e089711104aa861c2a1f710fae87da4157a2fc10543492862e6a2c01065e8225c414317bb06b34fc861d2a088a9790c33cc11e537218bd98352c7a4231c09590c5ecc3e563cc11e90c2d2c3d4609a31c8049486137a09830fc182eca62430e950402484861636171b05a585d2c1bb61f5b045d8c886408237c09110c7aa411e62c218b8485e541431242184008d0043d912821846587d2a60431f1506d2828927f831fd904dc4bf0610f60b669be0c5ecc478209a31ce08a10412e523c18bd98284c12261ea312e0c212c12e539c18bd98268c468131c18bd98352c3e960acb05a58232c2d960ddb065d82b6c6e813cc18bd987cac19560aab05a58232c2d960ddb046d85aec6e83204104b98212c5082091311a0c5b8c11f93d418f6487ffc2ebe092892a0c27243e3208990f544c506123217510be84f90616320a910fe84d9061bc609129320c301c1c0e17bb053d8225c2ece2c41960085af268831ec90bd9828a412e5284184258298c1a2520418fc58278c12252f8187318344a6f030ac90b648222457030cf106604ce061bb60b4b04cd4f6062e960bda96c0c23442f013581845887aa43df629818bdd82c1a630308fd0bc082b6c2d960aca9b40c398c1a99268184b487af2750317bb053d82eec1c0e0cc1044482b2269030a9716008bc0271030c01063d8381c19821f0905644bc061bf61f070bb38ec0611621f3104e485af43d7a081905b487aa24a0317bb05dd4e4061bb60a129480c7e9416460db89080c27942d4a09d49700c23c419813601874287fe24c030e9504f18381254030b6305f287de244031ea90b6883302580330010fd94d0062f0209290fa58232c1955300185258392c11e5) (ReplayFast.packedGroup 6 0x1f4b17eac26e4100208391fe0823f466ca178091eac258c11f93dd585118b1525bab080106b0823842f0230c905658875614460923176ac5b2c6dab0adb047e49b563dc20c769d6ac5ecc2eb608db05a58232c1bb60cbb102088e145b4128d585ac85e0261ab0b030689483562e060b43047e4bd561aa209289baac378c13dd27558fe5820ac169616cb0f9d820ec68a92d55847982b745ca925559410832ea72ab09b904b9884c42f552155970487caa7cab1f910fb44b956127a0abc9b2ac7ecc17760c7b0bdd829ec132e0a97120c4b156124608fc9a2acf6541a252455853d82a5a70ab1f9d05ce82d3a60ab0b8304904815613921fb30f5482064147a0d310479823741ca12395843a85e027b2b17b30fc5897026b2b1f3b065d82d2c119617ab10cace04416b20db8974ac2d2c1375369584d987c943d893a9584e487aa42e0e087b0b7d83742592b1ef50bc04d2562fc61f04924ac7aa413a21f30944ace99417f530959a4085e3414f60ca6978ac23841ac22d69175885e02562b082705138389c2f760e7b06bd82c1c17f608e71d804c45613920d2904e887cc417f62161073d89f92542b1fb305838221c2f760d7b04138359c1d2e1f350b5e828547fcb083d04794bf962ec60d129bf2c2bc457c927e58513828543e692be584ce8cf962d922ae11a404f796180209c905dd82c1c73cb0cc10fc887aa263cb0c010fdd8231c19820c21041082b1275cb0add04794ab962e3209d49972c37441a6122e58f6482c64123209289a72cdd94100124e5840085ecc2ed6175b047e8e704174637659f78828124ecb17b30f518268c18253365866c836e246cb1fff06f1830b418260bdb0ba587a6c1ab60d5d04664f9963eba1ea89732c8b841a2536658f4e85dd42f193a65873d87d9a54cb17ab04dc4c99610021ec90bd98a8941caa0b5518928a2941d020911068882c442d6e0a0110d28b6941b7a0b0305318e6225b4b17b3188482d2c1c7616b305798f422434b38a5188482d2c1b5617ab06b58376c1c761779060985acc6a121f9319344e2961b7a3b089452cc1443e560aab05a585b2c1bb60e3b0b5d85acc2f6625890f5182bcc12e60c2d10204e496187a1ea89492c5eec112d3125840082e642f320d5718288378c734208aa9512c2004484a09010f80821f41cfa38b89212c5ecc768a2cc518e28d51413460ba305de831f418263b7906ed85f6c169608cb069582d242e921fb1143c4c71610021ec9068882c442d6e0a0105808dd24717216e31af08aec2598b08010f6485ecc3d463545068882c4414020b011ba4881c471713b458400832d41a0208810fde829f47dd1354584008d9441692174912c287ec46e923b790b718bac42f0216a10f508328457e21ed31ec2881141696176b13c283012408b17b3071d85acc15e636c893c2c5ecc1cd61f3b05dc88e1616c609729ec2c304c2fb608cb1c0849616100217b319fc8ac147e0a3be91b78825cc77720b9312f4837042f823c79073585d6c177239c11442c7de4182620859ec082daa7e0b3e790f644bc166a1208fd06098b8242eb52b058bd98d2245c0a09f3073c8b9441cd60b4b0bf5838ec3fca0d450b594b8163d9217b31df48a7e416961f2b073585dac2eb609bb049482ee411fa39c1054a85ba43dd20b630702825cc1186088a99fccc5e44df23be914fc82d2c50f20a6315bc4a7e62f66081b071d827542d660e9515c849be6100217b304f98ade416960c3b071d85acc1a8a0b0304a98d42414e23b7917588aec4194217809dbcc86e45ad12b798f6485ecc3e561f3b143c824a412e60dbd0b748974262f31ec9173c8f9e646e22670973cc5ecc77d236f104b98eee4172628791e3cc2d2c1036273104ea82a54711128798f6487cac2ed6175b04948e704152a2c309ddcc5acc1c76093b069d82d2c2e9608cb0f9587aec1436347104ea486e6100217b30f808220469721ea304d18304c2fb608cb0695892e269733651125cc7fc4169138b984008d364196a333916b482e642f320daf1fcc8b16470713339840087b242f660a81068882c442d6e0bc9047e8d9444ba2175b046d85d24169608cb0615838ec197616b304b985ab446d13839840085ecc5ad20d9905cc85e641b5e3f99152c83a5474b239d90b5982bcc12e621311b644e7662f660e3b18ecc2d2c3e763ed986b1825ca5db317b30b59838ec12760b4b0ba587cec3d760bf304b94d36610023ee906cc82e642f320d5706d78fe6458b22a59074a88d6466b30b4b10f848d663d9217b30f9d825cc6cb216b3049d8d8242e961fa90f5d8eea26cb317b305798e96663122588952cc275410360b4b0bb589c2258b31ec90bd9821542f5217e50ba48ec6412553f998f648c6642d660e3b0b9d82d2c2d961f2b0bb585cac12520b49054a85ba43ff131998f6485ecc613217490495834ac169608cb0f9585dac3e760a1b049482a54100a2e7104ea4c2662f6625e91c0c821541a8a3d191d8cc2d2c2ed61f3b1f88820127a331ec90bd9824ac2fd60ddb05a487f9458320973045d85aec2e9616cb0fb582aac3ff216e904944b06613c61763060949066141608f29c0cc5ecc77d20973074a8278c13aa080513a88206a77d31ec90f9d85aec169616cb040d82aac60d125e98bd985e4c3de61f931134835c27dd308010f6485ecc7ad20e81068882c442d6e0bc9047e8d9444ba2175b046d85d24169608cb0615838ec197616b304b985e4c46d31f9306b84f5a66cd22d69840085ecc2f020d4b1f4882d2c3d4609a306ed8304a6cd308010b5a82cfc185a2ba89934c27641b7122698f64830ac14560b4b0ba587cac18363069849482a5413a93fa98bd9837cc13ca1ead06b84eea61ac60bf295d4c5ecc795216b3071d834ec16760b4b04658332c3e760a1b0bed831ac1a2609131020825cc13e62a7104ea4f2a63d9217b311648df2466520b4b04958376c1692204104b985aec2d960aab13384cca63d9217b30f9585dac3e76092904b982a5413c6204105ed85f6c3fb6174b04658332c3fd6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8970fb385af43d7a0c3d1b9a4ba0e10021ec90bd98880c12220b11050082f2466060ab306128374c104a21fd05a5824ac1036094904ea8ac243de6358c9981c5ecc1c76093b069d82d2c2e9608cb0bad887f416d61feb050d823f410e60c9504ea82c0c58e1220384008fff415660e3b059d82d2c19960d4b0635893f27ffb08010bd9830941ba6082510fe82d2c1256081b05a48275411c21ef30bc08955412e521fd8bd985d6c3e762fdc9b7ec20042d6e276506ed85f6c169608cb06a5821ac49fb178104708a40251fb17b3193e825cc1ba60ab3071d834ec169608cb0bad85f6c11fa17431abec30b41225257d8bd985eac18d60b4b066585d6c3e760b3b1bde499f618a631ac9d3ec357412ea0b4c993ec7cec19760b4b0465838ec11b616b318ee82aca60fb269d06c285ae461c227649bdecd77412e527bd8bd985eac18d60b4b066587cec167635bd8b598d4f4156539bd86c285ae2537b090b0f698b34418253ebd8bd982bcc17262d8d06094eaf62f661f85067582bac169608cb040d838ec19560cbb0b5982acc60a23a1d0bd987bcc767b17c506c282752667b213d149e48cf63f6608970bcb8de726a7b1f931d0e494f65fea0c3d15c44a4f65e023a711a2e484f617f62161073d85d746dc1263d978087af414f61f67063d839ec17f6345c9a1ec5ecc19560aab046585b2c11b616bb17eecf84411f937dd871d824ec1696174b0bad87bac11fa0c530ba24d7762d660ab3062987b4c11f931dd8629887762fa608fc9f6ec200417320daf134e49b763ed209310b788a17265bb0dd3055948b763f660c27054b8fa743e6924dd847985e543e6928dd9fb08209a61bb17b30f9582aac169616cb06ed838ec2d7633d1048948d76753a17b29eaec5ecc13e61ef313f8495762f660b0b0f858c576156625e104894f9762eba1ebc972ec242c1225365d8bd985dac3e7636cc952ec5d8c78b9325d8f9d889765c1209129e2ec344c410a0d789a2ec30043e622a0d142ec7b441981305d86ca827443e6a3f0d0f984de76171608f293cec5ecc63ea16b90bd587eac1696174b0bb587cec16d63e4d04b982f9472e93e9d848a823ca5d3b2cad04ce8e0724d3b0d851e4e4ea761bb60e3b068982bcc2d653c9d861689c72593b0a971a4eceb944f41249d84e482eec18f617bb053d8209c4f42371d8bb487cd24e3b16b91d8ec5ecc2f56086b063582d2c11960ccb0f9d85f6c16760913108ec344c2d660ab304858ae424c3b17ab0b5c4e8761ba60972950ec2dac7b020d12910ec27243f661769068a8ff941579381d84e487e945eda1fcf16d68ebb415920c070bdd82c1c1d0e1ea906ca8e7b4115e0c3d1fd64e7b62f661fd31746838ec169609eb0f9d8d5d41c493aed8600827241be22bad112687aa4160e1f070bdd829ec180e0c7b15c085b225edb0c0104e4885b41be22bad112687aa4160e1f070bdd829ec180e0c7b170085b2242db09c90fd982b24180e0e070bdd829ec160e0e87044b8309c3d520d950f9a8285411e60a3d1fd6c274414312fad84e4837ec3e0e24949dd6c27443d512bad844483694115e0df116264b6b63f26212d1f5685aca735b097314d6c7b8c122531ad8b59823147d5b093b1756c5d2c3dd536ad86b18344a4d5b0c0104e487cc411621ed104e88e792595b0bcf1ca6820b4525a2c01044b82a5c2f760a7b0f7d8301c18f62a2d056485b247a5b0c010f98822c41742082106604a4b6745a0a951b16484b6174a1f9304f285d126c5b2e4d05a58a932745b222d1516c5e74145a172e9116c7b242f6626cd12e6824a413522f61053d8381c15920df11ee6825cc7c9a08eb046582fac60413dcd845d85d2c1bd6302092e6c5ecc11560aab0ba585b2c3ed616bb1b66cf93412e526cd926687f3c459a177119f248b365ec23ccd853d8381c699b0af10b64493363d920ba50fc9827942e8a16eb05a587cac13d6092904d48bd8414f60e070564837c43e2a0a249ca6cd9042fb608cb04358e9327c9b09e318904b9362f563a4c9b26c2fec74ca1ebc9d26c7e942d712a4d8bb5833446c01224d8b84822bc589b2e8d0fe98c7841a49384d84e487ecc2fd2179505648301c1c0e17bb053d8225c2ece238d847985d7415792d8d86a1823f26b1b097318d0823f2731b22e50be84a6361bb627510602486361c762e11069d4ba361b4a1fd3055949a362f1a3a8d9d8682832551b09c917b0829ec1c0e0ac90ff485fa42d7a1f351846c239c1af60e269f86c289c1cf60bfa9b86cec341205270d8ff485af2761b09bd0bc687b0c1899230d859d85aca7a1b1fd9041c8b5a26a1b09c905dd831ec2f760a7b06038359c3e0e16c9185a87af2741b0c430fb14a83610a208b09906c5b2455c227a09e06c272417760c7b0bdd829ec3df61f070458831443d512ff584e487ecc18f62b89053d820f43e0e0a9713d08eb943d5125f5978a8200273eb080105708aad263eb178504e7487d615660e3b05a5833ac13d61f8507124abd62f0a08d6997ac5ecc2e261f13062582c8c3f4a1f150bec822cc63c224b49fbac5e142eed2f758f6485ecc16ca0c4b04ea4add6100209610fb085e027aeb2f550bc04b5d62ec617789abac325412e525758b918323272eb0b6306bc4a5d619763d9498bac352c3e960acb05a58232c2d9617ab06ed832ec15b60db91eca8d1d611fa1f0306894e1d61a961f4b056582d2c119616cb06ed832ec15b63d951a704ced63f96275505a58398c7fc135b585fc896d62eb20d789cdac5ecc12e60b6306bc8304c2eb236b58571823f24d6b17631d5ac30b41a252ab58bb085e02656b080106a5882d42e4217809a5ac2f9413a924b58bd987c4c11260e24985ac25a43d5120b58675827ac3f0a0a249b9ac7aa4107a3ae49d9ac5ecc1a961f4b05a58232c10360ddb0655832ec60a23d95191a484d6170a091e9f1ac2e14143d2e3585c282fba6c6b2c350400498d6134217809d1ac7c8c11460902991ac275418260be51f884b0d61a9624e50bc0490d63e560cab05a58232c2f56) (ReplayFast.packedGroup 6 0x2200976dc32d4156a088c936dc5d8c78ba0d1306418f7841bb53cdb9e458244a59b717b30b8987c4c19660c4b1df84c36e10021ec90fbc835e4122217b893adc7c6c76b720b11cfa4ad6e1ace25011bc548d6e69022b151955829ec18f60cc70b938329c134e17a70b738d96e13921fb31d758906c11e60e0b05ca87cd415ca251b12cd8ce6c16ce1f67043d839ec1b8e0bfb058a835a41161339b84e487af42d7a1769051e8f9aa4b3709c9188a830543d52216105838a854116217bb0456823ec1ace1ebd052e83004137a0b5d07288310410420a2105368364c19a609031d86821fc14be17bf05918312c2ec62ed8928dc300413920dcf05b78de2c3d7a16bd0bb4820f442c21f31045887b4419820a211d468c25248370cf31ea583004137a0859072c838bc165e17af05378373c130a0c4b0591830b42ec628ab068985acc1bb60d9305a58b02c105e0a150b624ebae180209bd1a758b9ac10b20a591c354d3ae3f6608f305ca87cd4102a27cb07178c9ac105d376b8600826f43fc61fd505258b004192e364b1ab5c21ec18b20a590ffe8351c182e34949f35cab2c3d512e6b9bc58d1743d7a1efb14c08d62a64d7332b059785ebc14de0d8506258b52a70d709c9048a85d7460ba1ebd06b382d9c2f76087b05838291c3d520c51057c4b6ae13921fb3047982e54107a1f350b5e838541ace21610bdd87cc4160e3bac9955c225c1d2e17bb06bd87bec1ace08871d804a2ae1c760d3b1055c2d2c1196175b0bed89cae1a26091307318dad26657364b160089f2c3e3a28cb1da58f32c42560c4b1f15484ae3d3a087e9f15c88ac1c760b4b0bad8852c1b0a244a9915c7a74169d222b8bd98b32c11b608cb065d8bf2c12e61ee306ee8274c61952fcb8fc982c8c2d6527cb84e487ecc69022b1515a5829ec11e60c7b05ca8de2c3e6a1ebd0b5e85da4147a21610f548d17455970b07058a85eec138d3ccb8f4e85f7a5997214b0b5982acc18a639e09465c7a742f7d30cb98a587d6c2e960dbb0445829545a953b4b8f4e826fa56973481053d831ec7a97378b1f2e4b52e1646244a9aa5c5f7c1ade1e9d0bae898f2629735dd10a5c388c184608fc9725cab8c18ed364b844b82a5c1d2e17bb053d835ec3df60c7b044389ab24897218b0fc985acc1a7608cb0bed8358c7569378b86b387d9c2f760e7b058382fec4d593d8b86b387af25b1721e104924d62e13921fb3056e8302c60ba1ea890c5c5ecc6a163c8b062985acc1c762a8b85a587cec45171ee304b94f22e2f66370b04b987cec19760b4b0465838ec11b62d8d05594dc2e2f660ce30485823f467e60ab29185ce7d411b20db89685c7d642f01350b99058b02c16960ddb1abe4c42e4bea32649085c397417e53e0b8bd985dac3e76097304f183a541409320b869d8232c2fb6357c9605c5ecc2eb61f3b1bde4e02e10021ec9055887ac43e893ff384b48d934116137f38fb8884f4752a1f3095f9c7b4c12e533f394f085d6a47e7080106a5839ac2ed6175b047e87b6415b2178105dc8d3925de71ec90bd987ffc2eca17c9061485c645ee93cf38b958e9442d960d430b9d82aca51e717b304b987cec16960ddb071d85acc156623c304618987246e717b30495834ac2e560b4b046585b2c2eb617db0b9d8a6f415653673840085ecc60fa2413045a832d4156a1eb5041b82fdc165e0b3f068087ef44b660ad5182887cac15560b4b0b65838ec2d760ab306e98af0a4b670dc506c289b4c2d660e3b049d834ec1676173b05a585d2c11960ccb0b6587cac1cd609eb042d87cec14560b6b0fcd8286c18d6172b0f6485ecc2fb2290105f785ee41cc21ee10bef82cb46fa60973064a8374c13aa203304a482fc418120929041f87c7413520de5129e884f468ba0d6e9019c5e24124a0e451d5e4df4e3d9221d304ea8e5d4112a08250fe2835bc12520aed04d4820fc193a333c90e9c7b242fca09291fd48fdc24da71ec90bd985f6417de3e131d5e8ea4c5ca60ab30412830946aa609730f9d82d2c125617eb040d8376c129209d50bd489ad43fc935538bd982bcc3de609d5070d8332c3fb63ab49729c7b242f660e3b049d834ec16760b4b0ba58232c19961f2b073587cec16d60a1b0bed831ac2f7209731480833cc15e61ef3073087b841a2609d51cba85f7c105a1e9d044a835bc527a2ef110b04ea4e3d9217b30439832541ba60ab3071d824ec1a760b3b05a585d2c11960ccb0f95827ac3f360a3b050d831ac124a095304ea8a40417e2178904d6831a412513e13852289ef412ca29010f63839843dc20a7b0bef82cb43d3a2f009209cb88c2d660e3b049d834ec1676173b05a585d2c11960ccb0b658352c19d609eb0bad87cec16d61eeb0ff58286c2fb60c6b0b958b38c1b0a27649571c20043d920ab10b588252259c70dc51751828e411fa0d0306c2820043d9217b31480830e42fb21ee10730823842f020911058882d5c186e0bc9056b824dc451225a31ed1821cc192a27a304ea8de8c11ae1fe50522825942d8e1ec70bdd829ec17760dfb1a2e4de8e12c60b7893d1c2d5410921f89066288e8e3f0a09249ed1c5ecc12e60c2d14204968e137a17b30fe98374c166e2d2304b94ba8e10021ec904de85ecc156216b10f58825dc2fee0d4904a4839841caa0925051c87b843fa60dd3047e8303c1c1e0973068182cb45a470c9d05318bc044d120a7b0bda8329c2dce370c9711c20043d9217b306c28ab0c156216b10f588223c147221c304a48395473860b4b06ed838ec15660dd311e18af0e12e60c2d11ae48f0e197608cb046d823f416063ab49ce1c27ac43fa0dd304924870e1256172b05a585b2c43fa173b196e4ab0e187217d9051c8dbf471861f9306298a3f2718708010f648ba0c1caa0b55068c8386462860b4b0bd58a40411c22421048882c4416ae0c37112182b5a62870ceb04f5887f43f0a0dd305598249416761f8917444890e13921fb30bd5835ac1c76290104bc8ba341cc21ee1046b82cdc126e2289064e8a4f43df60bfb0bdd839ec160e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c4f86d28c3da589f1fb3061385d9c152e1f351fd082af2409f08010570826346f1f1fc106dc49e3e2d92298f05644ae3e137a0c07068385eec1af60ce70f8b8e9da731f0b0917074a63e180209c904448843a7d1f0d8b049e4ba3e1a0e228f06bd87c8c3e2e0db29947c33c42d91228f84de8301c1a0e17bb06bd8339c3e2e09030451836ca7e1f0b2d1a404bc3e3e2a0e049b87c300413920897054b83a5c2f760a7b06bd8301c18f608870b6482b24421f0cc10b848b83e16e21ea89b07c2824112a20b49d07c7b2413ca2101072985f14112a1f450738824a2701f09c905838e4947d41200f8f7a83a327fef09c905dd831ec2f760a7b060387c1c2d920ac90fb885c243d5125f79e7b883dc1a8608c304898376c2fb60b4b0465827ac1a5631b7051248bde157239b69e7bceadc77e20ab29a7bc369471ed24f79ebd82aca71ef3d7b05598c3de2fa620f79e5b85eca7eef0bd304e98c95a6eef0a3916db49dde11120cc09dbbc27243f661f0706c38309c2ece0a97047982e54107a2c210f9a888743d512e7784de85b9c2e2e3a778481836cc1b0609b2913bc2d2c2eb636b4963bc218419813477847e891de2eb608db05a58232c1bb60cbb17dbca05c1a2537b7851c82b0a4f6f17530578826cc2d921f1706bd8341a5b6f1725062a834924b6f17bb06034e6de134a0a2494dbcbe84157931b7862a839545c953eb7929b8855c3f4a0d6315434eade2f660aa51d8e8d2dc796f325704398921a696f17b315438f57416c60af30b59824ec1a76174b046582eac3dd617db0fa28244c13b217430b5c494de1a260ddb05a585d6c11fa1fa51d1b4b8de746e3637992b8f5ec65b93a3786de8aa1c1ac60d130bed8232c1a7617d305594e0de160620d6941bc344c2fb608cb069d82acc3e86368717324ef5e10021ec916cb824441a2217110b5b8312c7eae0dbd126b8344c17b617db0ba58232c3d360d3b0fd285ecc550e16b30b7987d3249af17b30fd28aa1c15e620d79ebd85aca7eaf315717abc344c1bb617db05a58232c13360d3b0fd285ecc64ae0ab304858342c2f99315787318855e11fa175b05a58376c12261fa511ae8f22a64af2e071e834895e197609729e2bca15c3dc624e71d8b836947a0d285784008ee9c7fce091304c683a341bb61ef505a585e042eb60c75047e4b65e100217b31bf387a8c13460da305098312c1bb60bdb0bed82d2c2e9608cb06a587a6c1136309704c683a343dea2394984bc20045e2e090d1a934bc5e1002088d04e08d7ea762f1f3b065d82d2c11961f1b06ed8236c4a2f2b7b04894e45e10a60e82948bc352c3e960b4b04658376c52ea0d12930bc32ec15b622ba950bc7c6c11363ba705a58232c2eb61f3b0bed88aea502f09130bd98805e1ac6228a9ff3c352c4cce1f4a9bf3c32b44b4e23671d738e79c7b2a0d1317328376c2dea3de09cf3c7cec19760b4b046587c6c11b60e8d1373c5bd411f93ae79a738f6543e760b4b0f8d87ed4131934e78fda8fc2249cf080106258344c5cca3f0906ed82d2c1a96175b0b7a823f466cf0c75164a48d9e70ce29669eb3c298c2e060b0304c68901c774d296786b18398c11fa22670bad8236c4ccf0b4b04658376c197635a69133c5ecc78cf08fd046d8d19e11960cbb11454e19e2f6637a7067182d0c1d1a31d90f8d4de9e774e27a78b7a83a32774f1f1b044d82d2c11961f3b0bed8d69e7b2a091292d3c20043f4a29271eca87cec11760cbb05a585d2c11961f1b0b4d8376c1b361f4b046d8ec9c11fa0ae30b7a8284c111a0e4d04e08fbea4e4f0b210bc04ec9e10020e630fda8284c111a1ecd1a93c22842e9a16c10bc04a49e10021ec90bd987ffc428e28c706898376c17b617db0fed82d2c2e9608cb06658352c1336175b0f6d87cec3d360d5b044d8386c12e61ee31363823f43f6a088d045085e042d8208cd06ae89c1c17520c9504ea49b1e100217b30b7a8223413821781059087c843f9a0d0b05614a31e1002234705718244c2fb608cb044d85bd4111a09c11dfd48d1e2f663e7b0731825cc11fa175b05a58376c535921479ec38358c100217b306898376c17b617db05a585d2c11960d4b0bad87a6c2db6089b047e87ed4111a08a10bc085b043d8208cd0b7983a0a7b0f0ae304898ed6c1bb5258797808cf9414f61f71063d8381c427a203a9b43c312c650e2eb11cfa4aa1e7c623cda9943c5ecc5c0e3d0704398c21c490f08fd1e45889742eb530879b8382c0c2d663b5b071d4dc1e506239f49383c7b243ffe0c6906ae4cc1e3d920ce905684f41e2f66097311ae82d2c2eb621fd047e85acc4bc228409703c7cec19760b4b04658376c1c7608db1e688344a580f2f01157082b22480f17b30f8d8326c16960ccb0f9d82cec12e6090b0f994efee2f660d6307268d7ec7bf70ae30f718edea6bf7080104898376c16960d4b04cd8fbee2f020b2105e64dbee180209bd0b648301c140e0e070bdd821ec14f60bbb067385dec1b8e0c2706608240c3e6a341104904edee7cf6097295bdc263441aa0e8c91bdc338c12e53d7b871d834ec6af70b4b046585d6c3e7617db195d485ee15c609129f3dc7cec19760b4b04658376c11b634e0993dc36941565227b84de87ecc19260e930636491ee180209bd0ff1833041206084505518aeec3f2a08b906524aeee3e720a61058287f0a7b770c0104de831b410da0a43175d87da414420ccd067a4baee3f661ff3060a82b4a757708fd06718244a65770913115dc5ecc3dc60ae304b98a10411f938bb851c823f2517727a10bae823ca417709bd1a9d87eca5e7709c9058b8e4ec7ec13b3b8600831ec1c0e0ac90b64834245701353b864982a4c1365393b84e485c5c3e2e0a7b06bd85d9c1a0e16bd0ff482b22547736ad04b94c8ee4d0216c8911dc272414d20b690b6487af45f420e06941dc7d743d79303b853d85c5a40773d2d05644ff6e17d21ea897edc272414d23ff293edc5eec3df63d2c95edc272467ca0ac907348f4b43f660bfb10b0839ec181636e090edc2eec160e) (ReplayFast.packedGroup 6 0x82d14d655a8689020c00b350c20b4116146a18bd985c4c3e2608b2b550c374c11654aa1840085ecc156a16b50bcf82cfc197e228b04e6532863f660e8b3c5055286180208271d408309af1430c010fd99748415920c07070385eec14f60bbb0fd3837ec184e16a70bb3833043e6a0d8b0ff685e843fea34af0ff1824c43e620a510b9657486180209c904448330417761fbb0bdd821ec3df60c07041385bec2d921f35053482e549b015e218fff921042dfe09ff065b85c3c3d5e175f049f8361496824cc132105488619ce16e70f7385eec14f60d7b060387c1c12f6278eb210c3004139279c13e4095f04d0820b170b8b87c5c2f760a7b06bd82eec1bf60d0736e055f06180209c904de99704eb820903067387b9c2f760d7b0f7d8301c12f66dc18b648ddfc159175c186a98effc136565c1913f8ae3c5c5d79c184e4907043e2e0d7b068385b2414d23b7ea0e0c7ffccd820c333960836cc3e460e2d05df59b065c5e1fb307038ae3c14f60e8b18b05cb063ffe0c3313a787cd43ee227b735a085b22998309c90fff825a42d920c0705038381c1a0e17bb043d829ec1af61f47044b8231c1bf60c270f8b87cd4ec826e4104168f4fcd6833abf0b4f52d0616e216c906038281c1c0e0d070bdd821ec14f60d7b0fa38339c112e177b05438231c1b2e0dfb061387c5c3e6a66411f2a9b90613920b6904585d9063f661edd047959906139209bd0fd987ffc105a3d3f0b4f8eafc11e6644104818354cf3020bb305b485e0c60a964418fd99ca042fe63e54ac20c2b747ca96841bf409ca0290830c0134c087e0416e216c906038281c1c0e17bb043d829ec15f608970543837ec184e1f353ac0827243f660d7305ca8b13c16d24d8186e8824c2eb031fb3047982b747bca1f68bcc0c354c4a420a0ab4c0c7ecce002618106b98a4bac3035a01374091402fd030b533e4057a062dca4a80b740c7ecca90238810644829ec12ce1767054b8b552d5030ddd1fa752a061ab22a5cb940cce8413795281866082af441420bbabe40c7ecc11e61f71044b896dc2d915481860096204890308893c40cffdc1981588186009ec04174209c9398085b2412d20a69049887bec17f617bb073d8299c3ece2e54bd80c300419822df106c452c06535e0912b980c7ecc180e0e070bdd829ec14ce08970bb38b552ea030801046c87d64630145018fd982b24180e0e07068385eec14f60d7b05338225c2ece1f17047982b74157a093d051982d4c13655a0184de8240c777e0ce7057385b9c3dce0add0bdd821ec14f60d7b06038359c1cce1f0704bd85b24499e0ac8b800c26f419fa26ff1ddf8354c15ba3bff1ce7826ca77ff227f12908282c6caa099706cb82e5c2f76087b053d82c1c122e0a071b278a9fc2d9126ff84e487ecc1ae62bcf074582a2c3e6a0c270713829ec1af60e07047385b2412d20abc9bbfc29a45cfe0cc09dbfc3004162e17170f8b85eec14f60d7b05dd837ec1a0e0cc11370824c27cff1ed105304b9fe4f7e0c009b3fc5ecc3e9634671ff34a9fe1592298f0699489fe18020b170f8b85eec1af60bbb048b8341c19820ac9044487c241a6527bf85d0824c2777f0c010fd9823cc112e0c97054b85eec10f60a7b06038345c18f63881173b82b244eee0d329d5fc7ecc3ffe0e0b05ca83a2c183e2e8f0b528c704177e39f50bec826e42f56086b05a58232c2eb61f3b0bed8df027a7f17530f628da541889253f8fb885b24180e0a07070385eec10f60a7b0fc38339c112e0a8705238231c174e081706cb837ec184e1f350b8a87e9410023ddf06cc82e64185e0daf043789a727bbf1fff1eaf85bfc13fe170f0baf824fc1b0a0c2d0fd98d3bc49be08f306798b2bc5fe21edd0fb483244563d24df8fff8382c172a3257060f85f4c1a7221f49bafc26f43f661fe30f7c82be410163a0c9eafc92bc105a0d8504008857c196a16b5110f4857e74be2cdb063185d8c7fde0aee9d2fcc97c753d2a5f928b8344a64bf1ec90bd982d943eca08df1ecf87da4589e28ab0b598364c5bde0a0b058f8271412b20cf9152e825ba7b3f1fb3056e8337411e60b951455821e42d660ab30be98f87c4db6096e9d4fcf27c111e3bd71f8785efa793f1fb3104f82b74493f08f307058a27e64ae0dbd1c7b4827e3ed22c4f0648833cc595e2ff1158fc7ffc1cc60d1305ed85d2c7af61e9b06ad85acc119a085306ae4f87e139209bd0ff182b7416d237ef1d0682be2443f1f5d0fb483244503e17630628835ba503f0d130ba68dc2417b53fef9bf7831443ed137ef84e487ecc15ba0b69047987be4172a087896f7c26f41b260c5305058318c1cda0d1319088376c12060b4b04a18ff8255df17b30bad87cec13762f31047e4d3be3f661fff0b7f827fc2ebe093f1cb783a14130a0c1f0fb782e5418a20931047987da4120a080b0f7c4e5be60de0e3b069d82d2c1196175b0bed8344c12260e630fd987ffc595e39c1067988184183d386f8fc98314c595d306f8b5982acc18a63c4e97d7c5d2c3d7537af8f6485ecc535e091306ed82d2c3e561f3b04dd824a44b9e097294d7cf7ec2f6531af84e4839a41c2a16c90fdc8301c2f761f869557c7ecc2ece0a971bd082af2595f2a87107b4d2be3eba0abc9257c7ecc180e0e07132085eec14f60d8b044b8d2724e5f09c906138389c14f60d7b07038239c6475352f84e4839a42ed2320c9497cf8bc14f61f5d16274f8be1c0e2e2f8fb885b226c5f09c91217829ec1c0e0ac90bf487fa43e6a308d055e490be13920c270bb387cd418320abc9fe7cdf3c14f63b3a9be7c7ecc184e0a97126e4af3e13922e7715c7829ec2d92096916274973e132a38ce9ce7c2724162e17170f8b85eec14f60d7b05dd82c1c14ce1767068385b24159209691267ca63c5ca938cf8bee8222a519f0e5310854c33e18021fa106c44fd3e1226088b174a8376a4e9f0c0104e48209c184e17bb053d82eec160e0e070b6482b2419e2214f8660834245c9f1f710f544d93e2d920ac904e48e63c7101324f8494822544201)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x973055e83a5413ba2aeeb524c200490120a5d046687f042e1a3810be24c20043d920c0f049b82dbc137e176306898376c17b60b4b0ba587cac1cd61f3b05b58346c3d36092905c885de43ef217b929c49202414ba08cd0fe082a0c12e953898bd982c54113e0cf30bae82b6412e60abd1a8483a5413a609dd1fa75662610fe0a1d06bf526262f7e0a1d073f546266f020c00b0c4c7b242f6650090fd28361491127a890bb287d9411be5308bd44d2a24111e3bd70bdf52a2613921fb32c4482bc42d920c07070385eec14f60b07044b87aa49012175d124f56226d01260b1044f52226100217b3065a82ad42f3e0b3f0bef82234774e1f1b044d8326c169608cb066587cec2fb60b3b108e54c26d8120c0104e4984243d520b070f8385eec14f60c07063d85b2415920cf1066082224a4e2095eb084cececc2e20a7b06ea8361c10ae22dd1455828f415662e8d0b6994f4417162c210471825442fa609d110e8827bad813096f05e885d8c1a261fdb06659e02613560e1b17795a026d7a23bd6a404caabc142a362ea804c5ecc2efa17130f8982edc131e087f0f99838ec16760b4b06658352c18d60c9b0fd2820041b0a204f1cfa826e42f0209a107465d7c62f6616b305598b32c3f2609d314845a7c67eee24f6a4f8c358c595d71f193ed82c1aa3e309c905968fc3c67ca2c07053d831ec1c0e3d2d15ed87bec551a3f60ad78c2cb45ec20a7b063d8381c194e16c92a7882b22b9e3091317048abba99e317d30b9c82b0aa9e30c0104e4833c476760cc10f5482184160e178d0bdd85eb47b157f71b550825cabee31fb305ca945c4471977718fd982bc4e6e23b3b2ab8829ec18160bc7058a5cdc613921ea9058385c1c2f76087b04e38359c1cce7970aab8c27243fd229b71d9d5e5c63f660af1058a835cc2eba2e54a8b8cfa3c3f6561719fe785d746c5d7e7184de8250c17a60903045982dd41b260a6ca338c5eccf4e309730f9d8f9ec16960ddb10bd549c651562e8cb138c27241a5209a90625961c2d8e3080111858e7d411fa09b906dc838e45a15587184e487ecc3ffe7ed10572837541cd21769060a838541a2a0d6918d785b24180e0a0707038241c1a0e17bb043d829ec1cf60d7b05dd82bec128e1ea706738225c2ef60a87049382e9c1c2e0dfb0b5385d9c154e1f1704798382cd4620e0d3d5882614a1621f6ebd58d9a843f661fff3a589c2c42ebe5cb1055e82a2c5d1d5cb18fff85d7c443a6930ba58c7ecc3ffe09ff110e82af4115a0a8b1747924c2e16340b12858c2cb46a5d60b19ebd8c1ba81631fff0b7f87abc127e1f6f0b4f87ffc7af6613105d28c1bcd262096d3c9885c742f66176306898376c17b60b4b0ba587cec3d7628cf04b95e4c614b6357b072d5a4c6115a49318436831b416ea0ad2b098c3004137a2e8f06198240c11460bb305218390c12421f8d37d083302d4634231110e87f8c11620a4d0b96508c63ffe08ad2be885bfc13fe0cb70b8787abc2ebe093f053f87dbc2d3e0bbf04c2838b4143a0ba5192b836f4506e0b63165755f463f66352f055e82a2c13166dd0b5e8c223c15ee0ba5171b54f46115e09bf04af835fc1c1e3bd6b6e8c26f410da0c6d2cf08290c1b662b8f04e187c1418020d2d0498833d43f020dd0bf68c94fcbc4268912c68933443ee21f5d0b648c834180e0a070bdd821ec3d4e0a87049382e9c1c2e08ad1edd53346165a272f2268553463f263d7b0459513463e6a7e6117175634618021ec904e4826f43f661fff0b7f827fc196e170f0f5785d7c127e0a7f050e82efc3ee216c906038281c1c0e17bb043d829ec17761f870f538225c2ef60a4705d38205c1c2e0dfb0613822b43e6a17153c48830b4d0a20cc1056085dd41b0a086d053682da43dba0d930490823cc1c860b9505698307c148a2b211864836943fa60929049c8d83cb0a329e104595a1463ffe0d2127c883a14130a0c1f0fb787b4418a20930a7c8c7b24139217b30fd987ffc1b4a1fd32a488382c1ae60b95060f821e4564230c9049483824d5220b691baf87dbc2ec60d9106898376c17b60b4b0ba5833ac13d61f3b05b582c94124a09731500834e43f0a0de311f95aa4610da0c6d05ba8364c15a608b30522838ec16960ceb04f588e8aa9231fb30479833cc6f5d789186ba85b7410d96891860087ffc12da52212a709ef84111262110f9a98c442dfe09ff065b85c3c3d5e175f049f9e2041b0a0c2d288858c46f2220b710b648281c10f60a870fd999044b0820e8b04795e4463f664ca12870823cc15ba68e0a888c2dc42d920c07070385eec14f60afb06fd9f3843f660b950479833cc2f6637af06e985f4c76f5621186139528414f60b71070385b22982317b304b98d42464b96411b7f082e5499420b710b648301c1c0e17bb053d82bec1bf67ce0aff0c7e4c17e56fe1a87082dc42d920a07043d82a1cb9c17be185648301c140e0e070bdd821ec14f60bbb0fbd82bec2f8e0a8705d38365c1bf60c2734f087cd2b3c31f711edd5a786180209bd0fd987dc495c20e8b047987b743ed253a10481824cc2f860bc30fca87e447cfe0cc0a570c3004b9c20b95265087e04f9c31f9126c0573863f6608f3287087b747ca954e1844b8dc3c2f760889060382b22d1c30c010444827b4a50150e1860087eccad420ac906038281c1c0e09070bdd821ec14f60e7b05dd87dec3e8e0ac70be387e9c14ce09e7044b82a1c124e0ba7070b8365c2ece17e70660823cc19e65e61363087ffc13fe4260bf30c2cb4495d5e618bd987ffc3d4609a30b7f892bca0c2082d07068204c2fb60cad04658396c2e3942618fff9d1842ebe6c61925782cb4a0c1746184de90e84a0c21f710f6e94e8412060c0d071e87fb2a0c30add125782af49f425fa18fb887da2df4317a1049853e8613920a691edd85bb4a742247b0469839b4141616cd067a54e8664221f53073650e863ffe0e0d0ffa87fb4195a1f710f6e85c743ed20a5b072d82d2c11961f3b0bed85ecc12e60d852750838f2dd430b75048153a864476) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171304498367c15de176306ac8344c2e8a2ead05ed591e63d92175b046d82d2c1196081b06558c14460d160798f64919c456426ab90489824a41bb61fdb066882d2c19960e6b0bb58386c140a09d505f282ee28773289504585f6e661b60de307095b6e684d268c93adcc376c2fb60b4b046585d6cb373086b2b9c5a6e6165a1fdea4dcc20043d920d110b8885f3283730ddb05ed82d2c2e96099b0bad87a6c179a16f5047e8398c7b416ab9856a8c14442aa0912a95ccb2743f6562b9872287e1285731f2b065582d2c119617ab0fa58236cae7164b997ed8cf92897309c90f8382d1c3d520d9504e882212a1731fff2b9c9fce281731fff3f9cc374c64f608b312e79e4e492715739b93499ce6137238bb3d9cc2004137233653f3452ce610020b25056187a84121143398f64836a417520b4cb69cc7caca7b20b4b382c554e6dfb216c8b29cc20cc8a731ee335405e4e6edb20c533c1c85c72927308010fc293b641c4a16a104845f8e610021ec9055a85ad417ee1ee304898376c16961f2b04cd824a42fba09cca91cc7a94737a17b30bd5821ac169608cb04f585f6c5cba0e24a21cc2e143ddd783986ed85f6c169608cb06a585d6c10d639f5047e97f66147209b8b7ecc272476762e4ebbecc20ac676a16cb0671820ec12255bd990208b8247c154bd986cc82e642d7153d98f95832ac169608cb06ed8236c75754dd98671823f2ebb308010f6485ecc13020d810b5887ac483b20b0b04858342cb9e141d994d68376c169609eb276cc3254124976d98529822caadb30e0706539fda28db30c07050385eec10f61ea705d3822b414d962d986de8340c1b0a0c4b04de87eccbcb275590b6987f4c1c1e54e129108240c5f020ddb05a5827ac3e7634410679823cc107a7b59047b85f6460417b5985f182e54467a0b8b0bdd87e5c180e087b0b6482b243f76170714c75d5662f66495914208344c12e60b032c2887cea92b30ddb0bed82d2c119621fd069d822cabcb30dd3064a8249413d60b4b06ed838ec1a260b0304595a96611b25459062994a64118a0b4b0f7587cec2e963441049d9aa82a8b3284104f282f6c5d5a4858ac2cc2f6c5f5e0bf2a42cd81641689705986ed8be02a0b30d85202c5816619061f44a02cd9e6418ee49991a7b836f410ca3636abccc9b54f3316799a5cc9166418961ea538748d1da9733178b16008d3dca9c20dbd0fd28383c64ae3f7712ae82acc5b160e3aa2ccc36f48d317999863b9c664c3324999866a955a2e3330e49046a83522c333092b069582cac169608cb066585d6c2fb60c9b152f51a66b532082d354c56a6618964a98b54cc7a94f9314a998fd28d8dae5331fb5184454a662dd60ddb186a82312f93368e9074c9dda414f60c7b07038329c2dce0c4b3b0c828d49a3208fd0bad8236c169608cb071d832ecfad20c65057b82acc2d661f9321b456c66137a5a69298c9ba841899531986008ec34b4d2177504268203419814d1985999e46418ca0af7228cc23644cf97919863b8d9cc190616b3071d85cec169616cb04f585cac636e22f706a45d866add20c77360c8352412560b2b0b9582d2c199616cb0bad831ac2e7639f1047e5b0661cc226d5060794da4137a17b306818240c761a17b507319c7a4169609eb39f4977a410d60c6b04658332c2fb60b3b060982acc2d66090b10fe5cfa61572268910fe88dcc636e39c2aef4ce6f411b21759057b85ddc7eea08152e3487cd42e2a0a24a4f4c374c43f971e98bd98376c1c760c13055985acc12160c8305c98a3caadd37f690607933a41cc216c928c482bc41c1e2587057b8fdd4ebe20d590b728df7299d30a2d107b8bfc47ace3f08a274cd10412161f0b04925a3a61b7a0c4b31b45c3a6147217d316db8c78415657f69acb485b2415921f712a785dda613921fb30f8385d9c152e27a10b5e85d743eba7168a9b4c30b441ed636986168d3da86d30dd31a205f5a6185a25f6aeb4c5fd43fea09030fba83302aad31ed51eca87cec63e22e4aacb4c30042fc20c1106605c5a66f421ea8a8b4c5d6412c60e82a0b4c2d8c2ef17e69861c85e02bcd317b3073985adc111e276510aa8c1428cd30be1040883302b4d33a3504de5a9a63e2a17d91cdb5c9a610020d61047085e0284d3367f06b18a45ab8d30b2d158a5b1a6b5e277a904168bd8414f60c7b070385b2415927fa904e48af6c3e6a2a8d146e5fea6139217e938f887aa29f53083905615dea618960cad3f5492ea4185e0a5f20d48257a9753080134d483664173217990fcc8355c1cee0daf043785cbc115e0a1d134e87d545d3969a9b0c4946a41b0a58a8a8d4c5f7c143a083ea0d4c2874c3117ea98600827243f6652212a708ffdca3120c07070385eec14f60b07074387e9c2f2e176717b087aa42e120c3d1c2682af41432175d3f64823cab1530c0104e487e94af921ea9058385c1c3e0e08870bdd821ec14f60d7b0f7d8301c104e0d6704038351c3f8e0e67063d83a5c2d920ac928c482bc419e249892cc48e204198230cf05d0928a4137e089f0fe99d0a4dc521f34af14c7f6c12256e298bd987ecce6e23d7b048a822cc11e61f9307059e9c294530a1d059b8383c193e742936149ddc43e696c29ba149c0a412617429afb887e54a2e20e0b055e919c414ba09e52c645c0a63e6a08f90b8287fbc6e423b510bec8e7d4ef933ee10bed55f2618021fb304748ecec14f60d8705e385d9c152e085717b0985c415ca0dd53964948847fee1709061e9462414320abd060385d742f7608f30fd39fb26ad9216d104188330419e25ac8ab64c26f41c660b8b06e187fb2b59309bd0481823d46df572c9a4c496624ce9222dd040a824541c162aaf052e91324b192089ea264c2874193e58c9a8649a3261a2648c984898358c535d50c98bd98376c17b60b4b0ba587cec3d76097306b197f82ce931ec90bd99f124143a176f059b8383c2ec60d1306ed82f6c2fb60b4b0ba58232c3e560e6b0f9d82dac3d36092905c885de43ef217b906f19a924162a0c9f067985d7415b2) (ReplayFast.packedGroup 6 0x1fd10748826447ae95795b934826e4c72a0db8bdcac38143ff239c10bac82ee2e72b1f593f3454e5614224644b1cac2004169217490b5085f042f014d9584009065419aa16d51eca87cec169617ab0f8d986545db65414b0cad2f641001419584009ea54a82a0d9905cc836143d4a17b3348a85ae2f52b08010bd9832d4156a088d06c287c6c11363ba705a58232c3e7617db100b8344ac92b080106cc82e64737a0d853f0a5225610027315065a82ad42f3e098d0f8d82d2c3e763d9506c296c52ce2b17b306b185bcc1a995b158bd98b994402e3ba6b98ac2004bc2a0d9905cc830bc8a2a16d51eca87cec169617ab0f5c514562f660d850f5c9a4562f56086b05a58232c3e7617db2ce25f8563f4a3b1caf0ac7ffca82a170f0baf948543f6a098d0f8d82d2c3e763d9506c29ca62a42b7c1506c297a94a7497c158fc58212c2daa58e4a60ac301c110e7264aa0ac361410021ec932f2832c4156216b10f58828a414ae09770f7b85fdc1a1e0c8f06c783804af320a993ef283984e7ca0cd537d25cf96e5325ea5074685bd468ed7de5b73282a9418ca0af70625914647d6d65e58f6485eccc9ca275b29728398c3f6a088d1cfa85b8415c271a506a582d943eca0b4b06e5835ac2d360ddb0509896d43d9a7064a972ce7d41a960acb05a585b2c1bb60adb047e8312c42f564e5b0b28335496ca5764ac72c20042f66097336d287cec19760b4b046587c6c11b6098d2c3283a32aecb6579047e89e9c153616cb053597f6296cb1fb504c687c6c15360b4b0b658352c14d67b38a6b2c7c6c11360c9b05a58232c1996175b0bed82cec11fa3331048958596a74a1f1b10558226abccb245516005b996133a5058a732c8584527976658fae884f2accb1efb06fd85eec14f60b070703954e294cb0e6324f85c996133a5538a932ca4943df56265853d8381ca3117c658723912e41c2a0c510f7c5d1962d92328f10a75919610021ec904048d0c2b0cb0875047e827d42f0170658f648398c6d023da1043485e42bf4b0bc107415be96189665053082883daaf4b47a51cfa96e928f4b367f05318a45ab74b080104c68cd9c1d1973a5b2829d692a74b080104c683a343f6a087539525b696522e0d6332d25d696c20a6579047e596962f661f4b1c3a8ff9c11960ce3112b5c696131a088d1cfa8e1d416863fe6af52c5ecc3e36089b1dd382d2c1196175b0f9d85f6cd54b0d13073195492e54b1ef5315254a96c4e26c68b152c5bd4630142a5840087b243ffe0c81054083a041c220911068882c442e220e29062b82d5c17ae0c370f9b832dc3d6e17b7050082f2410520d852c9251c96c4e277a8bd92cd1743e6209d11e0652c9613d60deb05a585d2c1bb61f5b045d8caeada4b0de315d88974464ad5525847e8338c7db1452586b19df6412e55925aac2839849c8a0e990bd99d894103a0c4b0fd28b2bc10e6289ebb12c312cd44a0b351600996146c964c24b512d9614c78a7c250f708395cd04a2586be12c24dc3f4a682520125309615ae4425047e959142eb54425841c85b8c531a0912b412c2e1455ea0ad72d6296f64982140259a40829ec2dce09bd3464925141bb60943057182d2c1206099b05ba82f3415ea3094b1e2c5ecc154a0a3524e2823f42eb608db05a58232c1bb60cbb2ce2c344c402e0912a4e2c26f4128672c5072b87b84126e3481053d85b9c12060b75184a82bd415c63f48ad62c2f9482d20b63150e5cb1617120c650f6b828e42fa67f453a6282d2cc68974c58bd987ffc2d36095b06ed838ec1a26327b04599db642e1a0af329a25fd162f661fff31a282d2c1236169b04ad8376c1c760d1304599db6415e63a7ca9a2c3574169963458715827ac3db61f3b2a6885ecc12e62a87064a8338cb9e20b250bb692ce2928b08fd107b85d6c1696091b0b4d8376c91924084a722c36f41a067a44ab22c2d2c1bb63640a322d89c4b5e17a45874c98914103a0c4b0fd28e0dc5ead6245873190114f08a0d1305ed85d2c16d64445157a99e12888b175905bc5e1162eaa3d9533c287cec55ea0b4b06b585de2808b22891ed087ed42d36281f05a587cec7b29678584de8d20414f60ca70b738240c18960d1305ed85d2c3d363da1049b8ec342f6a174caac2c7a94fd09658591449c6141ac60d1306ed889dc8371718594d7906e496016185853d831eceff17e85ae428f6543e7608bb065d82d2c2e9608cb0bd585a6c1b3608db04dc836e4f90a7205047e5f2163e065d04ae42dec14d10a17ab043582d2c1196175b0bed885ec11f9688584dc828e468ed7085907b85d0c1186315ca042c7d34503e0aad04ba5bc1618020a971b25829ec10220be112f85ec16da0a0d1305ed85f6c2e9608cb0f4d821ac1b725d05854185d32da0b1f0306dc9d4162f56357b043559416920a0d131f8485f6c15062188a482c5c0c3e06327104c658416bc0a0b430ba189182bc0b09131dd385f6c1d1a08cb06618bb828c0b0d1304899f3e416c6170b1ac65c8161986174305e6588163d9217b337fc838a4176e780506898244cf9f20b631e335e0161bb617db05a58232c1336175b0435823f41372174324dc5bfe6cbf273f936fc5dfe618020de12efc59fe63d920dcd1da88cc1c15a209e904ea5cfe62ec60d130bed8232c1a7646a0aefcc7f8419816df997f2937e61bb657791ef0557e614f67768b2fcc20043d9217b30b5887ac41452098f357c85d6c3eb608db05a585d2c11960ddb06f5832ec1a26091305b1913a2d5f308fd3e7c85f6c1196086b2fec50be6ebb23440be7cc5ecc1a26091305b185d0c19c63954b27cc7b242f6608fd067185d0c137217ab043582d2c11961f3b050d825cc16ca176504ea55de610020ddb0bed82d2c11960d4b0435826e41b720e39146a50de610d633651c08575e612c617591c70535e61a26091304b18e702caf308010bad82b6c169616cb0bd587c6c1596617984dc83a34409e2634af3cce70411fa0913041c9df22acf3176306a6599e61bb617db05a58232c2eb6086b36385c9e62f66))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e75384282f6c737a09b90ba587b0417560d1b0f4d9fcb2ed5b08010bd9830b4d41a5bf51d8e8e1bc9cea4a6506ed82f6c3fb60b4b0ba58332c2eb60bab068d87a6c1ab60e1b17ea99cb4172616f338428e6f43d827f2d8bc08276412ea0b210466829e4da49672d840087b248a5a467104418320c1d2a16b91e8685b04563e08cd05d489c1c13a9752d9e669dda2aa5b16b30616939d28a5b233117825e4b63fba1fccac96c5ecc2e261f13053985afc10fe0b2d351683614cb9a178505778312c3e660d3b046585f6c4d696a2d8552828d41b0a4fcd0730990b42d9e0c4b0f99838ec16960d4b3934590b618ca0d9f197a8312c123e2b5b0f5e87d742eba4e65061682bbc2dca7278a7e6c200418961f33071d82cec2e760b4b066585b2c1a961f2b063585caccaea16cf063292d341b3d75cdb8aa95736abf20c7ab2e6c312c3e661fa5071d82cec2e760b4b066585b2c1a961f2b063585caccaea53950b6755b362f6668cd0b8982edc131e1ea506c28312c2d660e3b059d82d2c19960d4b06358326c73ea080105168813ca3ea1780b466c5eccfc9a1ea304d185adc111e0d8523a68e7d41a960b4b06ed828b41425474d8f5297532f69b0801063287a7c969b444d06dc5cd361bb617db05a58232c1a96500caea6c2004145a0a1306ed85f6c169608cb06a5821ac11366178a4a6d853470220c551b1a5853616b224e130fa5f9363ffe7c8d065b85c3c2ebe0d853c265993610721fd9047e9543466b2175aa526c5acc1566584d1f5e82c0c12e6090b06095b1362fa649e8a626c31ac4afa0ccb0fc988c32889b739504dc5e1363d4a4b8cac26c5ecc2f56086b05a58232c2eb617db1f5e8afcc11f96f8d84e4831ec781a0a7b06948beb28f1b20bb181d8bc02b71b0c0105d08cb82971b538d34c65ce36ce1a628ca9c6c28b4542e39f52bd282b2c7fce16cb05718db52ab1b77f913c75963613720db91fe0820e4aa19698dae468f6543e760cbb05a58232c3e361f4b046d828b41d1a5ba5137359a3610021ec9055885ac43d620c8f06c783804f931628d85169b43478ad7c8da77a98832b91b0a2d39d25b23610020e3b059d9c23416960ccb0bc085d6c18d60c9b2afa5c2361c760b3b05a58332c2eb60c6b3e06823f29e1b470d05658bac45da9670d85168da1a8e1b0d4b056582d2c2d960ddb071d82b6c156616b31f5e82c0c50616d0d86de85bd49aca0e8caa86c200416b2175918c05e436170a279d05e75a4366ba23d94a486c312c8d422cb1071d85cec6c120b4b0b658352c3e56172b182882d24c8ca1f1d06bf5a836185a28ab36da5c836180221db04e4588361c5a5414a106c32e411497c0d871c826e2b81b0b351600949942e61740d862599032a81b7ff53206c30b4db4a68c906ed85f6c169608cb2806c7cac1a56086b32ba5ffd63daa3d950f9d832ec169608cb049585eac3e965794adfac30b4d1916bf586169a7c297eb2b5b0f6887af4ecca1f30a1fac328c17197df58600826f43fc60c971ab59bc12abeb080119b2836e4137208fd0fe08330c151971f5871692252a3eb0a2d1007587d61002177905e0835e2bdeb0815057c5bbd6c8ca0b48a77ac28b4854976f59c3785acaadeb17b3193e8d6f43d9217b3071d824ec1a76173b05a585d2c119616cb0f95833ac13d61ebb050d85cac60a24f7504b9832541ba609d50f72824a417e20949315c824929eeb1ec90fc9827941ac60bf304ae8c93ab6eb0e2d06075add68aea6c34a5bac352c15960b4b0b6585eac15b60db904dc935d611b238bababac8b9456ea4054b2bacc144af294575849a8b00467ca0ac913ed8225ae2eb09c90fd987c1c2ece2541042e8317411794e758bd9838ec1a760b4b046585d6c3e7617db35528244ae4eb08010fec820e42f0208fd04e08214ca2d14c75840085f642d722f0f0f608b602f0eb0c0104de83134bad2084cb83ac3974a191507586a582b2c169616cb0bd58376c15b6347506dc55ed65baa47b4b3dac2e1446b547b59d6a94ed2f76b172b2bca56ed65fc22b2134da93ad4731953b59aca8f654baf25e78bedac5e8419815db5868e9b6d62d66179304298b2baab6b0a532cda596d6139216bd0ff48d432b36b70b52a5a5a6d656ea0acb10ea8dc82a36b0a0d0bc6586d62f66238504898344c19c623d4a75ac7b2462820b51255a8f754486a30c91f20824a2956b08010f648236c15b608cb0b65832ac159609291f2085e02a96b17b306ed85f6c169608cb0f9d834ecfee170b586ed82f6c2fb61fdb05a585d2c11960ccb0f9587bac1a760e1b1d07822cab66b1f2b186e82d2c46b973358f649f0d4fc6a3d950f9d822ec2d760b4b0ba585b2c2d360d9b055585e145c6a0d6f0bb1959e42e9a0869291a5f8d63d921785171a835bc2ec60b2306898a07c1bb60b9105a587cac133652358494988d61bc60cd105e65f0d6e7aa5c35ba1a8253ad86b0b2d325c947c2e86b0b23062587e94906a5035050895f542fbd4835840e85e7491115035a32291c92c06b17b304cd8366c1696174b06ed822ecb38957d58730895d4113608cb0bed8344c1ac66dd4b9eada7542fbe0b1d2eea50f5610ca0d232444577562e464d94b6eac5ecc2e4625750f8d8aa2c774d45d58fd985d9c152e238cb4eac3834165a0c4b04329dd54103a0e1d041f894f4e2aa2b15195582c8ce1aa6cd505a58376c1a2609130bb18378c1ade0bef1aa58b6aad9ab17b304cd87cec12e67e390f71826a4179a213d04a887cc2e1ab1fb306798358c11e6281f041e83244877216bcbbaad0d541ac60b23068982f6c2fb6174b046587a6c1a7667150b5950d5684aa083f064e894f4e2aa3481053d8331c2e4e0ca704d385e9c2dce5154b8aad19a4180151558bd98ac5465560b23312a8378c12260ddb0bed82d2c1196099b0f9d834ec139a0973068582acac4ab365b05f750956a8aa1f3b05a5838ec16462e8cba2ac257417e554558bd9825cc13a60ddd2550833b4173608cb062d54156a5722f60b02ac378c17994055840087b242fa2) (ReplayFast.packedGroup 6 0x9b93821823f4bcf242f905718330c15a208733c965c10ebaf23f751955946742fb208f6afc1c2e2413c272832dfa8376c2fb60b4b046585d6c10d609b92cc1836e2a7071ecb04e582d2c1196175b0f9d85f6c12260d1306b18398c9bb23440acc1c31949aea0af6a4c1c352c15960b4b0b658376c15b6272aaf41c24d458020897054b83a5c2f760a7b06bd93052b50709eb0f9d93b6468817283a6419720c180e17bb044b9920ab90767ad2f329c9929907088706bd83a5cc9072c0133d65120e987a178b0fea824d4166a2c0104a58292c112e0a97074b85eec14f60d7b060387c9c1bce0c7b0443830b4e6054b0385348ff6ae60717b3270185c4c3e260a7304c7829bc2d7e1f33071d82d2c3e5656cd0fd2821fce2aa4afd05968d92c2d9e091f182883a14c2794e03840087b24b8060ab10b5887ac4145209770bfb8223c1c0250592b669c554181d5c038bd99eff43d4609a3073985ebc3e7e081306ed85f6c169608cb06a587cac1a56086b2b6685efce2aa4afd0667821941b0a6574bdfec361489fa53fd2b669a6e4cb7953fdaf7e95b343e5e0b2d3efa85f3c6e422b2110c6987f43f4a7e153d1e995d4edea084f1bf2820bac3fb0a110fd28c42c109d5efda37e9c554d19a77f905a787e94ed7946fdb97e82e24ad9a577d257ec2cb4d6e972fdb27e95b34169e0b2d3efa9acf47af60c4f0fd29dab42d6564fd8fd29d03289fb0e2f0fcf9fdf4ad9a0a4f052f82194165a7df534ce5fdf6e4ca0e612cb48297c3f4a407cabbec7cbce4ca0b4ea3bedeaf4b4f97b7d840087b241caa0b5534be85e0411a20e05059c8268411fa1fcd0574824a417520b91046682a0c5109697d840087b243ffe0d91144285b643f8208fd046682ea42e320ae9067487f3419860e04ad3edb69498fa1ed51eca87cec2d760b4b0b6587f2c15564054a63ec5ecca17a22e5323ec7cac15566d3905a585b2c1bb616bb151d541f650820a632c2c501f6caf264bd32829b23411fa6d3d055955ef610360e1b05a58332c2eb61fdb26bc52ef61a961f4b05658a45c169608cb0b658376c19760adb30da556f618ca67acb2dec3004137a1fe304da836d43dfa17fd21fa87f7ac37b1f3b065d82d2c119617ab0fa5998f2ed7b4f0d1d8e9e8f4b66a6574bd5edb69456e95abd8f6485ecc13aa0895064a824a412e6095d1dd4572f62e5616cb0b9d82acc8c7a16b2b25ec352c15960b4b0b6587c6c1bb60adb152f542f62f666da53d9e82d2c3f960ddb202a8344c15566d3906b18f742f67b1f2b0f9d9f0f2d67b0d4b0fa582b2c7fce0b4b046585b2c1bb62616b69ec350c118677c90489554f6184e176713d085af413921fb3282a8bd841b16371cb09ec38ec1676173b05a58332c2d960d4b06359eed2cc7b08db339c518f62fa621c2bd1ec24ac2e563cf305a585b2c2e7616b311b9887f2f87b17b3202a914944ea94c3d860082f44ad9a5b5d0460825dc1c5e17af0537835043e5e0b2d0f5283614a81a084f050897b7497ba17cf33da83194105e0c4b248e52f76100209f93cee83194105e0c4b2786931343e2a17d91cde826e43d82711cbceeccf94580e2fdb04e48dfcc427a0be90f985077616960ddb2dfa57b7610020b850bc285f3c1b9e70dd2dfa825547b2a1f3b045d832ec1576359505a585d2c11960ccb0bd587dac3e9608db04b585f64737a0b5913939ee52e1bb0ddb0bed82d2c11960d4b0bad821ac5faa1f150bec8e6f416b20d59195a56d763d924d5d051485fdc111e098f060782cb43f4a0d85334653576180209bd2c9692174136a0db50fcf87cfc148269b90fef939741a9e17a506c295032dcbb0c2d2bda5397613920a110bc68c2543e4e08a7065382a9c146a17850bdd821ec14f60e7b05838225c19f60dfb0bb389e84120e16bd0b64825a440a9485da30e82a94146a4d1d05968312ce93a779d354e53e7696da3640bbcec3614eb9a3f0f1955829ec18f617270653830b45156799d05c483194f0120b1f066585acc15660c53066d88772f33b0a4f28ce9a67613de375525b68244aa33b0c010fd98ad6c97ea1ebd0b5e833042eba17751b32823cc761a083d05065aa761b0a529ca54ec358c13ca28cea94ed6fd4185a28ab06ed8c9ec2d660b4b36265d2762f6609a3073987ecc1b0a276506ed85f6ce69a0b4b04658333c1a96176b0435834ec14227b4d19558ba341cfe4c75050f8ad6ce63b1ebd0b5e85d747fc9431d84dc836e418720a393a805347614be17bf062583614c81a0b4f06328227c923b0c2d30585c4762f0217212dfa8376c2fb60b4b0465827ac1a760a2504a285aca8c3b1ea506c29f7b2b43b082d350ed6fd4db4a721d86ed85f6c169608cb3e0ec5d6c10d66738b60ec5d6c11b60b4b0465824ac2f560cab32ba5607611b62fd4b40ec352c3e960acb1d9a82d2c119616cb042a82fe41ad60cbb056d8e6d2cfdb0ddb0bed82d2c1196175b04358bf52e7db08010590822843f9943edaebc937e2fbdb48ed052f85efc18964f0d2cf6557b6152a1fdcb2f6c2004138216c10466567b62f6674ed04168ec74e81a6a0d2532939d4d1920b4f0b5982f6c3fb6386f0ba58332c3d360d5b070d973b41cc2503505c2936b42fdd5ced86dc826e419067084ba76d9034169e6bf504df894f4eed277f93132523b6165a5f6cb876c31ec14f6505517b082e5449395f6dbae6915b411be0c4b23b699ed413dd476d84fc935b496da37551abe52db61bb617db29b6c2d2c11960d4b0bad821ace4d22fd4a6b6de024199637550fed8d5f28adb0c4b39365e5b62f66176306b18398c17720973047e820e47c997e6d86f1830b4b7ea3fe71d6a8376c2fb653b505a58232c2ed6086b263a5c9b62f6657ad0f518268c17460bbd063e89d941bb60bdb0bed9cd341696174b04658333c1a96176b05b5821ac8c8a17851f1a823bc98ea494cabd6d3c34b75967adbbb4829ec18f656d8add6d54b4ed5a5dad05c491914185a386f3a96910e2bb5b67b532068313a9b5b672d05c985bcccb5b0801061696fd4763a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2d14559260c1bb60bdb0bed87f6cbe264b253c98980d41696174b04658332c17960e2b0b55833ac2f36175b0f6d87cec13760a2b0f4d87e6c2db61ebb04358386cdce555738fff8233c18ca169f333c99c8ce2c54973869a9f9cc82e67eb32ed9505ce170a081ebf39c7ffc170a0c1eb739d36cc13aa48730f9685eccd4e629af285c825cad4e717b30fff8358c13ca17e51eae87bcc1be608b30be9823f488e65d530b8e511ce10020a7506d69f6cc1d054873840087b242f666bf53cd9825cc1ac617e50f79837cc125208b305ee82f4c11da0de9047e87d442f020e752fd282332fb6717c104b8576ce890650933799536ce16aa22e52ea994a74c96659b2bcd9c274c8a7159b38bd987ffc2e3a41b314d7902e412e541b386b19258afd67081d35fa9ce34ad6676b384ce8c8aaad671fff05df8227414fd7ab38fff87f8c14fe0c1f2b328ffdca3120c07070385eec14f60b070b5385cb44d5964b38fe983074ca72495938b182b8c1bea1f85267882494660e176d0fe65bcce10021ec92a1982ac42d621eb105148223c131e0e010607914cc145a5933136a984cc964a2477047e828e42fa62db6a299d7a0c163a0c76ac99d2c94163a0c773099978ccdc656133b16c83194d4b20af6af19db4f46eed6e338bd9823f4c526175b046d836e4169608cb06d585bac1bb60cbb068990be415e609f305b18e02c13b1743386ec82482a8671ec90bd996e4cc7a60b650bb28237c3dbe17c906148297c17a24bd305a585d6cf7a60ccb33e9c7f6c145a272abde9c7ffc13560e1b157252f4e3ffe1eab040d8ab92c7a717b3336985c4c3e26087f0b6797a0cd3a665d39cfa8352c16960e3b23505a74e100256d306328367c11660e3b059d82d2c19960d4b063592d32ada76493295259b4e2f66755321a987a8c1b460bbd063e89d94199e629306ed82f6c2fb60b4b0ba58232c1a961e9b1cfa9ed341b720a2d2f4199a4c7c6a52a4a069d9fb489c57f53846c8314c1d0608b305318e872aea717b30be9828e411660ac30fc988dea96a717b321f6975e48c0a6204a1a9c28b4faa76b3d2ea9ce7d4daa7721d2dfa5354ecfda3b50baa9c5efc169e5e8322a9de94c18ca089f06168f5ecb7ea71633f899db6414a60b5506e99c1d4a969765386f18244c1bb670630bed5e94ea54a0b850bf7830b4b76a37210bc282dbc75aa53b526bc8376c17b617db05a585d2c11960e6b0bb58266c16b61edb0f9d826ec2db609cb04358396c3ffe0de33b519c28ce4ea171cadc9d524c163a17bf052f94e4e185a6db8b1c9c5d8c87da0d12bec9d164ca0ea46933d9c9d64e10d608cb0bed96fd28b270dbd24c98244c7fce75b8a4c9c5d0c137217ab043582d2c11961f2b0bad85f6c60a236ad327c59a4e9fc60800a349c23f483ba175aad49c352c7fce317505a585d0c54c962938bd5821ac169608cb0bad85f6c4eca08fcaa49c2c7410fd6493909a85e1476a20aef0bed8232c10d62194a849c38348125609398289edf281270d8535895fc4eb6265bf4af89d91f42f656f138f6485ecc10aa0a95074a824a4e8aa0972ad89d56d4e2c56b138bd99e78c12fa1ea304d18368c1746088f05de831f44eca0ddb05ed85f6c1696174b04658352c2ed6099b05b58346c3d36086b059699f8cab9a0c2d3109828d47c6a1785047792534e4d267ad06675884e10023f0f053d85c9c194e601306679b0d4f69a4c75050f8ad6c3d7a16bd052e827749145601384009c9a41b727b23050f93f8e70220bc10fe085d32cfc70801059a8b0047e1e0897053d85eec18f60e070f7d830b48aea08b1066783244e4d240851bc785d32f3c70bd1257191a84165a0d3b046585f6c185a091306f18247c426a376b37828fc3c14f60c7b0b938329ca3394ae3a5919658c126a0b3516008225c152e17bb053d8301c18f60c2d24715138e1a26204107318358c982148e3a4c19fd8c165a6f0534ce93e8afec75bf5301a9e4c41bb60bdb0bed82d2c2e9608cb073585dac2eb61edb0f9d826ec2db6086b2b9c832b43ffe171d3b5182cb4de0a4afd06275658e185a0b2d2d315258e1cba2c10b8b1c5ecc3ffe79312dfa85c741bb61fd305a5822cc3e761f9304b9832548a715a63ba31838749f3a6db904f78257ceed2253d2e31c29ec2e4e0ca73d915d18e195a7769053d831ec2e4e0ca73d9193e8cbf45706385a58232c2ed6175b04359ac8abf474983273a99e8a9f4778091baa8332cbc5167a38fff9e4c42e3a5bf5301a8376c17b617db05a585d2c11960e6b0bb585d6c3db61f3b04dd85b6c10d676a30627956f43dde1fd304598314c3f2608fd14d7837d46f6d76a384008378cf2da2fd526519cfb42f021ec104e08e6f4107208fd074185ccc7e4221fca651c35b41bba0b6d27d4925628947080117ea8378cf2da48a3b9f695c8ae14708010fff8e6f43d8209e105909cfb4f72a26012af655c8ecbda1780b391c294c8e474a9d2a5a5ec8e170a6f0528ce5ac8e98ea6738a591c20043d920ab10b5887ac414520e010b80837243f920b2d0616826f42f661fff29c197e0c18ee0e1d068e8383c4a7a49c30fea82cd458020a4b1f878225cfbea0a7b0bdd823dc194e17a70b7387bec42420de32dfa980d4f0ea08b10f988376c17b60c9104a882d2c2e960e6b0bb582d6c2eb61f3b068d87a6cf2da43c306de8340c17ea09030fe68ec343fba17b5043988d92878709bd047e825d4128608cd04818297416ea0d83125087eb42dda178ca4e1ddda414f61727065385b9c964a5bf5301a9990c1bb60bdb0bed87f6c18920b4b0ba58232c19960bcb05ad85d6c3db61f3b05d582dac3dd616db0f5d821ac1c3660c3051a8caaca33a6a69047b5830e137a6b4306818398cbbd20903055c8ec342f6a0e8305c985cccb5056b4384de85ecc3ffe08fd217c8250c15c6087306b18240c3fba0b750bc682bd43f9a09cd0568820e42d720ac317b885ccc13aa1f4505f9837e413b2094d0bbc5990e2f661fff2dfa980d41bb617db05a58232c17960b5b0bad87cec10d6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f070bb39736abfb70d2322415bf6e2e4652daa7edc5a8c191e0baf066f85ffcf7b70c4b06919af6edb4a1fa52ea95cf6e13921f7106788a63c3d52720d050c5b76eebb655db2f415d76eb3b655db856f8377c1abe0d232b6d5676e3f6608f324edd8614152d71db845a830dc1a5e0c5f071f822fc187e0d23050e9120aadb70a1d3e4659b6e2d6e0bb721525eb6e189663d2ad6dc27243e921f711c92837b2a5b70bd12b6691e6c1cc268daae6dcf99415796cdb84e487ecc1ae6175d22ea830f43d520d152fd05a36e3d4a7f5b3c048312c19960cdb33e95fd6e137a1fb33aad8300c2f461fa304318323c159e77f90625831ec14f60e2d2d499ce6c19de17853e329354c1c3d755b840087b24ef360ab10b5887ac412ee0c77062582874eff20e0f05dd831ec4a7a17bb053d820b41c620a3106188311c108e5bf506ed85f6c169608cb0bad87cec10d609b906dc82564b306405b04fc979e410f21759352c85ddcbdea0af6a02dc23dc76ee0cf3217c979646881779bb3cd95e6ec37a3d94b3cdc28b4d439479ba9cd825dc1c5e0c4b25cdc7e9486a5739ba5de92a6aa7371fa536cd8323c19be0c4b21a95b66e18966f32a6cdc2c74d199759b84de87ecc16260c93054983a4c132617b706c7831bc13be0abf05ff85bf417fa0b73394d831fc18960d233d4dc3694145a0d853ea952a6e73ea4b52b94dc27241c1a548b0f679b1ac1be20b23298d87c9c194e17bb053d82bec160e0dfb0bb39fc6c8a561ea9059a89c32fe370c0104e4834a4b6360ba12dc6834c4166a0b690f5e56c6e7bca0d31045882e141ba1531b84e49e7ac94360d29288d9b86c2faa0a3505c29646c2f760d67141d5646e3ff617870563908341d11511b86008218490d6084d330d9b86e5e022fdb053d85e9c9f15661b8ff1828d413660ca3383582f9a943709c90ff1925ace0360be90ff485af42ece1f67053d839ec17ce171705fd87cc4146a09b306515c06e180209c90f5482c1c2e0e1f070bdd821ec14f608fb0f7d8359c100e0c7b0b5e87af4ebd61f81043082e84b71a178d069885e14d0d575eb86008262419821eed1b325e7ae13921fe30bc582cd412960865297585eec3df60da706f387cc411620be9257587aa43e0e0a7b063d9e82a95d709c9053493e2aa5d70c0104e482eec160e60eb0f54993ac19823de53e65593ae18021fe3043096e34109a0dfb053d82f9c194560eb840087b24139208e905f487cc41bf60a7b05f3995ac1a420a8905bf838745d1a5cbd071d82d2c1a961f2b0bc08c14412521fb104a4595ae18021fe306608328c2eea0c4ca4b5c300413920c4d042682184b4d617bb06b385af43fd21eed0f54826246be21706ad35c300413920bbb05838349c19821ea923a58288475c16c6bb03582a14170a1785068f85bbc2f4a0b23372e5a1ae159a0e50a435c5c5ce0d70a7b0bb38a0eac0d709c92f5582eec3f760c7b0bdd821ec14f61efb0f938369c164e08670f838bc043e6208b10bc583694eb560b690534831b2eb5709c917d687aa41a3e16d1040c83a1417da0b7f050683874109a0823294e57aae139264cb0bc587f54129608652b15914acc1560b23225587bec2f760b0707439c8343d520a1906c2830f416fe0e1d294e512ae3fc61f3104589c834b41617bb06f38328ac1570c010fc094cac3df609fb0bdd821ec1a4e1fa705d385dd414da1fad364582cf417d9532b8600822c41442082105368369c2f760d270fd39362c7bc9452b860087c9c114e0ca70bdd821ec14f60ba706fd87cc41162720d05108208414d9562b8600827241a5209a9241587c9c194e17bb053d82bec160e1fa70533837ec2ece26ad0f98822c41ba217a105b485fb4ce15482b860087b242f6642cb066082c8c8b961f31045885e843da20c91062885e341a3e16ef061685ed41d0a0de30bb197c4c431a09292eda82a5446ca0873303c5172e3df609fb05fd85eec10f60e7b0fd38299c174e1f6727c587d742f621ef1065e82e7cce9617ed05bf8387418125cbd2b7a82b54129142cb8fc89f32e116209fb043d82e9c2eea1f5d0fd65932e5e020a7b0bfd85c9c194e17a7063382f9ce496478d0625821941646414b2ea58bf6c9f15674b8ffa824f28e9709c90f7d82fec2f760e7b058387d9c3d5216bd061e9f62aba971fe33305827243df60bfb0bdd839ec160e1f670f5485af4187a0b7f06c29afd282970c0104e48387416fe0bed0bf687fd4187a0cc10bba829b45fb608211ac05c92e154a0c2d202582c1c2f761efb0f98822c4b416082306c29b694e4d261bd1eca98e4c81a616ef1a2e8347a8097418b0bdd9c62cef164f8b8fae889eaef1709c90f549362c17f60e7b0fb385af4187a0b7f06c282c8c1c3a740cbec5c30043f020a0d1b325362e180209c90f98822c4e41a08190b688288417da51b4b8c5c27245fb65e8b0f545062e3df60d671d8057a2e18025a8b0fb3839ec17f61f31045882084e4195a8b8ff185af43d7a0c3d3645827c414ca17ad065183132d9170c010fc083884a369548b85c49822c154a0c6505cf8361416460c4b2845c30b4a415608baa0582cd41296690b3e8585b248e1656651e9659c2e127a0cbca385c272417760c7b0bdd829ec3df61f070f9892c0c11617d0b84e48301c1c0e17bb053d837ec3e6208b12dc682fa47bc9690b8ff182b24180e0e07048385eec14f60e7b05dd837ec154e17e73305c7cc411627a0b86519682e18020c4d042682884fb69520ba73a96fd4a53a0bdb38b185d2c14a61ebb23915502ec3e609b30625830b4bfe62c07054282e141a3e0b230fd28dc84eca55ff3acf99dfccebe66df2bbf9c7f8c180e0e07048385eec14f60e7b053385d9c154e17e70b5e8328c93e6084cb6f9c3004e8ca09c8baf9c2c1c3e0e17bb053d87c9cfed159f385dd88284cb6949f384e487fa43dda093cb0f9c27242e2e1f17179d829ec1af6176706838c8eacde709bd0ff1833c42eea16c9236c8241c1cf60aa70bf383134761a0d830651533ce2e1208891ef2553ceb7ea) (ReplayFast.packedGroup 6 0x16b704db8223c151e17af056f87cfc3efe0bff0b7f9705c84f60cceae0bc2a64ad9a081d24c49291cd2760d85285d5e05e13921fff213d9339cf9ce52e72ff3832a4c9ce1f0eaff3d3f9c3e6e7a9aa7f3c7ffcc9ce0cb7055b826bc3ebe0d3f2b6683264103a0a1d06c287e949bce5ae705169111a9bcf1fff063285a7cfaa617b30f8683434161a61bd218e85eac3f560c6b05a585d2c1996175b0f6d85b6c167657533fa9823f2b5cf0a2d3f239309c149a7ab2a973c7ffc119e1f4f32735f39e3ffe0b5f327385d7a99cf1fff068785c3cc9cf78c7074c9bd9c3fae0df704978317c17be0e4f216383614145a707ab7b3c3614d64d4f6784e49659c2f760b0707439cf6caace0abd0bb387d9c14f60e7b070382fec119272a726798aa843d51556784e485d743eba3bad1c075659e180209c904de87ecc16f61efb06038311c1ace1fe7055e85d743eba08f33bd3980ec3d520a7b0b838319c2dce087b06a387e5ce0ce1ed10418833046ebe0cf1068282e2c1c660903047a9d0cae0cf0c010fd9824c410a20cc1044482324175a75a6bbd3c30043f6609d10b849ca9c126208c906c382e1c10a20bad053d839ec19820c670ba39d69e17da0ded064583184190979a785dd87eec18f617bb043d829ec190e09870f8395a9c8baa603b04e88b082ad4f09c90fd9820f4187a08f30f5483144d9b572a7af9383002a54f0c0104e48225c192e0a97074b85eec10f60a7b06bd87bec190e0d6704c3831ec110e77270fae834f43d525f2784e882864aaf60930bb93c300413920abd061e87aa418a226dcb593d8c9c1cae0c77052792e6ac64f49273313832c418ae09f725cd5349e3f660c070703899042f760a7b041e8225c5175492787088295c2fae4b9ab093c5cc4824f1fb30f7d82fec2f760e7b044b87d9ce6396627b0139509cd84e72270bfb87e7c97357227a113838bc1c5a62c6a113d2e6c12ee5b7531635b09e145a66daa613cdc8473ea4d52aa13c26f414060e030bdb8363c13be0a2d216396f1ceb35602784de820b4f2f64bc705018380c1b1e09df3e4682074f8f65bc7873087e94d4394bc7bd6392b1c126a2c010f9e85cf4112e0c97074b85eec10f60d7b06d38219c110e41c730e39af6c1c5e57bab0e3c25dc8af541c78600826f4136a0db505da87bf4e3b6086d2d6d903eaf58f09bd04018300cc58d4ac7be63838bc3f3e62c7b83d90b1e103a7c8cbe63c3004a98e08c13e4682074a5b554c7a26385fdcd7b544c784ce9c1eaf18f0c0f049b82d3c3f7e0a0f0f9787f7c18fe0e5f069b8297c15320d8529a382cd43f4a5e47040e9154ceff20e312ae654d1e185a4947049a8b004112e0a97074b85eec14f60d7b0603831ec110e77f92bbe5251edc8e1fa52f2382074a06a7e4787309a872bc8f76b322415b91e154a0c65044f9191c7af676f4a323c2074de660e613a8290c72948f2c0124ed97a0aa48f081d303d5891e163a43d4a123c254417997c478bd9827541d2a097305b18304c6b6a39c0a223c7ffc2f0a739b0fb75a11e125a477ca423dbbec8bf570478fff825b4a72608cf394382e142f0a0c2d060f87dbcdb4a44e32bde8eb54a76a176306ed82f6c2fb60b4b0ba58232c1cd6176b04cd82d6c16d61e9b06ad85b6c1396086b072d820043ffe0de3385187c8415720839393a85e0411fa171d0b6082704a2d22a0133965ca1ecff608010600826f43ffe0c2d2dfa980d451566b3d06ed82f6c2fb60b4b0ba58232c1cd6176b05ad85d6c3d360d5b0b6d87aec1396086b26fd94884acca1f3104589781c8c0e17f50ffa8240c19820d0305608a8343f220821047e85e043ede16c90571838e4c7260e073851829ec5f5a0c1eaf03c7c9c154e17bb073d82c1c120e558ca303c2004180209bd0bd987ffcf0ea178d0bda82e0c1442090306608250c1a425b8d0f68823f42f020ac9060f8398c86f20cd932f68301c195a0e830b79835742f7609a9390659fee177617bb0603830b4b7ea28ab359e82f6c2e961ebb26fd82b248e1616c8a6fdd55cca53975fb8fff83264a72608cea2fdc3874c27a7a3d278685acc1566579504e982f4c2f560b4b10fe5bbee60a20e1d0f9582d2c1c7616b305598274c17a6343ca57dc2cac14921ff105f885e0412521f590f7282754178a0b44aa7dc206ca6da0a1aa27dc2eec4b6e0ac90b64967cc166a470aa87dc32f42e6a08bca07dc392c5802173d044b85eec180e0da7050b85b243f5a0af105695adee185a7334a5bdd8dec2f3a0a9d04df58dee169e0c9d0ba75f5ee3f4a269caebdc7e3c10ca3edca6bdc274c1d2a447aaabdc214415120cc0a2bddc1ec18ed797ba83d824dab2f76b3d34bdce7d43d4a77bab8bddacf4e4d26e7ab0bdc3004139209b10b64829dadcf75a933bdd539ee16461fa520499120accf70e99129e9c552f4f77769053d831ec194e16e738aa96c62c4f750932241509ee1a464d9abe3dc312c16461fa536d29d66c165a5d53063f511ee1bba088abc3dc3004189a084d07108b1dae0f7607b283dc5c8ccdb5607babdd835943dee0a2f056f8377cf7b577bbabcd9b54aaf774fdb329d97a0c89761723040085eccad760aa506329baec81760d990fcc830bc10de61950fe78312c2f561fab043582d2c2e9608cb0f9d87bac2fb6212d1cd65baee16fa088f305d9120aad7752a5265d9caec3efa098f062587e94cba572bba05d94aee10020d9905cc85e64185e1fa53c86532ee16fa088f22418312ca17544bbb39d902ec111e0c4b06919120ca1771fa52a19582ee18965432a05dc5ecc2e4652db2241829cc131e1fa53d6d59cee10020d9905cc830bc1b5e086f0bd985c8c3d7217ab043582d2c11961f3b0bed8f654b389653b8730970ecd27649db16005a4ee8c761fb33bfc82eec18f6253d0bdd829ec14620c870f8382a5cd9b608f2a31dc20f4eff21fbb063d894f410f60a7b06188261c5842603aae1dd10ec1b5e086f04578348c143a71f4a21dda0ec907659892fed5a0ee93125fdaa41ddbf6c14960e4b36ed580ee1392)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6caf8fff952bce95f0b2d0baf552be3ffe0bd12c6782cb42dfe0cb7055b85c3c3d5e1f5f049f8312cd99e1fa5399782c8c84d25bf53bcb85f6c1196086b2b9c9482ae65f1fff38878233c16464c77301a9fe5cb7ea77973c9892c94c0ee0ddb05ed85f6c3fb60b4b0ba58232c19960e6b0bb5833ac16b61edb04dd87a6c1ab616db0f5d8272c10d609ab070d87e14b85e5ecf060f570be100217b30fff8378cf2da6dcf3be7825cc9af670a30fec82ae410721781047e82704722e0e830b8e99cb2ef9f17b3043996f3c177260931a5a56f3e100234e5138485e041572083904e0823f443fa0e82b6e7c5ecc10aa0a95074a9bc4c7a82097310fe906cc12ba0b93041c9128ccb5a4ca3385157b3e13f254f3042a839542f661fff294e83254b57a097310fe85e4c2e660a390b8e8b6dc3eda6db6b667c7cec19760b4b04658376c11b6214b2dfa5633e3ffe0b2d04ff5233e3d4a0c4b0fff9895cae9e08cf05919d7ec908e7047053f55d3e17120c99060087ffc16660b233823829fcd7ea0c2d3bcb96fd4c06a4c77273a8376c17b617db05a585d2c11960e6b0bb587b6c3e7609bb05b585b6c3d76086b3b51937eca9e617b924b98307cacca66f3042a822c43e621ed10648833045aea6f8d0fb75313ecb1e0dbf2ec782cb4881e0d670bb387d9c2f760a7b073d82eec1c0e0bfb062583a643f4a0b23388787d3c185a4c7721c785b2415923d2d05c29d94c103d438f86329482c153d5d8f85969103c1ace17bb05dd9c552cb1f09c90fd998c3c11ca0ce5072f830b49d1d518fa5b68304c13c6681d39349d6dcf41d4e8f862582c8c3f4a5393072782a6498ee0b2d050890a3c18ca520b0b8f50a3ee91e0b853b29837bad91f09dd052e9128ae91f765306f79482c2e3e3ccd06fd87cc411621ed118f2821ec140e34ccbf87c5eb44d195f0f84009138c836e0bdb0bed85d2c11961e9b04e5821accbda09e10f9085ae2c61f0c4b2e879443afa1f70773f3b5743e2f4a710eb687c20043d9266b7218e92dd43f560c6b0ba58332c3dd64afab887c2c8ca725510f874c9203c16660b2332735783e3ffe0c5f071f834fcd3720b332ffb9b8daf41f17b325b6953ec6b2a658d060985eac3f5609e305a585d2c12e6175b05b582f94f88d440f84e487ecc10ba0c5d287d5203e165a1ea5200782c8cc4f5400fb8aa831ecbfef0a7b054b8b004fb6d77f78600826f43ffe08c1042c829643eae0b77049785abc135e1faf0737831041a8209fd0ffe907dc16461fa506259015c3e5e179d064e8213c908e0caea0fbc2c8c9dee082d2cbd936da9def5cf70552828d41c6a6af70732941dc109d6af786259015c16461f2f2241910dc142253d6ae7bd35dc2f161fd5061a82cd42e6a0e4b05258b004112e40570bdd87cbc11f61efb062387f9c1b0a09c90ff187e9416460a4d0fb185be4fbea17cf36bb8213c142233e50458829a41ca16d77a5b696fd29aef0b330625985dc3f4a0b23074c92adc2f0a0b8506e79f9b42f9d6177854283a64956d7e77b2c68d654a9f64b6d0bd587eac7b2a0de305a585d2c18260e6b0bad82dac12c60b633e23999345ca2365ca63bc2b2c43aa6da4aa3bc3004139209b106d88332414ed6877853d831ece2a970778f6a9d6daa0ef0c2d38bd581deb43a75fb0fff95edc18ca169f3ac990c72af6f1fff0508830b484d240d331c995994183e7e733d9287dba876f30513b1b5f6dee2ea7768aedbc2ccc956d6db785719a6da9b6f0b2d0f975d6de16aa3051068c991e47baa2434acdbc3564a36d69b785619a15cd21a09daa8dbc5d8c2dca7db8a0dbd034c7b2a1f3b065d82d2c119617ab2c0e59ade10360a1b05a58232c1a967c1ca55bde0dc1cc25a37265b85e7c3f3e4057331b8297a996f080106259a2dc17020d2f202b998dc2e5d68b7a05b85df42d7e4057331b821fa816f773706be87cfc80ae66370bdf5dcdea26e5357399b92cdcf66f080107409015c126d4b37859190cdae66f080106c09015c181d4337aa9b9015cf18e086506c2830b4fb2555378400832d4156a17df0716922541b0a0b1d2e1a544de1c1a663734dc954f414f66e37865382f9ccb797637870e9bbd42e91663785969c55474e2553cad1bc266416ae0977071782cbc2f5e0a6f202b8312c3e5e0d850fd282c8c14224437a9c98213af06f0c0104de9bb5c1182099905ab825dc1c5e0b2f0bd7829bc1a8209fd0ffe9015c18961f2f06c287e941646448329ebc7ffc3fc60b2d1f87829ec2e4e0ca705f38328c109a0a0d0656825b4b7ea77970616909a42fb679310465966e42e396ed784009c35c17020d9905cc834bc80ae0c4b0b9782c8c165a3f0f0fd28caac14f60c7b0b938329c1b0a39bd04359467411960c2d05e785f6c6c8170d7a1ab94d5c8eae0cbf0bef8312c1a460d8533ab94a94129d675787169891a8eaf0c4b202b824dc1b0a1fa505919815aa6af08b5202b87f7a86af0e0d2b2b8312caaae4d578591830b4cdb55557a72b9e55c2f3e4e7abcabc20049cf60cb5055a85ad43d6a0bf7059f832fc17de0e8535bd5395e18027a5704de5595e180209bd252b9e95e136a0db534dc8c25294af0b2d1f879c3b4b8c5625784969a11c7baa175b046d82b6c169608cb0b6587f2c19560acb3aba5a15e15c60ac304898b8243db56057b799930f280af0e0d3d4b5fe5e15565f130b6585aec7b2977978bad8236c169608cb06ed832ec7b2a5bf4a5cbc20041b320b990fcc836bc10de172306c29665c19aa3d950f9d82d2c2f566194accbc28b43d4a61950bd5821ac169608cb0f9d85f6c12260d130bd98358c12e61f0b291c5ea5e10021fff05998312c1a46571704cc8366417320d570bab835dc185e0d2f055787abc1b5e086f063783a64be2e1f8f043282c74145a6494af8bc2e241b0a0a2d29239f5eaae2f17b30fff9b85c16260c73053982edc3f6e098f05c7829bc1bbe16bf067f85ffc13fe61170b6782a64ad9a081d2cc49291cd2760d85205d5845e10ca0b1d248683a6489056e178fff9e05c2d46) (ReplayFast.packedGroup 6 0x79a727b382774107a2f2125507fc063e7608bb055d82d2c2e960ccb06e5835ac1036169b04ad8376c2f96096b0689966dc1ac60d6f29539e69c9ece09dd33fc89c1c3dca179105a674c07b202081d058e946a4129e4d27129e9291ceff251892093828d411620a2d0f988324412a26035140f82f342ec60de306b78d17417ddd901851692223320317df3a9f82cb4acfe094f041f838755c020e6138aa8c99418f60bef171a829ecde0a2c011e659f6db5c031e9d322f7380680aec6010fff8203c1a7e08bf0fef937fcd4fdc601ed0082c3c11fe4dff2eff768063ffeb2010f8783a3c141e753f3887829db64031fff610087efc177e4dff3c63708063ffeac01242391ffc159e1eff0bce9b1fb580317b3600093c34f47a88015400825fc193a6c7f215c8c144af2a6c1d39a6951fcc27a4a4cd400d37fc96f65bfec400c7ffc3dfe1f5f053f937fc119e169d21ff700063ffe081d3a6f95ffc3dfe43ff26ff8233aafff0c2d2e879f77a8fff6bff0f4e96ffe93be4c7eb5ffc7ffc3ebe08cf05918367487ff525f0730981dabbff0aff233f836fa9bff1fff05c48219483fe1f370557838fc2efe1f7f057f947fe1b7e1e9d2627507fe3ffe78ff05be85adc15be1f3f05ff82ef418fa16ff0bdf82c8c4eca5e6931498376c2fb60b4b04658352c1a565795070e82cb4acfe0e7ebc7fc20043ffe577f06cc828bc1a5e1eaf063785cbc16460b2d2ebd959fcdbdd577f8fff9edfc196e710ebdbfc2c8ce21e0bd7061b85edc126e66db041683a64acfe0b37070e965fc126a1e9d292f9a1dcfb6d597fa4bf87a74a4bd497f87309c55464ca0c7b056b829ec170a0a97160087a74956d567f864e999eca4bd467f8f9b8343c16be427eb53fc38dc101e1ebf2f0785e741a9d427f8fff82c3ca7be177eb63fc30b4fbbd4c7faf079313ae8ff0db722df551fe3e760cbb0b5d82d2c119616cb049585eac3e960aab32ba501fef91a1fdf0fdf836fc3e5e093706c29963c103a4bbf046f9f23414bd4bbf86c295b34181e17bf049b956fc3e3a3b4b062582194908d55bf9c2a8312cc9cd45bf8600827243ffe0b410ba0838443e22089105548295c2fae0ab704db87edc10ee6abf040e9f2343d3a0d36b55fc3614c17e082d0516834dcb73e0e61062587e941d320a112e068255c908e1737309385e14170a0cd73e8785b5ac17f7f9736d29a5ec967d5f3fa92f9acfc165a0e99333d9120c1c3a0e0ebd9fc2cb41d327a7ab59fc284418ed4b3f84e48312c9cea653f065483a3c141e72df053b9d4fe2f3a0a11292f594fe3f665fdf04a5904fc3ee60db70fdf82e74e5be7ddea09fdb8fc1a6e72df28ef5b8fecc7e0aff06df958fe173a4c4eb31fc26f43f667fdf3a6f98c3ca5be0c93054983a4c18fe0e6134ef8c144e2aa0bbb0bd285eec1b4e0b17105d87acc14ca0d8d05cf9b43c2f620a6cbfefc2074adbd5fdfbdef834dc3f7e0c7f06df9313cedbe64e6bdefd743ca3be43df047f82bfca7bf1f4f0bce9313a87bf7adf3eefc26f4e9be69df057e837f4159e0a99050882cb48cbe78deb4efd8c3c93bf525f050887b3aa3bf09c90b54836dc10ee09570bce82844c8bd76df840e91b7aadbf7adf2b6691b7e10ca5adebd6fd015ced655adf855987c747eee3b4ab96fc5e94a72552dfa6279497c18fd42df8fff87bfc1bfe177f322f82efae9bf1fff0faf85b7c17be7d6ebc6fc2b3c89f64c7722af82cd4170a1785070f833bc16660b230fd29857c89c63ad5053d8376c17b617db0bb382d2c2e9608cb0f5e85af41cd6176b04cd87cec3d36086b36475157e16660b230fd29857c14f6765f3b298387ac2bf1fe307038329c17ce16c9332f82b22ecbf0dfb0f8389ab2ccbf0ca33c3d5197e154a710f056783194133e0b2329055497e3f661fff322f85dcc10ee178f06ff82cb41d32759ab22fc7ffce55e7f9f06b28375c2fae09f7061785e7cdb3e175ebfcfc7ffcb73e177d0fbe82edc3f6e0b8f06ef9b67c13fd5b9f8fff9d67c1afa0b7d0b5b826dc151e0adf0b7f9b67e18960e99273d5d67e18964d6f06c28300413921fff284f838443e22089105548295c2eae0a37055b83904953e0aa538878255c18ca09d705919422a953f5d0f04ab82a6416625c0d0f7d837ec17f617bb053d839ec1a4e0e07065387d9c2d921ebd20939fc3aa13f1fff26ab93c7c2e1e1f0f0f57941ba9e3f0c0104e495fbc196209b106d882ec411520d770ffb825042e520e99228f824d4580208970bdd8301cba1e5476a28fc7e9416460c2d273a85ecce21e0a7704648301c140e0e07132085eec10f60a7b057d8299c19ce089705d3837ec184e176713d087cc414ba0dd13bcb9b33c4e560ddb05a593fbc9a4e090f2fb8824f4fce21f350705823f443fa0ae5283e825ca9fdf0c65290585bdaafdf7d6f074c937bc16461fa530ca85eac10d60b4b046587cec2fb65def86168bedadbdf0e1d0457537be10024e7b055a85ad417ee0d01044095dbcbb6e0aa505e88d20465560a7b063d85c9c194e0c2d0591980d4d9de6aef28ce82fbad5df0de30bec8244c2fb608cb04e5821ac13c209b8b677da3bc1c3a083f3d919049c17de1f3106f19091ad1df1ec92d9a9467417de0de3311a82f341252095104d4884f43e61576f960082c8c112e17bb0f7d8d92c3e620bef04a8830b4c06a6054beb7c7bdc145e085f2627535be150a0d35059a828d49aae0c0104e4911bc19621f2906bb87fdc10820941059485ca43f4a0b2305c285e1419ee1f77052685d8ca31e617b06038281c1c0e17bb043d829ec15f60cfb06fd8394465c9446fab579a1bc164652bab437c7ffc80de0ab72837c7d7c127e48cea037c3004139261af0f8882244146e625705c285e141a6216d7066b837ec17f61763053d839ec1c0e1f670fd282c8c3d7a518f052e8255c2d920c2d263b97c3c1ab20af104eb586be10024c4f065a82ad42d6a1eb5042f9adeaad5f08010fff826041b020a570f7b939ec2e1d72af8fff820b4f95e0b2d0f875f2be1b0a6caeae57c7ffce95d)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xe0d05ce85e7414ee0c4b0432836141646da00c7e0c283c2e467c8cdbe0e03043ffe87c1069f822fc3d7ea4c0c3e0c7ffd0b82ebc10589a930413fdebc18fffbcf042dfe093f48607cf07a582d0c166e0af70587820ccf506070f0741820bff06c2be9037b830d8555a0831fc3d9e0b9d5120737062f3a40570bdf831fc1646407ecae0c26f59982d9c10601a17062d46173f0bffa4303b383e9c10b57a0303d38389c154e0c2cbc14debf40c4e0c30043ffe9ec10fa087fdc3e1e0a8f05c7b7d0414eea0c13a9f8283b3d831fff436085bfc13fe093f069fb7d04119ea0c10fff90b7c14220bbec360c300565821741051b87edc8b7ef2c10b919d4fc1a6df2c1e2608255b658392c16960c2afd498192c184dea930414060b1305ff8361524821723063f9d4fd89821ecee660c7ffc1c220c5705ab832dc3d6e17b75260c36155681c4c18fffb7d04146e1ff70597828fc127e173f055fac30311830db70591916fb61830d8547207430617bec0c0c860c2c8c1b0a9240d060c36153481c0c186c2a0d03018308ff06c2bed037e830d854ba077d061b0a1fff4ba0b5d05148216a304db82a3dce81d741847fbed032e8317af3bfb79d0615be1f3f05ffbe9042dfdfb418fff822dc161e177f057faad0706821f37068782abc147e0e3f0fbf833fd2482172328ff60d061002ed4105c0836bc10de8a40f6a0c5ecd3c82177d0b8987c4c176e098f06ef85afd0a824057043f615061c1a0c4b10959497c1cc21fa50591822cc1c76173b05a585b2c1a961f2b0b95b7904876e0d7f0596959fbbc83753f0b676790610028e41074085add14818e41f520835f4111e0adf0f9fbe904199e40573a9f85efbf48340570bdfac90544819a418b91a4903d483080179208360514830b2349207c9061646e240d920c252c173a7b3ec920e0905b881e2418fd2b090344830c4b26ff7090618968580c120c27242d5217573a3f7710618961fff4220832c42fee0d0f0b878323c80ae0c0f3a9fa3e042f4a0c76c220c30043ffef0410fa08315c1aee1f0f52c087a9486a5f0418fd9a41043ee6cf80c820c7ffd9f021f370557838fc2efe0aff202b836fcbbfe563f26ff73e063d4a8f818fffa6e0587020e77069787abc175e4b970b979d4fc16664dff0fc766e0610021fff0640830dc196e1eb705999015c9bfe7b373a9f8395b8703fd810bfba1603fb031fff56c0be6050b021e9d0b876b6063ffe85810f7b85c3c191e0d8f202b97cfdf301a58186169fe5c967d85818599b6603f3030b33399bb660610021ec90fffb3804116a0cb5055a85ad43d6a1ff7042f828fc127e173f055f8340411020bd1074ca64041c1ad3010416834b4c48e488904a782074143a091d28d4980d4948e7335349d828d417aa0835063287c7df1023b510f8a85f64c46a0ddb05ed87f6c1696174b0665838ac3e5609eb0f4d8386c12120929181082c943dca43391d9e7e20617deff012ef78376c16960e6b0bdcac204bd020d6ed840c7ecca54e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa5704bb85c3c191e0d8f52607e8863ffe942106b285f5c13ee0e2f0bcf87e7c16be175f046f8337c3dbe09df7e109015c14bdfc2187068361418960b236a10972bcacfe095f070e830b4a4e1d421ba9f8293b284395c1040ea108416aea9c0c210c2725304216a9051ba230330430c0104e487ffd6f821f4106548315c3fee1f0f054782e3d1f82) (ReplayFast.packedGroup 0 0x1fff6710826642eae0d77061787abc175e0c6f5260738863d921fff7d10832c41452))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106)) (b20 : f 20 = true) (b27 : f 27 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 55, 65, 77, 79, 90, 99, 113, 121, 145, 168, 193, 206, 213] := by
    by_contra hno
    have : (neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 55 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h55, h65, h77, h79, h90, h99, h113, h121, h145, h168, h193, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b32 b38 b39 b45 b49 b56 b60 b72 b84 b96 b103 b106


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x8ac1ffd07fe81ff06ff4015b0f9605fe83cb40e58365b82cb00ff4065a1d2c0d2d814b024b43bfa012c1e2de0e2c062d0d16837f017f60a2c022d0e16830b010b704160016867f413f83f9b07e603e686f341798079be1dcc0dcd02e6867302734039b0f66076681b34359803fb87bf02b34059a1ccc0ccd813302334019a1f4c0f4de074c1b4d05a680d3075360d4c054d04a6805307937077e0726819343498149b01260e26811340df8109bf00260fc686bf41f180f1a1b8d82e300e341b1a058c0afdc3318131a018d017e0746c0d18351a0a8d01460e7ef0646067e8123409f8111b047e007e87df401183e1b83c301c34361a0b0c030d8743034340a1a090c010df0f060706818343418141a020d870303034081a080c000dc3fe81fea07f50dfa05fac1ef807ea1df506fa02faf0cfa04fa807d43de81deb037a0d7a82bd40ef805eb86df073d419ea0b7c037d813d023d401ea1f740f75fc0ee836ea0b7501ba0eba835d60574097500ba879d039d7033a0d3a829d404e838eb063a0ebe811d410e800ebc3f680f6a1bb505da01dac3b681b6a05b506be02bee19b409b500da87ad03ad606b41ab5055a80ad072d7c1968096a00b50f9a079a81cd61b340b35019a874d034d7029a049a804d41c680c6b0d1a051a808d43868186bc0868106a00350fea07eac0fa837aa0bd501ea0eeae0dd405d50cbe86750275601d41ed504be83b5005f7e06d41e7d0d6a82b500b541cfb066a033e869f409a811ab803507d541eaa0a7c075586d502d5406aa1d540d55e0554195504aa8055079560e540655013e8695009570e2a062a8115438f810ab002a0fca831f41f280f2be1b940b9501ca8765036560594047d0cca8265006570f4a074a81a543528152b014a043e801f40928112bc01283f7a0fbd03de0f8ac0e28362a0b15018a0e8ae0d141bbd028a824502ef6011403bd0ede838501857f8685036f4142a02141c1502dec1828082a0815000a0ff2e0fe407e50df2866f02f9603e41de504de837901797867902794037a01e41ee587af03b940dca0ebc1ae5c0d7815ca1ce506720272c357811ca00e50fb207b2f81d906d94157a02bc0b6501b2c3ac8397a0d6502b20cb2e09640165065e8099071960c6404650432801907e9783e901e94374a04bc0ba580e9076941b4a05a408bdc3348134a01a5005e0f52c1d483e7a1aa501520652fc0948114a00a50f92079281c960f3c1b25019287490349702920492878941c480c4b0d120512808940e78384bc1848367a0425059e0412c3f881f8a07c50de205e2e033c03c50ee283710171619c409c500e287b103b17c0d883a7a0d3d0d62029ec1278027a0ac501620e62e0cc408c50062878f07d160e3c0f4503a286d102d17818f075141a8a1a3c05458051079141c8a06440a3dc3488148a0245011e0e22c1888088a08450e1e0022fe0c3c0f8503c286e102e14070b0ec206c2816143308130b810f006143d0a0e84068586a102a14050a1c84083de04840885001e802103c161b040b050182874107f770682028283f740fb8120b00820f02838140c08340be1bdc0bdd01ee877702814040b0e020602810141bb8100b8001037e40bf219f805dd8677027e413ba01dc01f9e1edc0edd0f7c81b706b760cf804f9047c803e07de707bc056e80b7439b80ef30dbc066e8137411b801bbf01bc0fae83d743cf01cf20679869e029e404f2075c1c79c18f008f20879003c0fdcc1f700f721bb90dae05aef01ae05dc875741ab807730edc06dc816e433701373806e07ae41d72055c06b986570257402ba1ab80ab9f015c0e5c832e409701173005c0f2e87ce41e700e7386ce02ce406721d380d398397014e4127201381e39e1a38065d011c8697030e604380a5d041c800e009770fec07ec81f6437b038bb05ec01ec877641bb00bb3fe19d809d900ec87b603b640db30d6c056c80b6439b019b381360236401b21f580f5981d606d6416b20c5c0359e1d580d5902ac865602566045c01590f2c8396019670d2c052c8096438b018b3022c042e8216400b03f33e0f98039906cc816606664133300cc0f4c83a640d30353382a60126411320098005d87c603c640e321b180b19e03181d19068c87e70146601181e19070c818606867050c010c870641f381833020c03ce820640030373bf0ff407f481fa41738073a0be9876700fa41bd20d9c059dc3338133a01e900ce0f4ec1d380d3a1a9d0e740674f0274047482a743ed01ed3014e0e4e81da4193836d381270227412d201681e69839a019a434d2009c0a69f0f8e013483c7410d00e3a1fa983ea06c7437520ba803a9c1638063a1d1d06d402d4c3350135201a90f540754f03540d5482aa41a3805530e540654812a41150015387ca03ca40a3a091c011d86ca07874165203281d29fc1a500a520929070e0094878a60e281a2905148187008a70d0e04148287400503f93010e0e0e83f240f903793c179007921dc906e4060ec0b903392041d04e400e4e1ec8081d076481b206b260ac802c90e64813202327c0190003a1f4907a403a486d2603481d4906a481520252700a40f24839240c9034930524012487fb41fd80893c00903f120f8903c40dc4c171007120d8902c40cc4e098801890f4483a201a261a880a890144872201fb7e1bec0bed064481220222401130f84078481c243610161380c2074241a12050809098042078241c1206081a09e0a0802090e04830200fb6040808090ef6800207fc707f80df882fc407e00be306f600f887bc41de00de3e1af00af102f680bc073c60cf004f10478803c07dc70db80cf6827b416e006e300f60eb8835c43dd80ae3c32e012e201710f380738c0ce034e20eed03760e38e1aec0c710238821c001c61fb00fb1057681ec06ec7f82ec00ec43b620db002ed02d8c336013621eb107580358e1ab00ab10158872c032c61cec08b10676802c07cc783cc013b436620b300331874c034c40a6208ec0931c01d81c6206310d180518c046038620c3102180fb6f83db020c400621fd00fd103b6c07a03ba20dd102e80ce8e09d001d10db682db00db61ed00ed10eb681b400b4787340334409a208d000d187d403d440ea21b500b51c06a03aa20d5102a80ca8c12a002a21e5107280328fc1ad834a2056d05280cb6809461c500c510228825b0214700280fc883e440f20372305c80ec8805b413200323c3d201d2206910d480548c05203cda1c9106480736e00901f11033683c401c461b100b110188874403447c34d80a22091100880f08c1c200c220a6d0d080108e1c10041101368204000461fe00fe10e3682f800f878778037840bc219e009e187b8031b408da1ae00ae1c05c039c2086d00360670c09c011c200e10fb007b0fe07601b6105b080d8075841ac302b00cb0825843f5802c3879803eb41cc206601a6182980098438c20c600461e086007ad0fd086eb02eb607a01ba105d080e80768701d606d0816843b58334304d000d087a841d400d43e1aa00aa1015087280328409430450005087c841e400e4386c8036b4164203201d218348014841242012005ade1a200a2101108708066b60c2004210410800807f0704d605e080f043b801b8302e00ce0827040380035bf0f60076081b043580158202c1873003304098208c01eadc01803e820f4103a00da0c168006821d4106a002a0f00a00f20839041d580c830d200356829040480388386ab03104108200401f8183e001e0437020b800381f0ec006c082ab40b00330304c000c087a041d00055b81a006a04150202801c81872b0320409020cac04ade088000810f8083c001c061b000b01018087400340702800480804043c001c030d0001008300410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edd04e98294c3ca60cb30fde8345c2c7616669b44c2d7419b9268984e985f6c14761fdb0b1d87c5c1a2e3bd09a44c7e0c3c79248984e989e842dba163b06d38ce843fb60d130f0b832ca76132fc10bbd4ac263fda0bed06c748c266b6208689e84c33f414412d0986a48274c125217690f2e82f4419660a9d0bc84b826106a0a809b04c7b4c17e625c09d04c5d6c11b6090b0f85858ac5813251104cc878e24813090b04ed4e02611a60dc504224c0261a9209290b7d830ec1b761f5093f8c322c2e953bf185f68b7c257e31eb505404cfc6134609f891f8cecc418f53df18bc8830c25be334810bfa858ec104d39f18fa38331c158e1fdb049d82cec15f60c7b04338ec0255e30d4906e482d4410620c7b1270824ec50e138f184e982bec2bf61fdb059d87d1c1b4e1717046a82b7416ca2371852e832ca7ae317a3057d857ec3fb60b3b06d382d9c3fce1717056e85b743c8622709d38c308c16c52a7186118296c16c5227184e985b4c15a617b31238c2bcc196538718b548272250e30cc705b28235240e31e4918088d2025f630c0106a485f6c15f62bb185a085a44125123b18bed87f6c2f0d2db19ba882a326b631e9d0659496c672a20b629cd8c77a42f2929b18fa882f426363094904f485ba413912eb1840087b4c2d560c9b0f1e8e70411862051047c4b2c63da60b430ba18598a71631dcd0b1a4a2c63f321e389858c7c2c125520b1864e824a27e6327e105b14bcc6129608489b98c5bb41a6a17f49d98c24ec3f4d2b31952885e226663090b1198c58ac2c713d3184c882d025a6316dd1250832ca4a630add0b2e824a252630d4904e987f94102a09290659857ec167617169518c20041a320b190fcb892442d462aa104654e0c6104616329418c36e42cc620319ec082aaa7fa3090b0bad8df463f86163293e8c242c60a13bd18539832ca57a309c90af285e5247a334910b28823e25ba31fc306d94d7466722179492e8c200461420a8094e8c358c6702084c90e8c5f6c14761fdb0b1d8369c1a2e22409568c7c2c65a3092b0f1c48b4616160b5a9e68c5d2c19160d2b0f1c493463ffe15d70666820da61a30d4d05e18fd4613ea2f519df082d8a6ea30b0b0bf549d4616e209289da8c5a8c2ef12b518f6982a8c738222a10b194b5462d560c9b1ce0823e272a3090b042d4a54612921ed3065285a942ef12e519248821226ca3083b1328c30ec12f53a51851d82d0254a3174b0645834ac2c713c51840087ae42d7216c1064a8212250a3090b04a54c1462c561e389028c5c842ef13f91848585caa5f230929046a8b18415f53b918578827225723163b051d4ce461af2163891c8c77ac2d160b2b0f1c4d64612161e0a92c8c92443f1139918540833c413913191848585d6a43230a810b7882ac413913691858587d6a4d230b9104944ea463e160a5b1e484ca46121616aa9148c2c2c2c353c918b51825341ac53491845c824e2492309490f7482ba4139130918b59858ca412308010f3085d84150137118551858ca4e231f0b0b4d4ec463dba1efd1e884cc46108609be9188cd84414b53d118afe829ca5a231e590b2c833924a2308010b85824ac622320210540484463c7a3e1184858326a5c231e9506b14d8463e160b4a9308c242c14d53a118f11829ca54231f0b1908c24ac2c712211863d8938412760a9d1208c7e9c2db9381184d0859225023096905e84c0462c761f7a9008c7b741a0609030af94df863d42083093f0c7bd477c30a5b0f85827aa67c32f810f1e48f86112a1e389ef0c78e416c635e1849587c2c14b539e19cc0824a253c30d4904e987bec118e17a7068b89e8412520add0fb48797411aa2ce18639832ca69c308c7046a493861a9209d30bdd831ec3fb6093b057d8785c3f4e092906598797415b923618f7a858e43bd6168b0595495861a9209d305798e184196521618b1d821ea7cc30a1506594b98613e60cb29b30c352413a61e5d0fb4832cc11aa1e171630c7f6c3e8d34618b1d85e9a48c31e5d06594e1863c2e17170fed82cec2f7615fb1cd087f424f4317a7068b8b0042db933a18f6e8599c182e1fbd1ad0c234c1a0616d29cd0c5da4125129a184a485e5414d209889f50c29941b652ea18fea822326d431ed310208970416c52aa1858587aac2ef122a18b4d87c2c11b52ca1843285a126943161306d9492863c2e38a18fed8369a51431f13063b4c2863da61e0b1d908c7025e431ed30fa58f3047643090b05a185d0c5c0123218f6e87df42dfa16d29a90c77942ef1252190208358c47821f150fad8336c16160c8b0f55822ac5b012a218fad881046f81222186048f0862c2a08e89610c2004680209489210c5c5c196538218f31823e4184609389010c7d642c713fc1861d82e9a5f830c3b0fc34df063da623c10ba18e7045082163291e0c7b4c3cc60d6305a1897062fe616329ce0c7b4c2e86234098e0c7b4c3c16170b05458242c3e16168b042d8236c133637409e60c7b4c3e960ccb05658242c3e16168b042d85a6c15b637419020858cc2fe6284106b188d0611461e3c9ea0c25243ffe1f9f04e4495061a9217e9040c824a262830949162087b4a7c8316a306b14b90616f61f7b0fed858ec3c2e17a71120cb00415b93c41858987ef258830c3304e44d10612921ed30b64858ca508317f306e182d8a40830bf305518358a5f030bc305b14de062c921e490b048ae063ce20b4099c0c216c12161fea9ec0c2c2c18b52d81849c85de26b030a510540496062f7639818fed82bea53031e3d05408266c2d160a8a9740c2f0c2e19368186d485b724d030bc30f314ea063fb6163b0bed87dec168216090b244d2061a2e2c0117804e20618020a3b0fbd82d04141216489780c21ec3df617a71d80c30c410620d49056e85b742ed217a90494494063fd6090b05f54a4063c920b4105bd8f8063fb617da9700c216c3cc536018432830942f293a018b3882d02540308230532836e24403092904a882d025803300104e94d006150209c90b8587c2c1995300184058282c1965) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd6305e18e3a2564b33c51600894942dda1eed04df4d4962be21ec49292c352413a634811cf88bf142c760cb3051d828545d8a08d50b6e82b743f521e5d1270824a443f22825857d833943fb61e469fe2c5bb419bd2fc59a40858ec14763bc597628ffe2578b3b85055b4cf163c2e0d170b8b87f6c2c760b3b0bdd828ec2bf63ab890e2c7c2c199624909762c369c3f4e1fdb049d82bec18f63ab89162c328c3e1624049662c78d43e3a0d8c9262c369c2db938c586a48274c3d3a0c73137c824a25e8b08e512824dd161216175b1da2c328c2c652b459cac85e643c71234585cc82a027a8b090b0b95824e44ff12545848e836ca728b1ed30b5585d6c2c660aa30ef2823e26c8b080104a4858c4126209849922c31ec1061224586d48ece418612c4585388bc14601208309c22c319c3fb60b669822cbfe43f762211061d85a74172224789dc2c2004129216310f1882e227b0b0c950f4485a126b0b0add0b6e8e6162cba22a894c2c200412921631049885a125d0b0929056e8e28415f53a858602830e2550b09d30f0b82a5c45f13c8590fc831ec5e0a093b064e89042510b37590b2e88742410b2f0115c8887e25e0b0c7b1270824ec113a24109582c242c16163905043587e942d6216849282c7a7414e5390584a487d2c14d638049082c274c118e0d171b02cf9e411a9260586c38591c1a0a17c49902c7f6c3e8e08d49e02c32cc2c2a08d49a02ce7843e8d2405852d8358a700b319904e44a0163bf21ef904418268a7ff3089d0b6e4bfe647f20c009bfcc79cc1ac527f98f6985aac2eb6373899fcc308c53f123f98418830c41aa23d309afcc5d6c4bf3395106b14e7e65e72175a94fcc2d8c406216b890fcc3004106232d906a882d024df30c1505a88235463b20830917cc57cc19653cf98f698c5641872162b0f158242c161616ab0bad82aac4e72163305328ba6256f309d305bd87dec3fb6163b0ffd8785c118e08e9046a879747cf31f6506594b9e61a2e36799ad889e824cf30d490bed828ec3fb6163b0fa389e8468f31fa9046a491e617f608689c3cc2aac7b020b62983cc352413a61fa904728dee646e20cdc93dccae043c913bb98b1d87bea57730c01046a8259416721df906d0827e24b730b5104944e6e616ca0cb294dcc2c2c3c5531b986518358a43730b0b04354fae6180217a104d082fe24d731fc305b14eae618020d490418830c41aa20b5115d84d2e62c921e491c5cc300410620c3104d085f0416812f39848587eaa6e731633139cc2a8c6a413b39863d8ecc42db933398600859243c921ff11d004d4e63ed2253986a48274c1ad216150b2482dec3ef61fdb0b1d8785c2f4e323986598227419b93c398bfe878f2587316331150878f248730afd0fde4e0e63f5e0965050f4c0e610b632910fbc4ff662c420b4097ecc7fc42ea208e893ecc352453c2163b0fbd8592416d20d69056e8235473b30867059d82b1a63b30cc7049d831ea7db30d69046a4bb6616d20adc9b6cc7b742fea0b0306064ab6613fa0922996cc7a44186122d98f248c0444f412cd986a485f6c14761fdb0b1d85eec3df60c3106c8824a26eb30d4904e9828ec43a2163b052e87bec1a2e27a11ad8824a272b308010fb08b5a262b31e0504a7485663c0a16569f2cc78142f6d2e5993d4823126cb31e0504d74996610020a6106b082a0264b33e1117644896616f61f7b067d87f6c2c760b3b06338785c2f4e16171d144be663c3a0a8c9bccc308c137127998401878f2773317c704138309c3fb6163b049d8319c3c2e17a7050b8e8a263330af10f72823127d3308430b7a4ba66104616b89b4cc236c6c11269984018358a7533080106008260c5d920c9b04cd8242c2d16094b054582a042e820b411d34831b417da0ced0fc4857c42e7d23198f0585c2c1516090b0f8585a2c2c56085b046d8266c3c723609130cc78f43cfa0b62950cc782c2e160a8b048587c2c2d16085b046d8266c6c1233e0900cc7d1c118e0ac70fed858ec16760c670f0b8305c10ce3a2896f4c7ec4131135e98ba18798a4bd316391af08798a53d31edd069d8e9a416760a4306218799c3f793ae984bc8aba61b3216b89974c7b4c2c6608230b5c8598c1b3238e98f91878f251d31e7305624c3a610020c3d069b8303c46520a810b7285d641a163e691eb4c2c2c2cd52d6984b082a026ad308010f058baa412420a8098b4c3664187121699c348f9a63da608e30571833124cd30bf104e44e9a62fb60a3b10e887f6c2c761fe7068b889c44f4138699998829aa50d316050f0287aba40d3160504474fea610020a811d548342a4f530a6b0b358242c1616162b054d8bb242c7135a98540896a63c16170b048587c2c12960ccb12c84baa613560a6b1354c241411893aa9858587aac76a132a986cc8e70245530929052e8d6c25953090b0f0d4d2a63da61e0b0b858242c3e160b6b042d8332c11b624911b048c0a256530a8905624cca615160a809194c58142bdd3d298b0287bba5a5316050fb74d4a65f9208009294cca442c5539298f7882a025253163b19d04c4a6193636c9048587ac45e613629855082a024c5327f106954e8a63dba0bed0b6e82b7444e22c2986218290c3f7924298ff6859c43c9128298fed877ea605317950b31829946e212fc98f058bac4150127c98fa58332c12161f0b0b1585c2c5b9316391ae4c200411b2202114e4c78f451620a8090e4c794c3f793ec98be1878f25d930b831a444db2612920c9b0b4d8242c3e16094b06658c922599308010b3082d84150225d105458832617061f830b458dd2613361e3c93a4c2b84156d3b49857082a3a56931ed3064d85a6c12161f0b042d8236c408238311b504c52613320a8090a4c23543e8e0cc70fed824ec5f620c7b06184c926139224910b7887e2258930a7d05b14d1262cfa1ffd0f1e4e1262f060d830f1e4c1261b961e689024c5a8c16dd3f89865987a746d113789900882b4a4f131fdb05b38790a571316390b1988e266322162a9ec4ce5443e952d898b48821a26b13) (ReplayFast.packedGroup 6 0x35bd84e689f74767a38bd1d5e8d82416c63f31042d85ad442213abd8bad8236c12161f0b0b7585a6c3dea24bd8b5a878f2717b373d1b0485d6c121616eb0fea827d26e7b1fd51fa849cf6186a2bf09d9ece8f43f860bc30f1e884f41936169b129ec242c3e16085b046d8df72427b1ed31f1ec78f42d36363d8f858236c76893a3d8f698d0f42e461ffd0f7a8ff442dd5343d9c1e890f62d6a1ef49c1ec5bac13d6090b0f8585d6c14b637dd9b048358a4fbb080115768ad746c12175b0fad8236c12160b0b0f8585bac17d6085b040d85c2c2d3638dd0f1e87c8c2d6a1e63057a878341582332c926ec7884150138dd840082f0c3faa1e63057a82e341642088d0fa082a0256bb080104a487b4c3ffe231d154e82d8c10b60c5b052d8596c12160b0b0f858322c3c161feb064d85e6c2eb617eb0b8d827ac3ed616330651896743c7a1fd5057a82c8415021f41054685c746dda1f2904f285e524b3b08010f6985ad415ea0ac10540878841a420a4d04b98780a553b0801104e87c8c1ac60a5b0f85827ac2d6a0af505608d2b2413b1ed317a682f0c2c661e3d064d8242c10b631b8918ecffb43f8608010f6982d8c10b60c5b052d8242c16161f0b0f058326c2fd60b9b04f5878f43faa0af5059082a043e820cc1054687acc2ef93fed8f918358c6fdb36b5042d49fb65e0220710b1d829c414761f7b17828c3d26bdb09490f7285b9413920d390648826e27ddb09490b9482a426ddb09490fff82aa42e392aed8f4a8225459d922ed97808c0442c912ced84008ceb43e820ac106608e9b41ac6085b062d8296c12160b0b0f858326c2fd60b9b06ad827ac15ea16b50f1e82f0c3da6177d054687acc184a0a129d36c7c8c19463fad05b18316c14b60b0b0f8585fac13d60af505c6822327f5b37ad05e1878f26f5b1ed30b4d87c2c11b637d099d6cb6b42dd624cd04f54b6b6100222ad057a82c8415021e0b0b8582a2c12161f0b0b458216c11b6099b14c648ab62eea1fd51e968d2b63da61fc30f068fcb4615b1f2306518ab327e5b080106b18216c12161e0b0ff58ccb615021e2104264f4b610020b63042d8316c12160b0b0f0587fac1936179b0bad8356c3db60a810f1e878841a422c2d8f918780c3da6084d05268583412e6163306d9830942c2527cd860087b743c920b7b0bbd87dec3fb60c3b0b1d85f6c18ce173b04a38231c16821fbd046a8b44414412acd97a6858ca659b09250f2748b3613ea34490f7a4b3363c7a17230b194933612161f0b064d85d6c14b6298c9fa6c7c8c1ac52f4d8bad8236c12161f0b042d85a6c67c1234d86a487b742f461e5d0bb4884141672280498a6c7b7413a616e304f1878b26c9b0c010f6e85e8c16821fbd06828250c709a1e150eec87f12709b15d9043085be43d05204d860087b743c5a162d0afe8f63410d208210b46822d27b1b09d30fd9835942d25258d8f1e85c8c1ac5298d86b18c6363da60ca30f91858cc50821e3c9346c2b643c793a8d86a48cc3412520afb0afd87f6c16760da70b8b85b747e1a0adc9046c2c8c2be53f0d9a7a8274a5e1b1edd1c868274a4e1b0d490ff38c43473c1330d8600828ec3ef616490f2487fc45701390d8b7187b8c11a5310d86a48305c2c2e163b059d85e9c19f60add05b485922441b26b90b194f0362ea608d29606cfb642c91340d9b4087922481b0d490f5485ea43c9216dd1a3087dea5feb0c9d0b6e4dfd62c760c1693fac35243dba09bd06de877fc189e160b0ff68bc042c760a3b0fbd859243c9238b9173a85eec18f61fdb049d82bec3f4e2ed904944d3d6113a0c2d065982bcc11a530f59c5c8592241eb0d490f6e87cf42d7a16af0b878582c13da34811038858ec14e21f7b17828f5c42c9208311f3ac25a412512e7586a487aa44489267584e98cf147cc225b4993ac7f6c2f7638b89e3ac352440e2164904d48e2e450eb09d3063d8938412760c7312084ded62fb60afb11004eed615aa16d5057a4ced61002094906dc85ae414220d3892dac9be411aa214906638354412763244975ac5bac6d6b35911cac49ad61b4e3e0117624aad618021edd1a408e7c46cca163b051d8591c178e0827049387c9c2cce17e7060b8ed54686a2b15060087b7413a60cb3050a823542eca24e10418830c443f20d510bdc82ee411320a990f9e85af463ca0bce9a1ac352413a635d512ea832cc142a08d515788359412520afb0fed8369c15ba0af316eac7c4c11a535d5906a89756552a39d5860087b742f46089d048985b74174e1fa71762830ec127609810f9e85aec19ce0897063d8348c5e8a3df0906ac352413a60cb3050a8e55411a93b5586a48274c5e2a369506598285411aa34551caaca954174e1fa7061d824ec128e0c7b067282ea418612a5586a485b7415ba1fa90f2e8985268ab0d49157883594125224e1057d8e3c418621fdb0f6682aec1b4e16dd060087b743e3a179104c085f041042092d054987ef46db209be9b4ac5abc7789269584c18303466212a9586a482a742dba0da70fd387f6c12760afb063d820c418620b5113484bc5618021edd0f9c8f454562b3a150f8c8326479c93d1584e9832cc142a08d504b28b052522b0c3b044c832642d7a16870f738cfc24c2b282504944e8565d8a21f90b6e85eec730238c4960ac30043dba2b250f8c8226419320a990fc087cf42d7a0bcf06a785bb46902163b0b2382f1c2fce0c1718f285aba53cb3ce515b24c79613a6160b1cf88d99479ca0cb315b28285440ca17c516324f3961a921f65044e89be42dba0da705d387f6c18760afb0443824a41b221fb895b2c352413a60cb3050a8297411aa0add0bb28369c49c21fdb041882bec4b7136658f0b85c5c3fb60b3b0bdd8369c2bf63b009632c25d45be21e3516d28234c2ea6206584e98285419e60af304fc82b7471420a8699d2c274c2fca0a531b024b6961a9217a3048987f342dba0da705d387e9c3fb60c3b049d82bec110e0ce7063d8248c10620c31043c82d44175209289852c242c3e160c9b052d8dc9616c6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc170f248234c185a0cdd06d387f6c150e16e71915caa143df20da29e15c274c2f461e8704f38345c3d2e1ef906598368c2be52fcb8600828ec3ef627b89de5c35245396163b0fbd859241ad20b69046a8e76419b929cb86a48231c2f4e08d50fb4833726d970ccd1de949b2e5596163b19864ab2e13a608c7068b8f01279970d49060b8585c2c760b3b0463833ec581920cb86a48840c40a6163b0f24836a45aa52b4b85f28f12a66971e171e458245a7a970d490ff38305c2c2e1fdb0b1d82cec2fb60afb0b5385e9c19f61e490b24836a444973e131b444f12e10ba08f29625c7f8c4a89344b860085e841111384b86b1823cc4812085a9025c5f6c15f6333904944de2e1802318b06a44ee2e13a61fff0f498828c43c6360b0f99858dc11fe329312854c62e18121609049482bec3df61fdb0b1d82dec1476242905a04f22e3fb60c3b06d387a9c6d11388b8600835243e8e08c70fed858ec2fb60afb0fbd8ac2e3c9216491185c79c416821ff11a85c29c41251250b932985ff41806383d13fa83334777a0abe9b05cd5cc46e6320a9d05c79245de616489905c7ffc6816167f0b0585dfa68171fff1805858bc5017160b0b574c02e56e636f30b058b0043c2e0d170b8b87f6c2c760b3b05bd828ec2bf61e490b248f84c5a260a7e90f9ccce418e209289779cedcc1a9136f38fff85bfc13a61fff060587fcc19661e17068b85c5c3fb6163b059d82dec147615fb0f248cc4c2c913b739e898e20256e71fff04f68e6ca46e71fff057f8b5ce2c1617fe9ab9c7b743da609d30fff8b6cc2f7a0b33057f8cecc78e61e3d064d8242c10b639229e39cd1cc58e72f0d0bff4d1ce3fce16170fed82cec2fb60afb067d879242c923e130bc9831fa576709650fc24cece2fda1fed13be87afa5b6721b30fff8a6cc73671ded0b7f4a6ce2fda1fed1de9486ce1a9209d30fff8d8cc183a0a1d0beb830bc2cfe3293066e8369c2f4e1fdb0b1d85f6c3ef61e490400830042efe210317b182ff43e7e1e3d0f388326c16820a250485858842c5616eb1d2982a026c671ed30fff8ff4c10ae162f19498c38c2c660ab314198ad4c179d2833932985e4c54c61fce9fe9c7ffc53a616ff15e98994a77a7277d04df4af4e3da6277d06c985e4c2c6609bf053f82acc54c529d39a498db4a63a7163b0f24859243df63e129b69cca4c79a6265305fe8f14c777221029e69c854c71a61e491b298814a71a72b531fa98994a61a7163b051d8e2e27ea70bfd0bc98864c40a630530b9f4ad4e4ca617fd06018e0f477792d5384e98231c2f4e0d17046a8b98419b921538f7d858ec4206365385fe8994e5a2620629d29c20043ec209f506e0878e278a70bfd0bc98864c40a60bd71429c792460a73e130b244814e3dba0b7b067d87f6c16760c670b0b8d80a672709d30604859742c920cdd067d85ecc1676161704694864e3dba17db069d87f6c16761fe70f338d80a65270a8b11de85a2c2ffa37489a49c7ffc5ec632e30b1d87bec118e09a70bd38ff8c3c92164913098cc4e7c262d1305df4f44e10123a629689c7b4c61c617930b19878f43f8625b1064d4f84e18020d490b048d98a4c270c0106a48274c57c60b410ff8858241252241386d4826a419ba08d51009c27cc16b93fe3867d8cf8c16760c430b0b82b4a57c71e710f244cf8e3dba0b7b067d87f6c16760c670b0b87ef414860ad290f1c5d6c11b6090b0f858216c2d363c3906b14cb8e3dba17db069d87f6c16761fe70f338b0a415a530e385c98364c40c53f6386668d2025ec70c1710818310c15a53b638b72833e256c70c0106a48785c1a2e17170fed858ec16760b7b051d857ec3c9216491b31c2d0418123a638438824a254c70d4904e98333440e2366511768b9d419660c09052e8ba1240c71ed30f1e8fa8c19361e7312fc4ee8e129208651b0087f8c1a8a1ee504c282ec4139139a386b18216c12161feb0bc64fa8e3c7a1f93116882a6a4d471eb50f7a4ea8e1a9217db051d87f6c2c760b7b0f7d879242c920a710604824a241471ed30412835542e4a0d251091878f41936169b048587c2c10b608db1c91c2d8c1ac61e7317fe4848e10021ed304e987ffc2ffa0a0306b18216c14b6090b0f858782c2e5616ab0bad824ac2d5e08b70bbf877fc2ffe16ff0f8f8364c2f260c390b1c858cc14fe0b990f4c8e56415660aed0540824e4137e1e2106668d9943ef20cb305f7829744d6a0adc9c61c5c94121d28c3855b8d10c6a8617fd05018358c10b60a5b048587c2c14d60b4b1fbe823126a871e3d064d82a6c121e090b058582c9412961fab0b35831dc578a3f7d0bc48f6142fb228fc9a21c243c164a0c7719c1878f419360a9b048582c2c1296166b1fbe82b1267071ed3056c85b1414d6166b048582c2c12961fab042d87d6c578a0b6306b1832542e46309104c248a0e2c16090e9e41c33342c762f009a41c2b6459f9248385da822b27107160905a04a20e1a9209d30f7d8301c118e17a7068b832cc142a0a5d11108235460f209289a81c5cb4121e0b9d10818c40e68c20adc9081c7b742cce0c171b01c7ef415a608fd04694a80e3f7a32038fed8319a4407380305b18216c6807090b064d8e3a270070ca317fe8236c3e16169b1c744bff66fa21ed29bfec78f41936169b048587c2c10b608db16fec9ef416c535fd841285c94156e27490bc44c7f62e4a0ab713a482b64566136fd856c8780a4dfb1f1304b88234c3c921617059d833ea59fb09c5068a85b1249fb1fdb05bd4e3f62f2608ac947ec5894118930fd860b883f668c20cdc9fbec34542e2a2bc49bbec5c443ba1277d845b8adf276fb08db0b194adf62bfe35bc99bec27d43dea1eb517044b5f63dca09c89abec5d6c11b6090b0f8585bac10b6169b173ec8b341ac5367d8f0585c2c74fb090b0f858216c6d320b629e3ec236c1336318c9a3ec7d9414e5247d8b75827ac707a090b0f858326c2eb60a5b18c649ef6577a0d629ddece5643de92bbd8f698cef63f863b4491dec782c4a7a170a96dece3a43cc5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d504f9821b417420875190d85e8c3ba2083105c882b32416f0c0106a485824168217db041d87f6c187617bb05bd87d1c1b761e49046a87aa4142a2066909bc7ffc46ce1f7f067f820dc2bee0a2f0fcf8777c180a3f1717cb8ef5a486f0c670b338799c3fb6163b059d82dec3df60d3b14294ef5e18020d4919ab8cc9c4dae26e70ff38305c2c2e1fdb0b1d82cec2fb6087b067d8fd5a4daf0c0106a487b7476ae37570fde8319c3cce1fdb059d85eec16f60d3b1fabc79245ff616489babc784c470e08d29dabcf3ec40a63f2a99abc352452ae1617059d833ec3c921ea91dfd4a55e3ffe3a5704298d15c15a60c4306a6822fa74af3f2b152bc274c3ef620530b1d85bcc69c134578fff8214c711608d5053889bf4792e1e4897cbc35243ffe0da90f2482dec2ef61f7b067d87f6c1876163b059d8261c3c2e1f87043d8231c2c2e08d5160b8885c2c9a34db1e4bccf6c3c3d2c978f6e8274c2de609f3102982b4c1606086c9f8bc21c43c920b7b0bbd87dec19f61fdb061d858ec1676098706338785c2e760bfb0fc38225c10f608c70b0b82354482e2d89110bc35242f520c30960bc274c133a0cb2920bc35243dba09d30fff8593469b61e1f19ed832cc4bce1fbd0f098ee9c2da617a9057e8f4224bcf09d31b9385ecc5b1131e78f4e8b62243cf1edd0b248d31c54060b7a9373cfa9c6e4d3ae784a487d2c143609c90fce832b259cf09c91a73c7b94158924e78bed8f22c107528e7840082d8c6cfa0a5b1cac82a043e16099919684ad9e51b63d0711b3c30046b4e168104388792416f6177b0fbd87f6c1876163b04dd8785c17f6087b0463823547f4e2c6786a48274c3c660a1516a985ea440cf1f510ee84fe9e13a60cb30f4e8bec410d13ba78f0988c8414e533a78f6e8794c15a617030fe24d69e13a6204718d3878cc715531a79ca38b29c698d3ea784898cc9a5d4f0ab504568286c2c36090b058585bac1a163bbc9653c274c4a4e38810f04858ec134e17a7068b8fe225e4f179d1c254dc9e6b421edc9393c2d0419ba38a10bed4cc9e13a60cb305388785c49fa1e489293c3004424e29278b048ea8c1681212786008971c134220269b13c274c18e21e4905bd85dec3fb60c3b04c38785c3f0e0b0506598344c1089202786a48871c3c920da90f54877442f760c7b0fed824ec2d4e1fa71b444971e18020b411b2882222638f309b06b14871e13a60b7b0fbd87f6c2c7616a70f0b85e9c7f1122c7840085e64173229809a63c274c2c920b7b0fbd833ec3fb6163b059d85a9c3c2e17a70b0b832cc3d3a0cdd05ae8594c4a8f091304694e51e3dba1fbd15bd8319c14ce16670f3387a743fb60c3b0b1d82cec16f60da70f5387bec1a761e49112585922408f1edd049e8ca1c56f61e130f4e88e1c7a9608d291c3cf3ec46420a73134487c5c112e0c970fed830ec2c760afb0ef385dec741632fb0f244ca1e1a9209d30f198832c2de60af3046a8231c158e163b059d87dec10ce1e4906d483372560f30eb046a8886c7e553d078600835243ffe1f7f067f820dc2bee0a2f0fcf8777c180a37fb046a87d1c118e0cc70fed858ec127617db0fbd831ec3c92164904388bfee3d5227fa9bfdc29c454f527fb9b7d82d0277f70c010ff38305c2c2e1fdb0b1d82cec2fb6087b067d82d0470221dd09f7dc2ecc14f12efb86a8821826df73b7b060049bee3da6170b1b1e88ef265f716491f0985d4a79f70c010ff38585c3fb60b3b0bed8779c19f60b410b2485824141217529dbdc26843ba12b7b86008274c19661e17048b8345c3fb60c3b0b1d82dec17ce0a3b1c408840c2c9238830ba94a9ee3dba09d30fff8792416f6177b047d833ec3fb60c3b049d82cec130e0b4706338785c17f61f8706138585c7576164d06a6822fc7fc616f306598b0ec3f7a0c83068182032757709d30fff8d36c3c3e33db065982acc3ffe3e3b0bf285bbc6382099d04348ecec467608be9d9dc7b747fc62c3b10e448cee3ffe395906c88bec418de1621061189744106a3f509f1dc274c3c2a1679111d85ecc11a61e93134d488ee10d21711121d4b0ee3c260a430b69490ee3ffe0d91063785e943d320c2319fc836e41a723f9106554af6e7716269a99edc274c3ffe1673050a85bcc2dde3fe306128c704117e39590bac858e42c56092b048587c2c1936175b052d8df0269b71f1304228e024160928db85388792416f6177b0fbd87f6c1876163b0f0b82fec118e355b046a4b56e4f360c8c9aadc2abc72b5255b973e82d8a72b71fff048787d7c17fe16ff069f8886c2c9a385b1b654a96e1a921edd0bd187a742f523b9b156c87ee270b709d30ffc8201417de259b06b74be6e16c6088d13cdcdd4418b53b9b86a48274c3d3a17a90659831e4142a173892cdc28541b22230894cdc21ec190e08c70ee887ee415f208d4934dc25243da6309b06b18216c12161f4b0bad8276c13922b4b0b194c26e615a1ed2904dc3524135217650f2482ce416f61fdb06834cc6e13a617a7068b8918419b9351b84e98f32c779626cb188dc5ecc11a5211b85bd8369c3fce1e49066e830b411a52a1b8f2182b4a64370c9d066e4886e45d609d29e0dc7924761208449a0dc7b7413a637eb0bde824cc5e1a270d18868f52a6fd70c0106a487b747dd60dc914f089f642c761f9515b587dec113216bd1795859227dd709d312b58adac535630eb046a8fcac45d70b7b0fbd8b9043fb6163b04f98785c6cf130eb86a48231c158e163b059d87dec10ce340c95b5cb6ac53c2270d0b1d87dec751a1e4892b5c30041a921edd04e98226415321f811cd587e545b56092914f089c3415f615fb0b1d8234c3fb60b3b06bd87dec2c8e1fb306d385c5c2c9217c5065982b7414ba088896d5c352413521fa9116c4e6ae595629ab86a4824a453c2270d057d858ec11a61fdb0fbd8369c3c920c2d0b6e4b2ae71561e9d173a88b62715720ab0b1d832745aa520ab8fbd8fcae14e21e489795c352413a6096905b48b4ac3f660c73187e8234a5a5717a31e15858ec3ef6) (ReplayFast.packedGroup 6 0x9d3121b8813c7546534105bd87dec3fb6163b057d87fec114e0a970bd38a78412520c090b2e894e419ba08e9044e9c304196548c195088296ae1835f4104a885b4416821e712ba057d063dba0d530af987c0c10d957418f6e87ef43e6a27ccbda0c7c8c2d6a0a4cb5a0c2d8c1ac61fc3184d54d066f020c00b1a0d460411a9434185dc82352fa83331b05b28ef2ada8308c105405350612420d210f6255506119a29e11176881c4442230d2b4a0cc9d415f5494186a4833347ec620711176858ec14761f7b1c5c8f1d42f76664193ec8e7828c831ec105405e906199a29e10b1d828ec3ef608270f248592418020d490f388cc34168209290fd082bec2fea1fdb0416893129083204b06a45c1061a9208090bf28be42808316853fc0c86e43c555f8184e982854a3023238bbc0c274c12e273811986956042c760c7306a383392e7030d49049482bec2df61fdb061d8791c1b4e1ea73cc0556061a920b69107e8cc32f30309d304b8833943c66089d1b4454606402609d2b0c0c9b2c113a3bcabf40c7b4c2c66175b17a68242c10b63f4cb340c274c3f660c730f1656a061a921ed306e4834a4613e0bf30bf987a541b2a39df29008243c3ebe0bff0aff82abc116e0d3f0b1985d6c11b6090b0f85858ac2e16169b3180826fce6021f7b0b1d8231c199a2dab110d82352e6031e4906668b9d2c6030d7512ef9a804409e3e2f3300823547ebe1f1f06388792416f6177b0fed830ec130e1f871cac878e42c7216991ae485e1447ee0beeb300c352413521fa905d48a6fad4030a71064e8aebc3c91520192ef88cfc457e2d7f05388792416f6177b0fbd833ec3fb60c3b0b1d82cec13760a870f138785c3d8e1727044b821ec2f4e16170f668fdfc1a921edd04e9832742c5a09130589833745aa60cb30fde87e541752209b19ef87bcc54de0ad29e7fc26143f56086b048582c2c3c160c9b0f158fd7a7eff1edd04e98dc9c11a61fbd19ef88c8454ae2f4506594b5fe409e3e2f05388274c3c920b7b0bbd87dec19f61fdb061d858ec167617db04dd8229c17f60897043d85e9c2c2e3079046a8aefc3d3a0cb3164b8582458cd2bbf86008274c19ba2d5304f98ee9c63ce388310f34a6fe3c92177b0fbd830ec2c760bfb0bd38c1e410d12abf8fce82ad42f1922bf86a48274c18ce0a67121b87f6c18760b7b0fa38369c3d4e24130f2449cfe17ee0c771b228e7e46881233f9e1f8319c14ce16670f3387f6c1876163b059d82dec3e8e0da70f5387bec1a761e49130985922787f3f2b05bd87dec19f63fe30fed858ec16761e17046385e9c2c2e33df19cf8235267bf0d4904e987ea411ca2471066e4977e5b562b069cefc7ffc3efe0cff041b857dc145e1f9f0eef85bfc6c12175b046d8242c3e16162b0b8585a6c533e1e1f05388bd7a7ebf3c5f04004bd7e10021fff0f2482dec2ef61f7b047d833ec3fb60c3b0b1d824ec167617db06338785c2e76087b04638309c2c2e305f045f8f17e568a39590f1e858e43c7216d911a24c17e1a9209d31ff18ce7c11aa08e505d48e7bc1965339f8f6e8274c2de60cb3161d87ef41226372694cfc31c41aca1e4905bd85dec3ef60cfb0fed830ec2c760b3b04c387e1c118e16171a6d82352513f0d1306594c27e1a9209d31c3787e5413521fa9047282ea441361e4905bd85dec3ef608fb067d87f6c1876163b049d82cec2fb609bb05438789c2d4e0c670f0b82a5c2e760bfb0f6385c9c2bce087b0b1385e9c184e161706598f3bc7bde0ccd16d54f7be3ffe39ef0b7f4d7be3c3624cd048d4e7be18021edd1ff18214c3f7a0a430b69857f43bfa0a210ffa8a7dc16813cef94778c1e42f460c31050682b3251df1ecd16b787ffc2dfe1edd04ae878b416261fbd10088214c15a53d6f867e85b4a5adf09d316d58337415e61ef30f6e858b43c5a274f0afe82b4c40a62a6f8b81827e4180208cd0ee8822d42d021f509c37cad9c426e3caf1157886bc14e20c9d0f2488b64575f0b7b0bbd87f6c18761e2705fd87b1c2e4e15e70f6688132435f0ccd1875823546a1e3f2a9357c7b4c4d360b930bc98ab32455f1fff0b7f4f2be3ffe0b2d121b8813c6d9e16091f17823542dfe252f0438879242ef60c3b05fd8274c5f9e31e70b79832ca4a5f09d317db88e3c19661e9d1dc74f8be118e27b70b1d821c43ef61e489517c7b4c2c662b511afc4f0be16c6085b062d8242c1616172b16a887b6c7d42093897e7ce73c142a2fb704388792416f61f7b0fed858ec1376087b1a274e73e471e08710f2485dec18760bfb12274db3e2c920b7b0bbd87dec3fb60c3b0b1d85f6c117609bb05a382fec2e4e0897043d8231c769e08d493a7c29c440993b4f860087b7413a60a71152785bcc1966099d04348f3dc3f7a0b5305418320c3c2a1691177d82d02549f0c011227828545f6e16811a27c5a4440cd244f84e9832cc471e099d16c44813e3c2e2b630fed858244f1f0b7b0b244ee3e1802160906d689c9a471f0c0104e98f9dc2c920b7b0bbd87dec11f61fdb061d858ec127617db045d8261c188e0b47045385a9c12ce1e1705fd87b1c2e4e15e7044b85e9c3ece0b41065982acc4a1e380f0fff833fc581d350f86668886a4a1f1ed30fff82d0c2e861f7f110d8f7dc2c9a0d7505318296c139a1f0b048d82db2581f1fff180787e7c701f221b06668f7da601f1edd1a7b8f7dc14e2099d1e7b87ef414ea0d5d043648fde2fca0b049efbc7a7444360cdd18fb8e7de14e2086894fbc2e843ba131f786a487aa4409a0aad1e7b8d93419260d2d05398263411693cf79d888224c1a5934f78fff835d410ea086d04e6829c4133a0b6d04348786c1236090b0f8585d6c14b61ed30b198301462ee0d5c94bbc24d43f79317792068593463713e779493830025cef08010f6985b543daa089f0bef828fc768a178c963bc7b4c1936175b04ed878f42c6617231871823ca5f6f09d30b798ceda4f6f0c010fa38ea04118d33b786008274c416e164905bd87dec3fb6163b0bed8229c10f608c70b1385e9c1682)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ca1063b5f02610a60ac50bac82b94122a1fb714c28ced418ee17b70f898281452522104a804c30041a923fe317b18cb8cd2e16ff1867b95bc4ede226fd063b97bc41216175b30f892fc618b60a5b058587c2c1b16086b0bf585c6c12560d850b42878e414fa097d0bf185e946dda0ce1054882a32c3e30d6314208328c68815ef18fd58216c58920d84bb78c7a4c95e156f1850d8586c12160b0b042d87d6c5bf94af1a1788594c2dee0ab5045650bc63dba17a30fde8319c486e1fdb0b7b82dec1b4e0b670ff387cb43c921e4305ce85b4c81e30c2d066e5fdc61216085b35a05bdc617fa09dd26b88242c14d60a1b2ca88840c432620530b1d859243c921efb1f0985bdc176a38fca6b8c216c44060d62aab8c864c18020d4910818814cd2e3163b0b24879243df6230ab0b8c24a43fe20b40bf38c7c54152a360931288243c2eb61f5b046d8242c16161f0b0b1587eac2dd6166b0b4d9d1c43c7a08c5050182b12e8e377b1343885a1488e30c77137e87a4c158968718b4c85e641b320c770bdb825c43e2609650f248ec24148977b18630878e42d320b7d0bcc8366413ea0c770bdb833dc12e21f1304b29314447620a44a6d8d90c42c3274d10b1d828ec3ef608270b338305c8d62360931288243c11b617250f8595b442d360c612898878f28d63773131588e30cb4a16ab18f6e95a44c1622977060658ac63dba087d0fde8243c164a1725063b82adc2f3270b1067b982c418c23cd10bc45c2c64e923cd11afe582c6180236d92b48834d4101a4f31863a82d02ee63090f0f69958c4a1a20cf72b6883184129a51310f1e8326c1536169b048582c2c3e16085b0b358236c16c60d630fe19a4c668821e730bb982b12a263087d19d08778c3e260c770bcc938c61b0a7f810f1c558c6156e4c310bc48252c2e96090b06458326c1a561e3d0f1c821f42f3228a119d0530c618c227492228833dac8630bfd3be8833a41432095512a08af143df6094b0b1d8242c121e2103053596542efa31edd30689d3442c760a3b0fbd8209c2cce0c170fde9c744dba20cf718fe8243adba30935048782c4cad221f53060687a4c18c20ad913d48b3f2e3a35ad104879434419ee4b510485858ac10b646d12b68c792414e23a8ca368c3184129a6b50ad68c2adcf9a227490bc48252c12164b5104875f34619ee090f058993346ad2216d2ba68c352413a61efb0bd38345c4f420add044e8327490a150d1a6289c542c1a3360931288243c3eb617250585859ac2c367b51382885bdaf6a30d492ea88274ad6a326990b1c52d461a9209d305358286cd2a216f72ea8d65444206163b0f7d85e9c1a2e27a11cc282b72b2a31e931a415a546136a605104565c5461a9222591dcc911443c9216490b1d87bec2f4e27a1056e836a416d20928ad28c793451856a518fda821d43f7a0b3505a058946172a5c511b045f14650a2175aae28c5d6c50a22bc4a628c30042bc217e105a0591462c7644518b338305ca32158518b4e82a7490a3246104945c146176a24833028c7a4c6a054051ab4882032ff23082304dc57e4615b217d90f1e8204c17095791866c82a02cf230c0114f49ee4613c20be105a05ae46100215f10fc48252c2e96090b06458782c19360d2b0b1c8336415b229c8a2c8c2e642f32599185409a6462db21e3ca4c8c35d4e3230ccd155a546463dba569117b19fa462da6080d06068320c2bfa1fbcab48cb0a43db966918b7285d6451f97a9184008598416c20a80a548c9bec3f86367ca948c2004133631290b458598416c23328a648c7ef43c260cb2aa48c25243d3e0cf70aeb82722b1230ccd1cf85a2461a922b6b3d885c246f48253110b268a7842c760a3b0fbd879242c926b1106a48f1d4f62308d513ec8d012d6230d4906b49cc46d2820928a988c243c3ebe0bff0aff82abc116e0d3f04df9bb0414fe0d4928f082a543d2a0d9505ca8d8242eb608db056d8242c3e16168b0b65858ac10b6170b0b4d82b2ca42265e13908cd4e41a915211860082524abc20c691986827242c761ebb043d8301c160e1e8706a38231c2f4e09e7046a9550487c20bef05a888d3411d21dd1066e8bf64101217110f0e822742d526921065887a44520143e18b518798c17860c230f1e823644a4155e186a49978612520afb0fed82dec3c9209711faf87c7aa3c30c0106a4908848ec20929057d85bec3df609fb0fed830ec2c76093b0bdd82dec3e8e097b0b43828ec2e0e1e490b24823543ce2388105a08d12c2c4209a106029dd8417de30a112e8820d4156a16a31c1e93d8672b216f4bbb0c7be416720bb90ee851d86180209490f69831a4661a163b0f5d821ec180e0b070f438351c118e17a704f387a5c11aa0ba5283087fe4100a099505f7835bc469a0b5117ec8841419ba1dd10b39878742e221e9105dc82d043bf217db059187f6c16f61e4906589918414c61fc338e0858cac8c30949042d8316c12160b0b0fa587b2c70e15061840082524aa820ab5345082fbc5e423c910b518272410b60c5b048582c2c1936179b0bad82aac2fd61edb2350835bc18460c9106dc85b94fd421e1d05468370416fa25d11a948b44c3db21e02bf50df50466360cdd0f8f82acc173a0859163b51a862f4621050fb2825942ce61e5d198d87c7cfd021e1d0fe1836cc2fc61e3d05fe8368c2be61e93046c8780ad1430c010f6e88d3416a20cdd17ec823a43ba2089d04049a4843d220bb905a087be43bf20d3b05ac82c8c11060b3b06b18799c10b61fbd0485821f41936179b0bad8b44c3c061e3cb490c30043dba0b393bc085e4419ca1ef90efc879243f82088305bd85dec3fb60c3b04c38319c3f0e0b050fde82a4c1889422186a48d4e418020d49049482bec2df61efb0afd87f6c1876163b059d85eec16f60da70ba387a9c147617170f24859243ce2388105a085884134269c10ee897e04a30217110f0a82fbc19ba167312e88f2443c3a7e81041a8316c3f862db0b4e0c7fe4bf020beeb8e0c5d6c15b6090b0b4585b2c15963870b760c30041a92) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdab0f3585f2c13920af10f3487b14131276c90b9082414a87309b10540590e6199a1faf06c896fa418f16839869589fc413117039865189bec1ac60a5b316c95ca2bfb309d3064e85b741b4e0ba70fed830ec3c2e0897065982394122653d99dd38ce82c7b309d31cf88d99419661e9d047285b7411aa0da7176287f6c168e1e14b4eccb9e413a549d98b15824ac1a56090b0f858322c13560a6b0bb585d2ced92179504c48221412095ad9937d8358c61c67a91052d98b6661625ae8a16cc7d2c1996090b0f85858ac2e1654d98b4d94862c9b32e7510385136618021edd0fff9216413aa1dd50b4f8577c17be0c3f049f82af411de1edf059f8582ca432098f34ac858ec3ef61f270b248792418120a7106a48274c125215fb059d85c5c196679598489822741459695986a48274c2f461efb058385e9c13ce0d1704d1832cc94b26fa9060f87a4c16ca33931b13824a294b309493a2c82ce42f5e444918718ad2c13920d293dcc5d1661a9266190b2e824a43d3a0d9105388a6fa90b309d30fff98e64fd321f330459823fca4326fe92d7489fd472b20ccd055f5ee661a921efb0f43824a4182a0b510efc58e6613a61fff059985ccc15fe0c7f290c8593c2ffe160b1786966663fce16170fed82cec2fb60afb067d8a14afd331fff3a4c95a6410be160b046f55a6613a61fff314c8582c1816167f05df832cc409e7218b14cd4864455e0a7f0bbf8793c409e2c00ba4cc7ffcc1327099290c85bfc2efe1e4f2d4093da2e1330d49378c8274ac1330d4904e994c64c2326f198f5282694173e08d50463858ec3ef652190b47879243ce227b6a98cc30041a9209d30fff83074143a167f06df833741b4e17a70fed858ec2fb61f7b290c8de042f1d6119be0c92864a4326fe9044796ba472b2719106c759866ad920c1510825e8661b0e0847058287e1294331fff390cc7e3ca4337a91310cc58e484335ae913465f0663dba1fff064496a04dfd2087d2ff496ba4177e3959121b822fc3f7a16531ff18bd8c65c631d2aff4c21f4afd16fe99871878f4569668e8abf4dc244e5d21e9305c99afa2b7d30af90ee85afa613a65ae91cac91ba4409e0cb3207492504abd24449050f5d7a62e825790aaf4c20041a9249410fd78287c3eca17991a8d830e412521745066c87bec1502163b04608ce843bc60d84a374c2bbc9322173ead74c20042c7228b12bc85cba612926d6915a595ea413921fa50bca85ca43e520b290bcc82e1414fa097d05465a3a615b208010f628780c194217f0a074c2d94d7517f698fa5980a412166848a7b4d35a4e1222c010f0b8345c2e2e1fdb0b1d82cec16f615fb31b4da4a43c9143698be087742fad309e505c99b5a619462f26a6b4c5d549f5209e50f698328c1ac6085b052d8242c3e16164b04d5829ac3fd6175b04ed824ac98d27c693134825cc5cee2c770bcc8ea142c0a175905f7589a670960b9d34e45f1a69e52384b0bce829fa98d3446927948e12c2f3a6fa8a234c7b4c165a6fa904b98b9dc58ee16050f0282fbc1ade175918b45bea6569657a8a7d4c200411024328abd4c2004120a76c90662822842fe16ba98f6e8274c486e204f1bc5832cc2c920d1305bd85dec19f61fdb061d82cec130e1f870b0b82c142da63727121c87e128353080104a485b543daa0b7706518358c10b6090b0fa587fac1392085d0bc65caa6144a3a850f69858ac1256090b0f85829ac14b637f90662592a62c162c010f8f8785c1a2e17170fed858ec16760b7b051d857ecde5359290f2453ca617260a7ebb94cc81490815729842d8296c12161f0b0f058326c125639590f1e98ca615b21638a194c2004129216310f18824c41a620a010ba497724e9925048ac94c87cc1a91692986a48cc346a15712990208e544728961298bf29c10411aa164918088231a9c5374d10b1d87dec182e56d0a314c21747896165106018293294530919068c830e2a45308010b6a87b542dbe0ca30bce8e68a98531fff0b7a87bd42faa176ca214c5e7410020bb50f0182934e05317210f28540a62f3a77c8b014c7d2c1996090b0f858216c2d36258cbbe4c5c8c1326384ab3e4c274c3ff608070fed830ec3e8e0da7048b8235459c20cdcbee4c254c42055dc98400825243e0208810f18824c461c659c8bce4c57a4131159c9af648c6e2d39309d310278ea8ca6820cb30fbd8227441f95ec9842d8242c14d676c984f282b12ad930d4904e987bec2f4e0d1704948d6c419b972c985bd85dec3fb60c3b0f1385c9c3d9a092ca664c7f6c3fcd74c9843e83014121e1ed32b249952418ee17992f788242c14d6175b2ea48d104b6920d85043582c2c18b60d632aa48a3a2b6931fff053e8204c16c60a5b0f8592fc4123608ecaea4ca10410ca0c5b10dc90922aa937c490f69595263dba09d3137e825c43c920b7b067d87f6c16760c670f0b8585c3f7a0853144f8dc9aac931f15054a8d8242eb61f5b048582c2c3f56166b223890926e0921684be24c245413ca1633142085f8c18b621b904c2511262f8608590bd28a7e2d093085b17c052126180a5048b824c35f413095049abc482adc4506092526d88333419ee778993a49a622af1322832444828949e12090eadc4c352413a61fff0bd1833742cba0a5d0494832cc11ca0ab3048985c7414e60a8d069187ce47dd96989855b98624fd1251898f4a98942c3130d890b4a85e22fd13094b05a585d2c12161f0b06458326c14b615eb12ad56a261a92585104e952a26a512164d214454a2691127c892144c28949b617c89b64496224121d6c89855b82494891227490666833da8913178911888be02b1137089051293c2291131e953f385c226144a6088a844c7f5461a1608997c08296c3e16092b04f59dec29e136f711bfe821f4b61209cd343890c22b6130a6b0b358242c1616085b0fad987c286131edd0f699bfc45e9a0bc305b18216c18b60a5b048582c2c3e16172b050d82aac10d6092b1d42940243d267c090fde8319c486e1fdb0b7b82dec3e5a1e490bce825c42c66) (ReplayFast.packedGroup 6 0x1ed3214a87b241a6e569505b18358ce7ca08231f1e55a5610b60a5b048587c2c3fd60c9b0495878f42c720803277c50a563da66c15350a87d8c11c60ce30571830ccdc2a41150b1c878e413326094b84ac30043dc25e14b04ac200412920c2305b18216c18b60a5b048582c2c3e161e0b0fa585cac14360a4b055582d2c13d6091b128882a041a7208a10550832b43dea4c2912488262412da1fb104548319413714115849587c2c54e15e158ef082d02dc2b1e990bd2878e4ff021e84b30ac20042c721e39066c8c522d42b3a71250ac216c95ca2110a90ac79b43ebe0d9f3ee4970562c7674d0b60ac200412921ed30f18824c42d920c0f33f28326c1536169b048582c2c3e16085b0b358236c16c60d6304119a4c2cfcb1e3d39f28296c3e16092b319452f96bb923440b9f2c7b4c16c60d6304118200c2e462b88b6f2c7b743cda0bff043f9f724bcca09531b9385c0c93cb1f1313025c79612921ed30f1e85c8c100616390b15824ac12161f0b0bad85dac2c6608a5065285e5295cb0801042d8296c12161f0b0f05824ac2c721e390b6c8c522a9cb092b14588944289cb17c306cc8f782b1cb0b6306b185f0c738170e584008326c1336090b0b45858ac2dd60a8b3bb2c58e43dea3a531b1451d9673821e3d06b18236491814b6585699cd96faca16d2a9b2c2b4cc6cb75650b6950d961846170cbeb2c7b7413a60c530b2993242eacb1edd04e982c4c122679658fde8214c19656965866e8597414ba092906598c1e412263a10af32c7b742cce0c17056985b4c2ca63c40a332c314cf4cb091306595699610b60a5b048587c2c1936092b1faf5099612920c9b0b4d8242c3e160b6b06658924457a1446584e99f7143c6658250f4f832fc3b9e0cf70aeb8337c2d7e0c053e9285934119a76a536d292a44fee21ed3064d85d6c2c661fc305b19f69614b61f0b3aa25b696130649a5046a82e942eca0d650fd78287c18466824a4d2c274c118e0ac70b1d82cec182e0867056982bcc643576a584e982b943f2a0a150b79833bc2d4640a504c182b4c3fce0817060b87f6c1876163b06838785c110e0ce716a985ce454b61faf06119429612c63259042d5029612927e8117909cce41ac609c9042d8596c2ca2090b064585cac2d561f6b047c85e5414ca0938be92c252413a634811cf8858ec182e4c25046a899d415ca16f304f9833bc15a60add0bac8260c3f4e42d90b51824ec13920c7b0b28830c419f20d910b5587aac3f5e090b0585879345692085b1510530961a92176506b282ea454aa23f1061856096199a57c4b412cbb243d320c9b0b4d8242c3e160cab042d87cac9f8b33b53be2c5a8c12c557c586a48ee6488a2163b04638269c2f4e27a1056e87ea414ba6340bee2d06142c9a24d10666823343d3e0cbf0ee7833dc19be16bf39a28260cde8a16a30431833bc5d921ed304e98326c2d36090b0f8582dac199608db2a48892442c660ab306598785c3fb617bb0f8387d1c11ce1fe70b699a3143dca1794b462c5e8c174a0a65043282354143e64390b898248ade8b1ed306028bb241936169b048587c2c10b608db1be88258ae68b0c0529a2d2a44d6824345842d8296c12161f0b064d9d51612565218aaa2c7b4c17a617d30fe9859cc2ba6728520c28593449a27e44a0a2c333415bd7e4586668773c19ee0cdf06519ee14c70a098306028bb2419360a9b0b4d8242c16161f0b05b58216c2bb60ccb04b195244492209c306118ad2c2f2a7d850fd787a4c174a0cef05698205c182e0c3b0b1d8221c10f6643910825ee1612920be53ffc82724e70b0ccb29c2c9c445d916385860296b644d357d8584a48326c1536169b048582c2c3e160b6b042d87aac19961f2b0bca8258c47a209c8a0c2da7642c760a3b06c38591c2cce0c17307c91a1618021edd04ea8575477e20adeb942c30043dba4ff9066a857543baa16d70bbb8273c10820d4d04a48328cca7273051c2485a6c3e160ccb04e482f9410ba43390ff38305c3fb6163b0f3d8229c2d4e56c9318282d72e60b7ff9060291412c60b16450b8487eb43d2671390479882442bb60b0b0685514161ac623bd134d9fda410b60c5b052d8596c3d26090b058587c2c1916164b0b95826ac14d60c9b0bcd8276c10d617eb049587dac2f2a0ba53c0282354937208ef069c85f944d5e44d8bc02c274c3e8e08c70fed858ec3c2e0c1712a3832cafff31ed3058a835cc4d354ff98f6996be415ca0b150b8a877942ee61f7305f291be42c9a7df904218358afbf3080104a48216c14b6090b0f8582e2c3e961feb05a593be4139216310f18878047efa09890f2887dd414994ef98400825242c220911062651be6a9f25cf9046a56be692f269d90b1d828ec1b0e16470b338305cc1f15cf986a48274c11ca1fa91698553e613a61f47056387f6c16761e170433832cc3d3a16dcb07cc30043dba09d3173a8d994c7b20cb30f4e823942dba0da705d387e9c3fb60c3b049d82fec112e0c7b04348ee9c10622fb1124487ef413421dd906828794c3f8949798b268200412924c79058085c041422161104888328cf4f2084306028358af4f3085b062d8242c16161feb064d85fac109a16b50f1e82f0c5d414c79b23c8210c180a41a8b23cc210c100269b93fdc824641a320c050570828e4458a092abfdcc328ce6720c0505708358c477a085b062d8296c2cb6090b058587c2c19160c9b06b5824ac3ed61e390b1c8fd7c2f2a1e65065c83664d32228e6b4dcc328c8d7149b984a487b4c3ff22041179089a6c10b609c904b98242c15e21651182451ae6100209490f80858c43c6209310698828044e92484906028233412da1e6d2ee48358c2dee087d0fea82f0ca2620c5b052d832742c760b0b0f8587bec2f4e0ae7068b8325c1b1617eb0b8d82d2cb7120988b99cc265449223d8906b150ce613063849056982a6c3d260b0b0aed823caca73099512488332cfed21f0b0b4d8e122e27308f3209c8a14413b5413984008252411e615db0eed82f6c16161f0b0b458342c1196))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x921135485e643c7a0bfd0f9196ab63c061e932ab852ab618460d9916de54ab610020c39069085b8415821f4113468352410fa0bc30bbe82a343cc61de30f0e85a8c67420cef2056c58ec3df60b070f4385e9c13ce09293806833728e5b0801269687a541b2a36090bad8242c2c5616eb36968eed4f9996d2da514820029a5b080138969f33412320d190602828943da655cd061c5c4b610021ed3056a85b5415ea0c050b75827ac707a090b0f8585d6c14b633bd05b15a8b63ffe15f705178777c72b20c05327a5f0b61002602d056a85b54113e09f50b758242c2eb63609060287b4c7e6233bd1c1e580b6100249cd048c83464199e73cca7e6c9844129577cd8b9282c94161e1f4f0602828e4d79b162b1582878aae79b6dcd06ca8d8242eb6090b0b15828e2db9b1ed30602828e4ab9b162b04958242c3e16175b052d978d2939b1fff3e66857dc3f3e46cd0fea827d42dd6090b0bad8d824180a5088a366dab34180a57752e7a5ab3617e617f306ca90a32a59b3591042d58b3616f615fb2f065f336180a4cccae66c247417c60db2a666c20041292754d0518858c43c620931069885b241b2e09b70f3b85ddc3dee17f70507828042e9277890644828649a9a0c6121a6877cc3d2a090f0b9299fd2869b50892bba87bd42d6a37fca6a6ce30ce619754d84a487b4ce51a0c61175a9c93417861fd5057a8e56419c21f613fba8782c114a16a504858262c19560beb042d8798c55d20b8d34fa5c93612921ed3254687c94114a0ca5055285a9411ae09770b678327c2f3e0a5f06af87d243ba63959057087d843c160d0b054582a3c12160b0b0b45858641896085b04ad87aac13361e3d05fe936342c0a0b6f046c8ed429b1b3f4d0ef987a543ebe1fed0b9285ad415ea0bd50bea8304c2f623cff13f6955c4ea1a17ef04b887c4c3c920d2d396485d7418a669c8a546d93d472b1728dad8687a54be1a488ca146c20043da61633327a85d6c11b6090b0f8585bac2d3609f527fa87bd2911b70e50f1e890f43bd6168b059598ca2be1b1fd504fa85bac3bd6090b0b458782c16565ae8ad86d73d42dd630a504f55cc3613da4848a986c32745e09630d8bdd821ec3fb6163b057d934363ef66368ba86c2c9c2e4e1fdb061d85f6c15f6177b2906524363fb6163b049d85f6c3ef60c7b1a5c5783613da6368b706d18342cdd4e0d86a48274c3d4a09a5046a51836190e7b990bb28364418f14a0d8fc4908341091520d86008ac2c1a91420d8400825242d6209b11cc853036113a0913069655036182a0b510b2e823a410da0c5333e4520361252700d860a88d32a01b0d4906e485d94c6817ff584008252413e22190a7fac20d43c7a0db5054059fd6100209490b18878c412620d310ba4907d4156d63f58f698274c13861fc30b19859cc420a6619065987e542eba091305395a7d612920bc317408ba8419520a90a0fac243c3fda4a8924449ae546afa1fc325f259bd61a9209d30f8e9a592b5eb4af51cac94bd295eb26fb06e18d9f2a5eb080104fa89cf43de97cf5ac2a9e3d2b9eb080104fa87bd43faa08353eba593d66cfa1fc3347a5e3d6bf2a70e50f1e5a3d63da6170b150c88ef43e1617231dbe5fdd613ea0af51cac8a8643ffa23bcabbac7b4c2dd609eb1c1e8242c3e160c9b0bad8296cc6eb0b6305e197ed2faeb1eb536ba575d6b5027090b6bac5ad453014d7584008352412520b51060a88d343ba208e90bc8823c42e8235a8b0baccc6c125141758400825243ffe0b010b8083044142216110f08824443d920997042b87d5c2dae17d7041b858dc166e0c0527da531d643f2083105a88b362c8eb0a5d050a8314c2be55875844e8d1f2d0eb0a6b0b358242c1616085b054d87d6c53195fb58f1e85c8c6fa14fb5bc6a83184a86a1619381a912d43be61f15054a8d824116e175b0fad8236c12160b0b0f85832ac3d56081b0b4d878f4e96a7eb510ac85814157209570bec82de2fd6b34810b1d828ec3ef608270b3392ad42e4a0b9705709aac42bad4ab586a49b9542bae0ae1385a82e5c2f763c752d4099902e96b24d10f9185ad4109944b5a05a85d54580248d519e292cd2e16b0ae105cb8c3d440e140b5a46a914d4ae6a0ae105cb9b4d44fd957358aeb822dc773244510b1d9b4d47ec54b3584ab90cd43c7a6435064d50cd611b208a3181c8358ada6b160510ac8255cb86a71291517514d63da61e55271a878f41936169b048587c2c10b608db2f1ac2d8c677a0d62a71ac7b7417fa743505cb82b842bae34810b1d8599c3f7a093516f8832d43e4629d0ae1ac2994ff2208231c3c5d0d62e4a08b6aa1ac21f4d069643584858216c7c8178358b929c542b06b5a813d205a0d62c325fd5381ac22dc17da1fed0aeb82b84172d5fd585e195754a7aa0b63062d82c2c155673d510ac9c75497ab160b045b5cf561b321eb8a9eac77cc152a360938ea85d6c42b2090b0655826e2abab24d1175087f5417d62f9b34eac242c2eb63608b8eac7b746902163b051d8209c2cce1fbd3e6a8d824116e175b048582face5aa2ea1372a8575ae5ab172505cb82b84c16215d6be6ac2d8c18b60b0b0bf58ba842bae36d905ea82232f1ab0a252baa563562f860d9914fc5235649a25f550fe182d8c10b634033d3c57d5661367a7918e353d562c760a3b384a55d568aaa36090bad87d6c11b6090b058587c2c2c560beb040d85a6c2c721e3932aa966543c79555585f69b952caab1e7d3a2a5155694aa7e550b15824ac12161f0b064d8296c7e9a1e3cbf2ac58e415b237fcb72ad9e447732645117805595618020d1719e2858ec17c209e11d2852956a8aa0b63062d8296c16161f0b0bf5824ac3c72745585be82232a8ab1e7d0f1c911562c5624cd049556156c0aa0b631fa88296c16fa2ad0b02ac59f43cfa239104fa57e56ef2a1ffd040188d82ef2b0d631c1e8296c3dea1f0b0b018c842d72b0b631f988216c14b6090b0f858326c12561e3d0b01858e2eb2b0b6306b19cf9410460b73161c566562c0608030426526561292) (ReplayFast.packedGroup 6 0x3830a821cc6344779604386b182d8c2e463ec8afc1c5c94e7b96f83864d85a6c1336090b0f8585a2c12960ccb0545928329707498304005ce0e3c9e17ed04df58e0e104e4450a1c1d4a0c10917d8384e985b4c15a6091312385d60e1a9209d3052e859741966092904898bd1293070ad50b6a87b54c307160104809ac0afd0717db051d834ec43261fdb0b1d82cec3fce0d170f339cd92d50709d3060587fcc1965528390dc8352ac5070a3b10e8858ec3df60d172d4489e82e9070d2537945520e9e621fbcb241c2b4419a20b6304a487b4c10a278bd04e4859942d6608230454828942c7217950f1c87914130a0c58bd81c35243df66174b581c2524b006440320818d8242eb61f5b056d8242c1616168b05f58206c15961e05169482ebc184643650446832a4e405410384a4878145a520baf06119080c16c62f9b042d8324412161f4b0ff59c80e139216a30b288213284070d3f04218337c199a71dd0bf582c2c18b677c4a201c31b4c57a3fc4ac01c2344bd7a60030f475c00e199a64d924a05800e1a7e1fed2a368337c1086507d323e96a04c7ba1ed32efe967f4f3fa0beb0bf58242c1616175b062d88832bbfb1ed30ff58206c12160b0b042d87d6cbc6979fdb17e967f612921ed329148328c83520b2d06b185e34109a0b49042d825cc3ee6090b05c58592c14d60a250f2885fc42eb21ec4b17ec25241a921ed30fff9c5f4173a0cdd0f0e85c3486ca1f0d0fe182ebc2e2216330bad87d6c12160b0b04c58216c11360a911e4882d243ede0c5d059698c343ba20d5105a8824a415f616fb0afd87f6c18760b3b05bd87d1c4236097b0b8b85924674a0888b8bec5e343f1a16a30fc89d9f4111a1711318687742ecfb09490f6987ffc18461fc30b1985d6c3eb6090b05858262c1636178b0f2882d2415221f0d04e685c72c8fb0c611f4c827ac3e160a5b05b187f0cf179507d9b0485d6c3eb6090b058585bac17d6178b040d8fa6418c208432d40956f4173a630d21de87874a7b943bd8b8687c343f461711042687e443ba155bd86a485e343f1a16a30fd187e443ca2088d063485c44125225810ee857af69a7a0cdf295e8d8242eb6090b3e9e51af61a921fff05ce8317419ba0c69105854af6857a62bd842191cb2857b0c6d0f36834fc2dbe50bd3a5ec7f0ca97b0ae104218bd447d3178bd8f698210c7d3216eb1ba28e0f2a17b1ed33e9e8242c3fd6175b173b858cc173a1673065194cf42c765e6504c182b84707a3e98a99ec274c2f4e0d17191c5f4f62dd60843057085bd29a7b0ccd2aaa834faaa7b7b910600594f6163a0db2a29ec58ecbcc9793d99718ff8cde51693db4ec8a782927b08010ef987c54152a1e9506ca82e546c12175b0fad8236c19b60adb048582c2c3e160c8b0b4587a2c1296162b065582fac1b36085b0f55859ac3f36170b05d585a6c11560acb323694b7419aa0ad50f6a87b5c16ee1f770ae782a7c13be1fdf0b1f834fc17da55dca5eec2864e7bb29e9286854f7619ba63dd86d385e9c3fb6163b057d937763ef65e0cbaeece28419b955dd8b0c83334e3ba1e552b6e83184e7da2f00b8eecee64aaaa67910f0291144175e163b21b2878744f4156dd84a482c942e4a081f0f47821243f1216b11dc854b76e2ba785d05aa87954e1ba080106cb9f574750a163906608581415020d570f1093072e1bb080104a491d74146216310f18824c4136e177715e285fb49111475d84009f574750a1639066082a043c424c1d25568a1a2fabb08012cae878e41a420a810fa0904741a720ab91434565762fb247ad1ae48a1a2e2bb0d4904e983074143a1fd70f7b827dc185e15df04bf82dfc2efe639d05f685e3c14321725066e8369c2f4e1fdb0b1d85f6c18ce0827060b93144199a5190bc2ec30041a926d9d0520859041a220b110b148365c126e1f37065b82fb4fb3a639d0bcb82864199a1fe10fe88ee6442c24450b1cedea44bd3a1638becec5c94a4321796b6ced8a743cee0d770f6785a7c3cbe175f046f82fb4199a16193f4e986762e4a52190b475fa76dd3a4e0caf4edbeb43c716e9d8fa38231c3fb6163b0bed8209c88a20c612628858e43c726fad0b4758a761002094927b683184803a6f1d0518858c43c6209310698826dc2eee17f70507828042e922bc5050c85fb490916f1d860083524f522781d050c85fb4fa3a1e4104a082cc42e62080f0f07905b41a1d7d1db90e968749c3a0c39310e97074dc39651d9346914761a92087d05e185df4151a1de30f0e902b46741411d846c85a8c4d021e3cb70ec5d64d8394e1d840085f6419820a810f1093074a4395a1d8bff8bc3479060c16b90ec33344fe9521dbe0e98876167e16af2c1a5f076d83a5c1da0a291a12d83b0ccd220e5307619f20b791ce0836641271441d955a931b2f03b098f06278593c3c9e170f0b5b85864b4d9401d84aa937b4a3127a9104c78313c2c9e1e4f0b8785adc17da0ccd25f6cfd8ce7db163b29f6c28ec104e166735585f7b610020d2136a097e429bdb08010bf685c941a4a17ff059f877fc121e16af068787c7c199a3f630b1d828ec3e7616673676830e41a420ad90bac82a043c7a0bef051a87d04178626b50546878742db96ced8400830043dba1699066085e643d320a810f1e835bc2c420bfd05a087ef43d220b350f38828829edb16390f1c85864bada6b6d0b928243c84316b6d840094624df5a1e4f05928323cfadb0b992bc8575b618020d492f368790412820a31059885cc4101e1e0f06879beb417da16b720b6c2924199a2258af36da9b4a3126fad04c78313c2c9e1e4f0b87969b6199a5554b536c5fb410020949210c858c43c62093104db85ddc91114c6d8ba782fbca8db0ccd372a591b6137e1f3f055f833dc19be0af705e787afc3bae099f056f9aeb4c4316fad840087e24109208a104e082a028f5b0c2306cc89e643cc56bad86309ea444cb20d8f1584828642e4a71ad0f02858143f5e0cef06118798c73820d991574879e4187171ad840096a04a55a17d9066082a041642)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd29049483054469a08e8a8d9c35243dba09d306c38591c194e0c172c5991ccc15e26d330af78c504163e0d292f3287c4ca1a633a1046997b4c15fa0c5304949e8642bf60b65059d89082b16709533ee48234c674e1f130682582ce156a1ef50b75857ac12160c8b0f0585d2cffea0848a399c5b94d3257b338b8a89244158a3d6904655ccced26653338b9282c94149e0b1f04a69b4ceaf2624912a6982bc462821fa50b5890e0c1309693386a49764c2bde4f9306a6900cc149e5a8125198305412520afb0f7d87f6c2c760b7b051d920ca94670d492c19858ec3df60c07058387a1c13ce092905a888d3411d208f106049664ab0670a3b0fbd920ce2c9208f1175394d0410fd403386a48274caf2624912ea9858ec194e0c1728699c34c10fe5e652a69823c415e23141069497b4c12520afb0b7d857ecb5a61fdb061d82cec3cde1f470b4b85c5cdc2a08d538b18e6e4163d5ed38f6e8597416a2540d047482c0ccf920c53108156b4e13a60afb0b7d857ec3fb60c3b059d87d1c2d2e1717046a9c58c7cf154d3840087e244b52174b0645834ac2bd65392b869c57c45d4d50d386a48274c15ca1f95060a82854aca60af118a0834a412520afb0afd87f6c16761f170b8b832cc1226089d29ec5754e12920d490f5d821ec3df617fb060382c1c3d0e08c70bd38279c1a2e465305728305412520d2904e482bc4aca71f8927e682b128ca70c0106a48274c11aa0ba52829884142eca1f653a89824a419e61ef30f5182d4443261dd1047487a4417720b410bd08f0aaa0a708010f378308c88466a131c949638a9f2708cd31419ed0aaf2708010fa58332c12161f0b0b1585bac2e1653939d299170c1501439384a99a58cfb915d93bac98293ca7c64592bac9dad8c2c9a4e1322c9cf2443e2a6992acc9cba9c10fd69938bac885a29327096530c05c64e18c20ae11cac8293c3c160d0b0b8585c943fda5a81048582c2c3e166b63065587eac10b61eab0b3587cac2c9a68930af785a8c79221e630f8a8308c127217590bbc5a24e1a9209d30b3c834e4a2261e6f2d89858ec3df67513049483054420a1ea30679955c2b6271f7b0f2485924196208f1056282b94122a0985058f82594ee51751386a4821ec3df608c73dcc824a416a20c1521a087742a2270c2305b187c54152a16b90bec8f9a29c270801042d8296c12161f0b0f05827ac66f96a138f0585c2c12161f0b04a5832ac2dd61f2b042487bd48b860d39065882ad49aea09b9043f8327460f2171104345804e3da65ee305a185d0c146e0bf7060292f8c72b21e0b04858216c129a1e62a5f1c2894dbc573e3b971878e2a7c7085b052d8242c3e161e0b33115b78e1002094d0f318216c14b6090b0f858782c125609eb3bb25c78e83c62511068a8d4a283c7099911f09e70abdc71fff3ad1820dc2bee1f9f060294b8a8dc708d90fac878f4c34627d1064d5cb8efada1638a971c2894b2c562e38b7285bba85c70c0904745f38e3c2e17170fed82cec3e8e15fb23b18235289c7086914148785ab1c725a90fc4898a4cc2970e38fff82c943c3e42d9396189244df064f63a90c834ac1916174b250651d8e1a921fe905f4824a2d6c70d49064487fb4b50222ed10388d204d122163b06b4828ece621556384c98780acac70c0104d08df82f2c7172505245658eb4c66462b4b1c234c13b249e4b8b1c7b74bcca0c53323a8240c42055e638f6e8297418a60bad056982c0c420546638b1c894a452a15a6384a6891f472b25af5054588ef42d161f231ba45718ee12a2852b631c58e43c722021046c9868ac8c755a31b0485d6c11b6090b0f8585bac2e16169b04a687bd4a5ea24bcb7d1c5dc42e6a0d2cbbd1c2004129216310f18824c41a6217f70507936c2e7474e0d3ed187d1c7c027094bed1d38343e8e08c724868331aeb475ec32e915568e129a7cf4b2d1c20041936099b048585a2c2c560a8b18885468e2be208c4b0d1c200413320d9914c057a8e2c0a3cf905a753a8e6d223608bb51d9a8c3dda15feb351dca8c1a6e41752d51c25342bad6aa385558a6e43c7172a3b15187bb417fd62a38f769828c137d7ca386008352413a617db057d87fec3c2e70a305a0824a4196609091e105c28e180237b506a45828eab861e610bb08243c1a7e080105408782c2e160a8b048587c2c2d16085b046d8266cda45632385ca892447b126c22ae91c3534f9996d2384a69410a9a4761c306005d48e17b217c4aa91c7934927a4122a291d688c824579238bdd821ec3fb6163b0bed8319c104e6ab0a091c7934c9ea6b41042d8296c12161f0b3311c7d2c1696092b2a615688e172a36090bad8236c12161f0b04a5858ac2e16639cb611c7934d6814c23935a835442dba530d04185108e184609990f1c858ac3c560d2b048582c2c1916172b055585d2c1a723c50bbe1c2fb480a157c3b9e18b312cf87164305fa51f0e18021edd0bd18245c522a5654b9e1c289c7f8216dcb1e1c326c2d36090b0f858252c19962e50bae1c7c4c108955c386a69f0b2cb871e430fa95170e129a26a2bce1c200413721ec10b5c5270e1a9209d306768d612c387081105a08f80419755ec384a6905d2dd870d252c1a8b0043c2e17170fed82cec16f615fb3a4152b0ec9867002b961c782c1516090b0b45858ac13361e390b1c85e644d1954c3924898e72c9870d551600881c42c9232750f0b5230e1a9209d30f7d85e9c4a820c1d050e87d72de87090b0f858326c2eb60a5b31ba8358af6877e4317628bfe4e8862874b9a1c20042eb20c391db1833046b015d43860087b74181a6a5104065550e16461df8b2a1c782c1516090b0b45858ac10b6099b130c878e2c2872cc921215050eb1aa7642bf21cbfe4608a2e7511085390e2c0a2ab4bb21d990c2cc26242b321d6354c4867a9105b082a2c7f52168b046c8dd22c4874a151f205090e56927c439d048d82489ca4764a621c2e84168174438b4e85b72a8870c9b0bad8c63288871ec10b9082a02b0870b431af45a10e12ea17f4a421c7b4cc086) (ReplayFast.packedGroup 6 0x415b0ba79796c9c85415b8b3c9b96cbcb717250b575b96e40e222ed173a9596e1a922c451782825a410615a5b84858216cd8454a5b8400858143c0a174f06a799e6cd8461f151b0485d6c3eb608db066d8e82412160b0b0f858322c2c561eab0b8585a6c115617591d428266449ba4c1cb3cdc216c14b6090b0f858782c1936092b16e485b942eb23a8504cc87a646ad14d9b84a497a6c2d92177705fb8303c19ee0ccd20cd82adc3fc2783504875066e124a0c053bd157a6e18021edd3d8596c6c13aa15d5064f820fc1b024145056f9726c131e092506029148af9371e4d30a15726e1a921fe10bfa8b7c42f8e1fc704138309c3caa1e050fed830ec2c76093b057d8785c2d76087b0bd389e8411f60add0f24836a45a115b1bac75820943caa62eb0666917acc7d66d1b210d5746ee7163e40b68dc3014b8163f631b32858ec14760bc7041387934a23617250faf5446e151e6e1b208dc2dbc4092738b06b15b86e180209d3135a9308c2dba0add05a0822741a6a373106598db6414ba0974a10dd4fac180a541b06309b08c3c9a4b6aaa0dcfd8c2c760a3b04138599cffd66ab10f275c06ec0367d690b195806e3f86086516255ffaed8461e4d042d8316c14b664f5048582c2c3e160c9b0bf5824ac9bda6218a9f5c3014824563eb8f69828cc180a2cb129f18213c2e4a15feaaf5c2b74113a2370a2f5c7b4c1b2a0b953f7582d0c2e860a330aff85c94a8d57eebb13587d7c2e4a0a8f25f683184aa7a6b9114428367ab5d716390f1c8336415b222c6a975c7c442d5162eb8f4f832fca9d60d9504df85c94b4460d8eaa75c301482460d8f0b92826fab1d70a2506029fe2c82d60c6130b587a7c197e6d6b067785814c4d6552306c79c254af165b6b8b269adaed8464b6bb27a9cdae10b60a5b048587c2cfad70c9b049598862dad7656b0f269d5aed84630a13f55595ae6c12175b046d8242c3e16162b0b85945ae2d362dc8b0b5c3334cf21416ba235949ac18be1e9f0666951b4e7ba1e4d0b028d964151e0b6f39c588124a4e5526ba135989ae3c9a493ca135c7b4c16861743065f83334e7ba546b842794f8cffe5446b8f69952ac2c0a1e053fd5828cc197e2cb129f19bc2aff571e4d3ed557eae2cc67a9105518782c2e160a8b1a548242c3e16168b048a825e4195608db04cd8cba2fb5709490f699a6ac114a0ca50b5287a7c16de09af20a19bc2ad3576aab335597c2c2d4630a106b19faae10b60a5b048587c2c1936092b16e459aaef556552337855eaae19de2cc906c75aaae19126f0b067787ebc569216a318509f10cb1ca4cab842d9422c14b554abaa3687a7c197e412306c796a04d6c6164d327a9b08cd0ea5dfd042d8316c14b6165b048582c2c3e160c8b05c58592c3e96172b0b55826ac18360a1b064d85e6c2eb609db051582aac10d617eb05cd87b6c12561f6b310c9f8ac2d467342bf15c33bc1a7264cb2fe59cf2c16461f230f1e908acc302330d05d2858ecb1aa75130fd7508ae1a920929057d85bec3df615fb0fed830ec2c760b3b05bd8369c2d0e1ea70b8b85924bf023eb917e557f2e1a923aa329a082dec3fb60afb0ffd824a4182a0b510b2e90b8ae79708010b9f9ad2c2d9a59cb2a4887e74f0960a81066082b043e82651d061c5672e100209490f6982d24e596179d0b1982c742cca0db32fc582a0412420d2105908ea14115a0d7d0f498db4ae59708013c2582a043ca20cc1056087d04149a451d05da878f2c9971ed3061187f0c17861faf184d858cc77161e3d0b398ad2c9e9644290b9f53d2e13a60b2d1027832cc3eca612904f29d262d69708010f6985cfcbc960d1d2fc582a041a423a8538a59e12c2f3a16330b328b12cb99a0c5906489fe42e2971f23184d878f417c6166506d95792e10020d492a48831a412520afb0b7d87f6c18760b7b04bd85924b8960a810b108591411115c4b84008330415821f412fc591474123a2bdabc25c20043c420b2105265212e89ca4a14b825c352412520d292aa291192ff17778b04df57e2e10020ac10fa082a32ef170ccd35c555e2e1476163b349e8a784142a2678b5c5d702c3ebe758ab9c5c216c14b6638b848587c2c3c160c9b04959362ef5222dc8bac5dca2c3e2a0a950aff9688c6c121e4f0bad87d6c11b60cdb2c1a8242c16161f0b0645858ac1956085b0f5585c2c2d3608ab0f2691d72e51715ff21459048c3c9d428b8644960d42c0a1e0505f7835bc2d461e4d361188ef45692085b052d9f10ca117090b0f8585aac12567342af85d048c111d6f0b86669cf74cf220d8f3385cee64b82a4450bd85c7b4c3ec608e3067182b8c18661e3f0b5f83334e81608250f2a83014b4160c611a40858ec147608270b339e82c149e0bff2b489df0cba860cb53d48821fc1a1615f11148822b2f417172505ff5682e17fe0b25058f91cccdc2a15ef0f379302cb817553d2e0a828ea9817792310425d02e180a5ff30f0288ca43cde0bff39ee8293c124a53e30b518308cffe71e4d0f3157fceaaaa0bfeb7f9c7b4c3ffe60130bb187d8c11c60ce30571820cc18660d370b9b8303c2c1e08af05af878fc1afe09ff067f85864f5e617f90f0288ca43cde5ef304a685a8c18464e130f3157bce72b21e0b04858216c129a66f38b51949ca8de71e951e485ebce144a0c05397992bce2c160bfeb979c2ffc1a9271930f769cccca6666fb305279c2543bc217db041d828ec1a761fdb061d858ec16760b7b0efd8281c3e0e1f4706d387f9c3e2e08070b4387b9c3df60b07068b8799c129a51730478831245d4e087f06048dd64125209d10f688c1e48e6608690af787a745105517386a49e58cc4e608d504d48a78412521ed1047488d343cba4e130af78841494e716a30f37949ce18461e62b139c35243dba09d30fca91ccc2bde0c15050a824a419660da9063887aa4774e0b1f06ac87ef4dc2a37271f7d879badf67094d2bc989244a9a608f13059821fca366163b0f7d8301c160e1e870bd38279c1a2e49c30f689d6ce1a9247330578857bc6282))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6967bf55929ea92cf09710f899cb243c9161678f699212c89ca759524ca5b99e569258e4a733d7e047d71766784a69599ea3b639592333dcdacd8457a67bf558f242b4cf0cbf06c7926ecf8cd72678b518358c10b6707b052d5f19e3ffe09bf0b929219c19de160535b1859346bde09cd04765a19e2f221dd0a433c59e43da61fff2cd39e69cd6c61e050fd79b18c7412162b0495834ac12161f0b064585a8c1936179b052d8346c2cc61f6d05e18208c3c7a46e30b1982ed4aac579a78b269d5aab34f61a70b268c2842d464cab36115869ed6c61e050f269aaaabd4f72c723539ea4415c20cbf0f4f95d6a8d4f42a73953832fc3d3e4aa78f2694d12e54f15ff0faf98a9e129a4bc6a153c582ce24e0c5f0f4f879b41b3e75270b269046cab7616053493826bcae4e77270b1d9cdac16c60d6304e182c8cad0d7727860b99c9aae4f0b252d9359c9ebcca4d272cc396c9e2fde5a6505b18358c17861f232b63878e42c720cd911635349e2fca4392ba93ca2141a9a692704d78d964790a411ab493c308c90960b62b893c7934a84e0cbf33139950cbb8e5ae92713c24ac3e160a5b36115989e13ba6a2706b188ef486896a278401858e42c56092b048587c2c3e960c9b052d892444d7271e4aa13c20043da64bc705a187d0c2bba17dd165895b1c10b60c5b0f1c858e412160b0b0f0585fac19b20a81041a9af1ab78f6e7b04005af1e3d82088ca5e3d11543c7216393ce39950c9b8e5dc78f1e9b71eb4b60c9aa6e3c20043cfa0b7d0fcc8d8a4a97979c784008200c2c0616d911de8e0f42dea0dc105405fb1e3c1623bd118c8242c10062330ab63c58ac1256090b0f858326c14b62cb10f1e5cb1e3da61f63047182b8c10660c330eee82f4c2d7e096d0570879b417fe087f0b0582534e20e57070400825243cde5c4704858252c2c561fab042d878e42c720b6306b18f24413860b230af79d51c164a0b1f05cc83364dc8d7547840082524ad0e163b06c38211c182e5e653b439661c160a0b1f066c9861cdc8f0a81068585c2c16161f0b0b358332c49225247054485ac459cd524784c48261415e21fa518a05711e3c161f4b053589244f08e40472223d1ccc2bdd7847840082c94163e6e87054082e6413624e30a023c2004950e1f0b052d82d8c1ac609c3059195a1c2c760d8704238305cbcca768705829ba1c150261870f1c878ac1616086b2cc382c7c13620d84acc3c7b743e26096538c3cce8415fa7a18b0c3c5a6417320b1f0f898aecadd0f0cd90f788b3f2ed0f17e536f255a1e3df60d17064b87a5ceb066475330c52a1e1696092b0f1c858e42d32770704008270417320989058f8591411e21f1304b29e8642c761efb060382c1c3d0e09e717808a66c2da275b2bb83d5e441001570784a487ffc932a0c23370a82d8c10b60c5b052d8242c16161f0b0fa587c6c14960b4b04958924418ba1e3905a4859a413322de8b883c8ca43c0a3c910f378296c3e16092b16045381e1aea5a0705ff8582c199a5c1529f65681e3da653fb05a185d0c11860bf70aee85f742bfe160b0f268298c10b60c5b052d8242c16161f0b0f0582aac12560c0506669e0d4109e7a910f1c858e4d7f6546d23fdc78147a5271e305375afee10020b2539fddf5b4123d53fba0fd859dc3ebe160b0f2683014abf54dfb8f0d8c294123555fb86669e0d4151e411b0b02959ead3f7080104a4858c43c624ebab0fdc7a4c6df941fbb67d835542eaa2c010b058785c1a2e090f0fed858ec180a0ccd2b2a82dec14761e4d05f792b0cba361e4eb67dc3014199a7d7b0f2a92fb4121e1e4d1af79476cd846085b062d8296c12160b0b0f858326c2eb61edb0495948643da61fff047687db43c9e0d25380d87c7ac6f71e39243d858e2faf71e4d327a99c2c121e428b343d8793acaf709c11c58515eebc761ed2bcbdc24d41a6a5482b4bdc58ec5aa5497b84a487b4c122a15e50ef282724ca7a1632b73dc94443d820dc10446559eeacaa3f630b1d828ec178e0827370d529ee16c6204105e187f0c545d427b86a48227419260cdd0522859744ea1547b8b1982794dad1447b8b1d82f1c104e6dbab43dd0d14d845487ba2c882002e0f7090b0f8585aac1936092b3add57eee176a36fcb7ddcea142c727a910b448782c1a16088b048582c2c19160b6b0b3585eac2f2a66912eddc7c1412096dbb8b0295954dc3575bbb9a198862ab771e0b05458242c2d16085b04cd8dc9293770d5516008785c1a2e17170fed858ec167662cca75dc262412960b4b0f26893328d776b5b06aa85d545802160b0f0b8345c2e2e1fdb0b1d82cec16f617c705b3828ec2bf61e4d2c5d5e2ee3d523e74ac5dd2bcc10020949359d858c43c620931069885b24136e177705fb828042e92484937f9954f419ed6b3b8aff830143ebe7d3b37f990514e0757d3b8b579d4ecaa7a601304df5d4eeb2760c8937f9944ec199a4ac2ac9dc793cdfe632cd2a915c4ee120609a2a89dc2f3cbc1a0d8ea09dc2454ebb57e3b865882612bc771f4b05659fda41216168b042d82b6c44197a3b856c82314198a17930bf85c8ee1a920b7b0fed82bec93260928ae1dc308c3d716c3b8f0585c2c1516367d048587c2c2d16085b046d8266c9085703b860087b742f4609d50aea85cf4157a67c3056f5df6e10121fe505e259f6e2eb608db048587c2c2c56170b3bad5cf6e11b61f0b2a7258f6e10020ad1222183342bbb71ed31dd182e4c2c6575db84a487b4c2f2a1ee504f2827242c660b1d16e85c76e9a820800a8edc782c2e160a8b11de8242c3e16168b042d8f1f2adb7544306b159b6e1a920965046a830542fca0929058282dc4108962db8b338305c99a17cdb8bfe8280c91820d62a66ddce2c2d46411d23315936e118e17a713d082b741a9209d3349e8a78413e63478a06dc7d2c1996090b0f85858aceeb7169b310c55d6e3c9a64f4b3adc5c4c1a267964bdadd0b64e5864f62b5adc300411a26ff326cd83504136e16cf0697822bc3f020bcf066682894180a45230b8787f8494b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d3066185b0c157e174d2be15ab3e942e1e49054a9f8eaa59f0a37069b905d2859f0c3b0b7d5f33e10020ad50b6a8227c2fbe78bd066f5933edfe6594f06309bd3ab19f20b1066e5a33e1a9209d30f1982274a67a165d04948239473ed6f4f851295d3a9e9f08091058858b2ae9f1f5f21a759d3e1476163b06a69fb1cfc9e166f0f0291834f4ce09eea1a7c243cda9e5d4fb3ed8d822da9f094d35b55353ee5865aeb2d32858ac1216094d2b6d5653e2d5e5e4eb4a7c81c445da36651cf8829c453ca565abf27db0ecc61d5e4fb527877fc81ae090f0faf82534a3b636091cac99f6ad49f0801041287a54112a32cd0487877fc3ebe5d750b0287814129a51db123e8d7bc17de0d6f15a49b99c72b216a3042d8316c12160b0b0ff585e6c2eb60d5b0f6d8308c9b1e4c290b7a829b4106a1fd50540878f43eb20a5116165363e2d6a1eb530d18974411222830bcc7c7bec2f4e0d1724e15263e831e08d30b2e8c40c182d418f86a48234c3fce0c170fed858ec15f617a717fa824a2f51f1edd04e985d8c2dc61ee304f18578c166e0a0f0f978357c2c7e1eff059e832f4861e1ebf37879c23c2ffd488f9d5194d02e11f17a30b058bc042c761767060b9970ade1f17f90baa879542c0a1e050ef7825bc10865ad70b2782494129a6142b187ce564c2cd430f86a4960dc2c9e4377290785f1c104e1fdb0b1d826ec15f6087b0bd39f83ca0ee09290baa8bb62fc1f0c0106a483724b41e09a132b182f442eaa17a90b6e5683e5f620bd10618858143ea1520f86a48b5cc97ee0dc928079bfdc10aa1e550b029603c881f1fdb06d38bfd2b01f1e7b0f038311cea461708a807c30043f425477040699fdcdfef2f01173a858ec3e4e44b6b3fbc5e8c3caa08d30b21991dc2ecd4bf786a485e8cf1ee71f704b482da415ba17a70fd3858ec12761767060b831ec10621e5504698590ae3ef0c0106a4824a415f616fb0f7d87f6c1876163b055d85eec1b4e097b051d82b742dba74f70b4087e84134265630bfa82f443c0a4c76ba7bc30043e120b4104d68dcc2f1ef0c0106a483034101a1fa133bb87f6c1b4e0add05b4826b412521f09132885beaceef0c0106a485f6c15f609c705a0824a4cb6e0821140850dde1a9278770bfc85d543caa16050f02877bc12de09253a3b9f26c13066d370ff38205c182e0a170fed830ec2c76093b057d8271c2d76087b0bd38309c12520add0b6e830342ed2165d05e89d4dc98ef1e8d0bc85d1de58e65477860b991de2c7617a717fa5e1dee0ee0a3b0b1d8b5cc5e01707796b992edaa0ef0c010be387f1c104e1fdb061d858ec2e4e087b0418830c4e14608210be0824b2976f2f010b1d859ec178e08270f938329c2ece0c173f5b96872ab6f087505ae596de1a9217bb063d87f6c12760afb0fd3824a415ba165d3a9b5fade104a1e4d265b82bec3fb617bb0418830c4adae09830602993d4f52267db1b049a49cd2ce096f10fc877ba996f4e370fed9f8dcf16e44b7864e8c532f16f0c0106a4824a48a6e0c7b049d87e9c15ba165d063f9d4dc1682162106029b4dc100251db319182a04f52217ff059285c7c2be25aeb04d89a0e2da6f09830fa985ffaea6f0c010b40825d46e61453786008352410620c31385185da412a208210bd69a10afc6f0d49173a958dc12514e378bdd8369c760156378600948dc3f4e093b063d820c4186217c13851548de2f460add0b6e85974c86e1f710592820b42c860c0cb21bc30042d020c213421560de906e17250bff520deb5ae17550b059975ce7ae1e4927eb98c3471714fd786a485f6c14761fdb0b1d85eec3df608313c5d830c2e7af0d4905bd87dec3fb6163b043d820c41862656304b48bec2cbaf17a30b2482dec3ef608fb0fed858ec127617db043d8309c3ece083106188590cadaf0c0106068203410424c42ad6bcb1ccd5af0d49060b8585c4e1a163b059d85e9c19f6340cb66bc30041a9217db057d985c2c9af1fff0b0285bbaf1af1edd0bd19c4ead1af1fa50b5882624a5060984b06bc253419ed40d7840082524812e16310f18824c42d920bf70607828042e920cf7114182534e2ae2749057087dd4dcae38c304879771c17fa1f2306b18216c1216179b30fd955c2e2af6997343a9395c156e6e57274b94a5adcaf38c33a645395e3ffe096d0f368243cff2e44e51f2c85edcd3f66c2305e187f54192a0c5b05858362c10d617eb0b8d82a4484920a8d063b878742e3a0b2504b282accd2f65130bfcbd3a5c40c60ac50b8a9a7eaef2f1ed3294b82ff4b2a21f2310818358c2c76085b0f7d85e9c12165dfd05c587c6c1936175b23b292f943ca215d3235e9ed02d32f0b4d30cb82adc93765e96b0cbde724832f094b126682d2abd2f0c891c619da5a9d2f7cdb1a415da5ee99252973e6d87c8c2d6a0d63042d8242c2f3636fca94bc7b4c3c7a56c7064d85a6c3c72090b0f85830ac3f56085b046d82d8c97ca16b304d98208cc12f3645062c5025e12921ed32f539e45c114a0ca5062f8257c3e920cc90f4f82344aa2e090b064d9b45c1916165b04a68dc92da2f1fff041587dac736155178fff87f2c16d639b0bc8bc7b4ca5ce1f63047182b8c106616bf0527926ec9c2e094d350b5385e72b21e0b04858216c17fe71931e4888ca2d42f7a0b250bdc41cb50260170f058342c12160b0b0fd58216c2cd60b6306b18f24418460b230af7879bcea26163b2d895805e10024be7043f9b79c156a0d63052d87c2c125609eb0b1c85bd4106a5790a5f3c2cb43ffe09cd2fe585db42bde3a91048d5b79e164616a30af79a79c2c760b073a8982ce4f73169e78600828ec3ef65e0d1986859243c920afb0b7d857ec3ce21fdb061d82cec16820da70b4387a9c2e2e4e66a973c7b4cb4ce766705a185d0c3e8615dd0bee8b2c4ad8e085b062d8296c3cb6090b058587c2c2d161e0b05c587d2c3fd617eb04f58246c109639590b1c878e4129a5967040087ffcb78e55670bb6930a42faa1eb523208be6aaacf0801155f82ad4e052084cacb3cc6c4c7b5) (ReplayFast.packedGroup 6 0x9494d00858c43c6209310b64828042e920a253a649035c17e617f3054a8d8242eb608db048587c2c10b6095b0b4d8304c3c7a273f0f91825c43cc61e49061185edc7cb25a81391d6680612921edd0f6987ffc2f4639590fb08782c2e160a8b048587c2c2d160c4b0fd58786c10b6095b046d8266c2eda0b2d3fff9035c2fe60a951b0482a943e9217b1600085fbc12e226fd0f8987924e59208fb30ff833f412760d030fb38790b8003424906098f3faffff1e951b9257ffe3da61fff0fb18238c15c60c3306078e5643c16090b0f0d8216c2eda0b2d26ff96a04dbce2e1138c9537fe3c0a4a731194557feedbe495f0b92938a4c61a63dd38ff527feb0861ed2b8ffc2334108656feb0ffc2dec19f61fdb059d8319c3c2e161729b255bfe3da646bb27ef911fc3ec608e3067182b8c18660c0f32bf821fc156a0a25206b82a54172a7d7f0b248792411e20cb10538825c4b1be0b1f0f029ab3cdbce1fab0435831ac12160b0b0f858eb9c3dd60c5b04e585bd43cc60d0d058685aa2faff177b061d85c9caafe757fa39988ca2aaff5a81299f595fe10021fff05969223c2eda177b0f0d8246c1a360c3b048587c2c19161f870f058296c1a56527f2379878e4404216993e3f82a02a4ff15ef119496a04bf957c7f85cc82664163e1e6f04b887c4c12ca0a44a23fc25243da61fff2d5f82294154a16770fa48774ce77e0b2d0bb68786c1a364dfb04858322c3d2a1e0b35dfc326c1a566218b9dfc367c156a0a2528df8242c18961fab0b758256c2dea0bd5041a87f542f620c1304c29259c2fdd51bf84008782c1936179b310c82cac2d161deb0b7a820d43faa403f054056afe1002773f259f828042dee0ab5123e85bd43faa0a25206b85fcc152a36090bad8236c12161f0b0615858ac3f56085b04ad85a6c3c720c1325569825aee7f1fff059699cfe2eda473f8f0d8242c2eb636091af752cfe847e1e952ea754cfe1a920b7b0bbd87dec19f61fdb061d858ec16760afb0f138319c3c2e0a970b5d8585c12521ecd390898604cc7e1e71366b9c28c56f26866b31fc7b7413a6471f334087ef4f6060cb3042985d746f11423f8fff8d7bca3b6247d0bb682ad42dea080135a0820d43faa085b05408242c1936179b201fc78f417fa1f230b6c96ab29fbf08010f6987ffc168617430fa182fdc3cc6085b062d8296c12160b0b0f858782c3fd617eb04f58246c2eda0ab50bc6821342dea0b9d0fc8820d419ba0a810f0e82944191a3d291bbe5db7e10020919068c8333c3c5e172f0f698210c1472162b04958242c3e16175b052d8d824bc6974dfbaaf9437cfd9e2c00a26fc7b4c3ec658df8f6982b8c163e6e150f375437ed6be09d3384a85f6c147628850fed858ec13a21dfb0f7d8345cd19e0cb2b5afc2974e12a083b051d8a2141876163b0f688201c4442739ebaafde57c155e160b0b929b97af2bf515f06aa85c9492bf15ff38afc2ffce93d515fbf2f91e7cbcbe0bfebf2fc57fcbcbf160b372fc28349cbf70950ef087b842fb6083b051d878ec1a761fdb061d858ec12760b3b05bd85b1c164e0da705b387f9c100e09070b438291c3dce0be70b4b87bec160e0d173a6882e1c1a4e1e670f68857443d9a549ea3cfd2e7c2c16080b05059273a973f0a0d21cf5ce7e1a921efb0bd39633a873f70950ef087b842fb6083b051d878ec1a761fdb061d858ec12760b3b05bd85b1c164e0da705b387f9c100e09070b438291c3dce0be70b4b87bec160e0d173a6882e1c1a4e1e670f68857443d9a549f3a4fc210cc99d549f86a487b7413a66b1f062491c7c3f7a08b51b939bbbc981a162d3ab28971c1966175d0569835a44021471f8f6e82c4c7ade092cb58fc35243dba17a33cb1829c41252511f066e9ec0cfb061f6911a6879741226173905d18dc9c145a0cfd25f75447e113a175d156587e5411d15e1f8f6e8274c1a860ac30f6185fdc125e0a5f04ff834f4117a0d330eff8582c2e4a43cf0fdf82834edde70950bed820ec14761e3b0fed830ec2c76093b05bd85b1c164e0da705b387f9c120e1687052382f9c3df60b87069387b3497df0d490bd1877843dc21e43045a82b4c2da617530f8983414ddde79630538830b412520cdd0b6e87f94efb617690ae8877e417b16eef86a4831249e9d76efb18698f7410860d490bd1993d49d5e1e1d064e936bcef5e1fdb057d8779c9bba09290b1d9e1bc2c9208fb067d824ec16761f670b0b96dbc2c0a1e4304f78e5642da62f210b51891f4156a16f50616995bab6df080106009ee6448fa0ab504f78bc842d464f61041a995bc15021e711fec595be10020bd5041a87f54e5920a810ef182944a4de6c232efe8216c18b60a4d04268242c1616179d0f0685d6c3db62a2f24bd8f0baa4df1f151b0485d6c3eb60cdb048582c2c1916085b0f55822ac7041786f8bd19b35c10121e710ba98792411f60cfb049d82cec3ece1617150d5debe18020d4905bd87f9c2c921e490f38830b4168208d3050487fc42ea60929216782f9a9b5f0d490bed820ec14761fdb061d858ec16f61fe705f387bec2c921e490494830b410123c0ca757c3374173a6aaf0bed8939c3fb6558113c75aabe48fa0ab520179d434d85e16f5225787f6c16f61649290695604bd9e16faa257c200412920d49045d82bec138e16a726ee859d416ba163b063483724ab023bcb0bb487aecf7320ba50ee8827bc2e222f210b5182724fc5e0b951b0485d6c3eb6090b058585b2c10b6081b0f3185e34f096090d0540823042d517e2f840083004d8465dfd042d9e12c12160a810b9585aac2e820b410bc8821843e720b59049c85b9476a16c2f84008300417aa083505408588416821e710f24858b416f61ecd0fed8789a805f08010b028781413de166f1cac8ad242dea7c43041a87f543d2a0a810f1e977f414a27b40a1e7c2cb410861fff3e6685db43c36091b048587c2c2eb60a5b34e7cd824d68149cfa8e78237c937551cf846f8274c19667ecfa7aa8345abd9f0c3b0f5382d729d9f0843056f5db3e3dba))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0b0f858782c3fd61f1b0bf5824ac72b208012e318213c124a46bd0f1c831342f1a1f2105ba9af1c1501bd618f6e87b4c13a6d0610fb18238c15c65c63052782b84124aa4617530878cc18a60a5d066e9ce7c193a0c690b0a857cd42c21fbd06009f28c2d02174160b0685863d464446e0b0c7b742f46093d0589ab8843cea0da30be6821b42c0a08f1068482354160a2d113d9983114163eb0c1346b858e419b22c20f530c35243dba09d3065994cf4113a165d3ac1824a4138608734e30827f42c46427b226f671862f460d2306c8821a416e20b1f7ba0ac30416c652cd65a06918613a6bfa10f8e99bd419ba44df052e9d60cdf460cb304398288c12b2427ae830f818520c351db1cac7818613a6efa13d328274c3c668fa0dfd0c274c3e3a09131bdc7be8613a6aba10659a3e8614ba0cdd0400bee84fd8ec6410b1c83274ebd27ca2fdd0c7ffc3d2a09251af7827342ed9aba184e9878cc144a7ec70400835256b42092917a28270d8c8216390f1c9e71d1b421e3d1458a990415018da1864d8e9f42d35b5a18b2e94cf3ab430c0106a482cc42e6209770fbb87fdc2c1e0af73cb185adc15c2a9c0e4d0c5fcd364189a186a48274d2542e2a10614825dc3eee1ff70b0782bdc180a0843327a8e5652d4208d30629832cc15660a254d9065a87f5420ab30689829dc3c4a9b20fd50c274c196616737b9087c4c10ee0a770b5187894b4ca67db11e064a87c90215d6f150f0a843e4ac8a0e150e4c8591420a9f0b2f82d7c9c1a0c050421b32863c0a160506d785dbcc9ea16a3123e8308c569239593e2187a54112a09251af79363c9851c8a18f6e8274d01420cb3299e8244ceb067d830fbea1c8301431edd06298297415a608d339cf823f42c2a201145907dc863dba0c53323a82b4c11a60903047ea2c830e4316d31b93a2c83764351db6d90ce565d6419b21d59087b4bd6430a2555806ac86cfb6360954c062c863dba17a30fde8e1143c85932184cf8337c2d7e0cbf0602a54841b1ef52104c182b4d190216533f419c253ea431fff235d91cfc3ed9952184e987ffc124afe2106598314c15a608d304c191aeca3b67a916320878e42c7209cd0f89835b4143e1e1b1f08921ebfc439e2104c18244c2da59e21a8edbb886f522e980d710c300418a60a5d05d685eb43f421e74cb10c28ec3ef60d8704238591c3e4e0ca70b338305c180ae220d510c314c11a671632f3182974152e0bcd3aee78887044209832f3270886108616bec110d4b3d7b820c616c108267c19be16bf065f87a7c15ee46bb0fff82894812e64f51b049ea442eb62ca90fb67608610029021056a85b543daa1f77044f82a7da04317df6cc0640863da6dd016be087d8c11c60ae306198583c16be39590f058242c10b64dff05129c64baf8309490f698e56415c20961068582c2c3c96166b05ad9476c194a0aa5066487f4c2fe20a253d1d87e4c1589a3c186008352416621e490b5b6f70618020d490f6eb9704166217310458979948e3e1fbd0b29b3203cb83998162e0697062cbeb380e2e0f27043e4a0a9f0b2f82d7c2d1e099f54e0c24951081c9c18400ace0543820ad50b6a87b54113ed980d0e0d1aec144a0c010f6e87b4c13a6e9410fb18238c15c60c330b5f8293cbccadd41058291ccc2bde23295a609137c3e26c98119d08234c15fa0c533d0c8311419661f950bb88785c122e0b1705a087f6c1876093b0fa385a1c3dce17073c6b8aee369835987058fbdd0561821e390b1cb2d043c16090b04a587eac10b60d6305b182c8c13867546d860c20042c561e2b06958242c16160c8b0f0587d2c14d6086b0ba589244a48e6e872a1c7dd063e2a0b9545a0b2d042c561e2b06958242c16160c8b0fa5829ac10d6174b5ea072d06e7c60800c5a0c782c1a16170b048582c2c3e16094b0fd5859ac1996bd4195949491bba830c0104e99b79412a658b3058487e54102a08d305a08244c3e26293106599137c193a0d9106b89138bd28308010600aa904b1660b0905a085d0574827ec70540b19043c7216391010bb9049a4e0ceef720f9904121616eb042da2a042d361f0b046d9a73bcc830c9b5320c91f51501c6418b158242c2eb6ff80dd20c2a3c9a4e9a4185b79968c99b5aa418400825243da6804133eda6104114a0ca505528774c3d3e0a8f04b697994b30e17ef5620dcb0cb5d6162b0f158242c16160a6b04358356d800209b1054482a0419b208c4cc20dfb1c6c12445536e39886310837ec725e3ac1066c12175b046d8242c3e16162b2a6c601077f02db80ffc0cd82488a9bf8184a487b4c114a16a504d78308d1d02e7810f1e8aba41b326aa2f3c0c326c1336090b0b45858ac15166614edc0dfb1ccfb63609222a998543e1e4bc70fd76ce063fba084f24ff8249410b60a5b048587c2cbcca1e0b0495878e42c72b5817cc09985414ddb5818600962cc16124d2705a087bbc2e822510fcc0c2004b30e73faecc0c28fcc3059981b84a94d03d3037ec755806a606e0721632e4c0c7b741a260b6538c36c6063dba1653058182eb3c3030d490f0b85c5c3fb60b3b06d3857ec4a619e8186cc82664b321ae81b1c1858ec91858e818f9182b644bd1b68194429e63caa7a163b04138599cad225d42fd40dd3442c760a3b04138599caa7a6ab0e540d381c8d758a81840082a842db216f505be878f3c5030d4904949c034182a63f5330c8823412c59c819ca88258bd9030ca35640c5e7411e5cc81858187eb31903204f121b9666496c9d48184e6a9205c90308432967692061a9209d3658087c943d4a09a506d2879dc159e165f05af8237c2c161725538083184108670950bed87f6c2f0e1f47046a858143c0a176f06d78ad24f8861e250ff7825c4eb85a7018421a6c043fde1e255d80d93d472b2ab00cd80c25c43e263c1ad580d753c8ccdcb01af0f9d37c937655ff0421b0c042bfe0aaf38af70c062e4a9d01041e82fddba0337ed24ff674070a020ccf0b9782894da5a162b04958242c3e16175b052d8d8245bf98501a35d97ffc1002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9130f8989814526208152fec7ecc61912f150dd98f0a441b3ddb318589824b336631ead056e7acc616d6176b048587c2c3c167d6ad998fb8c418c216af0fafbf4c346630d4906e494034e73dfd31869f82abc116e090f059f857fc17fe0c055f18826fdf262164d43489d27b4a631633063c859cc7cf1f931b26d858ec14767095198883534c9eae290c498e5344c431f131850aa9d43626309151af6744c63f5e0b390611ad8c412c60ae52aa17f8c618caead0df18c3334aa7a2b91326d7b8c62d5e0aaf411882cfc1a7eea30db18c7b4c1936169b048587c2c16d6085b046d85e5412c60a651da27a8c6116e090f0aff82ffc3ebe09bf04a683014e93e0c891988b2a4304630d7577e8bb0c5bfa270030f277b0c619120d3f045b8243c167e15ff05ff87d7c17de1ff906668fd8c2c760a3b04138599c659a1e4d1664b80c4e71694d1208ea40c78c821638f018c30043dba0983134a9e5ec1019bfd18f2694b3bbfa30c0147e887b73dfa30c010f6eb5f451fa309d50aea905145be1d7d186668fd8caf16447ad3e8c7c8c3c060d631ca885e6b77a30a714b6876f462e2e7564cde8c2dedd8a261fed5e8c90dcad228c80c5e8fcd443b9df3d1860087b75dba21f19044c8326415321f810f9e85af441ea31e51a1a7b746d6226890d6e8c301413a609cd0506afb443f9e99d1066695e2c6cca341b1032832cc79ca39d4cce8c2f3c108664f51cac891f529a20ab51f4c82f5583a249670467707463c4a3f5f53689199b7da31fff05968ea8deda20bcf042199cfcd6b5f6d186668a98cd29e39d4cb68d87fc3c91e6d1a1b482d034da323891b0471b4615be41452e4d7eb4681ae6b5add68c25242e521f2905467ab4619223798d568c252cd3aa4196c568c2b2c8af6168b056d8d82325a30d490ff38305c3fb6163b057d8341c150e16e7240694cf359a309d3044e83275c3020cb2da68c35243d521f70ca68c326c2d36090b0f858216c11b6360936117634610ca080104a487b4c2c660c1304f29d76c3f4a09c9057882175aea1c0d18f918c26c3c7a08650bf19d76b3ea3175b046d8242c3e16085b0b4d8e1246e49d7518f3483144a8720988d3a8c2524e73e0c6905a88272411d216b104788262356a30b2d614872d4614de1e6f0f1e7cd4610020919068c85c643c5e172f0421bf54306a3171515187f546180a8d510f4a8d8242eb6090b0b159b4b31aa3094d05129b4b42c56092b048587c2c2eb60a5b06b182d8c3da61fc30b1985dcce551c9518b0c91aeb12a3b15132677c54613dad480d8a8cb004fd9e49bac8a8c2b849a9de1518f6985e543bca163304118598c75d239c0cf28cbc844922ae518f699faad83220b6306b1881041146fa511420826ccad8e35d0fd28c7b4c2c6673db1517669463c2e0d170b8b87f6c2c760b3b05bd828ec2bf6709531b4689461a9a64f505129a8b48ccdbc518f698786cde86091af628cc80cad21ac518f6e95a44d5067e9119716d1463ffe0c19255387e3bc8a31f0b0b859ea4388a309b10b5882a0413920cd90f728b964110a1794e428c20043ffe72c32d759c38c3c56092b069582c2c3e160c8b043585dac2e960d1b06b6836c413121ef1057882a05a3223d40f3c8cbb2417060c9b054d85a6c1336090b058587c2c2d16094b0b1582dac2cd60ccb046d82a2c492236093d48ad64413121ef1057888b1c7a82cd91841c87e943e8a1794dac8c2004129209b10b5882a0413920cd918cc832141071d991f348858cb3323095557407a6462e9609890f7882bc4150209c968c8c2e643f4a179504a285a1383230b6b31c585dabfd23166d29486fa463e3a76ceef48c23743eaa1f5cf748c325cb0ea7b02e748c7934d6058e91869487993ed2309490bca82b142cca2668f348c77955901a6918b51a72038d230891054061a4619123311296787d7c121e15ff05ffb2a46c9ea209171487ca4618d20c5139cf82e74f681e2919966b26848ccdc291840082525722208810518858c43c620931056485b243cee0bf70607828043c0217490464833dc180a0843235da42441b4e17a70fed858ec2fb60afb0fbdabc432123d7110f0b8345c2e2e1fdb0b1d82cec16f60a3b0afdabc4611a25c63055b89d256e2309257d8875c47d622163b0468be444124a0ae17d88d44c54a220b95343a9de5bd6231efb05738325df22209250570825b411a208cd528882e54d8466875062d9de5c1616087d227282f0c3faa0d8b0bf585c6c7dda2f992dc469446131269fb34ea8252bf223d481055b6e4472c42163b0f7d85fec180e0d47046385e9c15ce09e7068b8325c3d2e89a10ff38205c2c2e1fdb061d82cec2fb6098704e38229c18ce16070fc387b1c2e4e0cfb5bf0b684410860af6ed08e4a85efc2c22147f082334b8c60843066f832fc1b1e2ec90602824941936169b04cd8242c3e16168b04a58786c10b60ccb046d82a2c492236093d48a60442c0a1e050677b3f843f5d9811860087ffc139a0d6d0fc49be0c11e20a1f6df08314c14ba0cdd39cf821b42c2a511f05d097d043ce9afe18f8999b6b9fc30c233be263f8610861e9efbf0c210c133db7e1a967bf7843e4a0a9f0b2f82d7c133e4e0d0bfcb3283b7c30d4904e9832cca67a089d05b28597412520b7106009303410d23cf70410822d3fbc31fff0602b56852bc20cdf0b5f832fc3d3e46bb04e691cfc1ad995e184a487b4d41c208a5065282a94113e0c5f04afa278415c25c63054762786141a0d4904e99718c151e09254570832cca67a089d0b2e9d60c1252087347708588d7f018ee1860087b742f461fbd069182ff41b2208690658835c416e20b410bf785884458e40410f1c62b8618021edd04e9878cc18a60a5d066e9ce7c193a16153e51857cc2d0217417a7087ef43d469a40fa70c20043dba17a3049e82c4d5c420da30f3a85f342c0a086d1565823c41a122d110582831145cb20cd90bf79cb0c1501a0e18400b7d8415aa16d50f6ab4083bec31ed3235daf584168617430fa185f4c93fe085b062d8296c1216) (ReplayFast.packedGroup 6 0xc3b053d87c1c2f0e16c705938239c2d0e1ee704218274c2f4608cd045a8268cc9ea209147648248c1a4609132606821cd3a921fb8c764e5b2413f21f95043ca01032d9388f10ba779b2613a617a30ff38205c182e1fdb061d858ec15f60a8705a385b9c3c2e088706738225c118e533d06599d60c2cba09a30439823543c2a08cd0afc8348c2da21fb8da64c254c13a617a30466a632415a608d30489832cc4f121e16cc64c274c3fce0817060b87f6c1876163b06238785c3d8e1727299e87f14196608b50b569e5633e9364db0b1d828ec3ef6164705e385d9c2fce0c175124bb524179e09d30bd18210c3c8646bb056985b4c3cda1fcf5ea491993669316e706a485e8c3cea086d0b84825a41ad2322adea4c785c881ee180cea4c7e1569a1ed498492a2625e4921e4d78a47d526192a24910f74909945d9227c8d2a4c260c5d920ad3064d87a6c3d26090b0645858ac16d617ab66247c52613a6e98104c18bb2415a616d3064d82a6c2d361e9b0f498242c16161f0b0645858ac16d6166b066585eac4922cc490ba788194f4ca1e1723e187f6c2fca0da70ba9ab3442db9f249bd4882a2c2d16099b176495d6b4493170f4a2487f84b12236650b24879245ceaf3d12b2d731262eb216e50662820e4bb761794ca24c2f3c1086094d0512ba60418c239591850ab7442e9de849ec78879357d11c84984a487b4c18460963042d8316c2cb6090b05858322c3e960dcb057587fac2eb609db0f6582aac19d617eb0f6d87dad671209150532831942c6609c9042e918a42ca21e690526833c42de217b4d9c4c200412921ed30bca857943bca497b04e4858cc18fa0c91058e8a8042d52657b05467d626172a0c950f74a6fc484ca2ec8d2c4c5d6c11b6090b0f858216c2d362ec90f319047418462520c4c4cd82411b61f0b0b8585a6cf5222ec92ea770626bd4e46bac0c4c7b74ceb609d2df44c2344a8da15d7067b832fdb9120c894d2887ffc139aba8904c191aec11da1e1b34eaaf143751361ff7e44aad44119a4e5f31ee859243c92bbd10f389b35c3fb61fe70b699f60c81e1fc8993f68e9a4e129dc8986c782495d7e20c615c848785c2e2e1fdb059d85eec1b4e1fe70afdba60413061f83176482b4c2da60c9b054d85a6c13361de3048582c2c3e16168b04a585b2c16d6095b0b6d82f2c199608db0545892446c12fb0955a885cfdfd221f13050fb6344ebb5fb0984a48352413a616dd056e878742f660b9d0579bb4241252256106348d9842e221f1304e482e942d5216b1050f7b42618020d49069485ea48df254910fe882b943f2216a10f34877c47531f909e320a24c37213e6090677aa424fd8e9db0d484c7b4c13a62ec977f88326c2d36163b048587c2c160e0c87326d8216c11b6173904e88d8242d46096304e18308c3f86a5310fd7798279fe2098317648326c2d36090b0f858252c1956085b066587cac11b624911b04bbfc42c761efb060382c1c3d0e08c704d385e9c13ce0c970f4b9936d77e21ed1400487f9c102e1fdb061d8261c3f0ee809050fabf85a261e809c40487ebd90131e994db8620261a9209d35198b8a04125292d10579830554ea180098b699f60c3e26533d78988287bdfe31667060bb6fc39fe37ec7456889244cfb636094a689f6954fe30d6305b182f0c3f8671e4ddf8ead449385dbf184c194d9337e37ec74f287afc709e2098317648326c1536169b04cd8242c16161f0b0b458252c19560b6b042d85b6c2bb60ccb0f958236c151624911b049ea45cde2fef10f698274c2d46096304e18308c3f861faf0b19859cc3bca0cb33ec28244c113a0d290b698dfd5dd21fef18f698785c6cca1fdb55a887f9c2d46173f05698258c3d261fc36cc879bc619de0d396178858ec182e16d30ef1a93c43c2e17170fed82cec3e8e15fb38258305411aa0ba53aed70bc612921efb060382c1c3d0e08c704f39c12c18d20c1511a6827254ea208d57f188e0e349e31667060b94d9309e346bb327aac104bd4dd8f186ba8253521e1e8f18f01a9f449d461f9ac478cbc844922edb15728743c6144a9db0c878c2735f662e27163b8828dc17ee084f042191aec3cda17bf0570aad44510a64db0b1d8361c2c8e0c1752e071dc72542f671055baadc410869060cdb8c308c2f4a4fc4d5b8c210c8d7691b105c78200412921ed328ed891f4156a16f570b8858ed15a294d10fea820d43c7a0a810f9185b6520621e95068a822543c4a5dfd4fa88358ca052f2910b198316c13921fc3058582c741ab61edb1a50785c6100294d10fea820d43c7a0a8105fe85b64420690310f4987a554fa1f67184008252415c2f2710b18878c412620a010ba48210c124a46bb38ab82e546c127c5104c47c9c6108609252ea7beb4324e31fa53ec2789c618c208d14950b6ec598e2084f042191aec3cdac2910bdf731c610020c01042191aed0f620ab728eda534448fac7b1059682ad42dea0bd50fea820d43c7a0a8105fe858842db24d2305e0bbec520621e950f12a9f44191e1e9316ea7bec63dba1fe7040b87f6c18761e27063385c9c3d9adb310fde71ec785220b8ec3d8c79b5852216f754e076ec6c9b6163b051d8361c2c8e09270f938599c182ed2b15558bbac4156e084348d887b35ab620b8eced8da59ddb6336090bad8236c12161f0b0b15945abab63247d28ed82ad47d320801060087b7529a21fd5041a878f415020bfd0b1087ef416820bc1238f646c63ffe0b2d0bb68786c1a360a2504858322cfd8e6bbef758c79b4108664f56b5885bdd6d630925771075ac6100209494d58858c43c6209310500878041192b710cd58c24942c8aaa40d558c2fdc109e1e6d0421a97042f7dd2b1842191aeb256309490f6982294194a0aa50bab859dc2d9e0c9f062f8774ca8da1e9f5258b92c419ea08f5235d792c7f6623b48d258c2734129afb3105478274d1fc246bb0492879b41b3ebb31326d858ec182e5e656798abcc42fde1f1364c09263c18a60cb32fecb86035e63ac41040073cc63dba521504a98dc9c2e06)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fdb059d85f6c15f60cfb384a9ea3ce9060ccd0b8f87afc5d923f5ed42ccbb24a432d058c42cc586450d2e928d82ce7a041001d059d64c820043ffe1619235d87db411daa7990b9282c94191e67db67ccdf7b418720cc10bcc82a043c7a179338ed69e67d25216056dccbce642c9add98edccc30043dba09d50aea836058da2098ef9ccc7935873287693c1a881a5473316a352c470e6619de6bad16e47f6662c9a41456eccc3335fdd19d99860087b743ffe0d410f8c8226419320a5705db87b3c185e162f0597832bc3f021f3d0b5ea866418dad1990b5782fb4eb460bcee8ccc210c2d5e0bed05e7686661292dc99176482e0c2d5e0c9b054d85a6c1336090b058587c2c2d16094b0b1587eac2cd60ccb0545b5f25313208250b9282c942e1e08cf3d48892456b220989057887bc4139222c70fd2820e4168a1684ee4cf32642c9abb214be46b26672b26218e64ce6264104a16af0b92a6aa42e1d94998b7285d658322360137dd85e542c5617a51ea266266501616af784c85fe42c32e928f84cc58653e921e050b028353c2e9e0c230512879342d46a5891b048258c10b6325933cd63c6612c6b38905328ad43ae330b25053bb4c645d92521933ed824ac6c121f0b052da9fc3d6330a8b1064993d396330b25698c8287be6330ccb29c290b63a6330c9b054d85a6c1336090b058587c2c2d16094b0b65858ac3c36166b066582a2d71d1b51984aabea03aa3309490f69b5864114a0ca5055285d5c11ae167704bb8333c113e0c5f04af8774c3d3e1619570c820942e4a0b25054785fbd1fc20ae137f9bb86612daaf30d70ceecc51fc26ff30f36becc4151dd619c5e8a4a84144a8618d30cc326c1846a690c30cc7b4dd0320c3d0fb18238c15c6173706078583c2d7e16197e0caad4410fec22137f9879b54651fc1984a485c94164a0a4f058fb088415c2b0c137f9b2d043c16170b048587c2c12961fab066589244a48edaa945a07a06610028fe9056a85b543daa1ed705bb87ddc2fbe160104808337c2c326b030b9287a3c15c278bd0bf99d2f31fd31ed35ef482d0c3e861e3705fb87fdc197e16190421927fc10b60c5b052d8242c16161f0b0f0585fac125639590f1c858e4d7f6e9292de38f4a37bd3080104a4bfba41086bb010518858c43c62093106cb828042e926ff30b0caab45f2220ae10f36825b50f620989059282e542e2a0c77343a93a5cd8460ac5103185e6497e1fee9857b8775c19ee16197d7485c95d2521e050b0287ebc19de0c230b51a96246c1250a535557eba61b1ea8e94f108bb2419360a9b0b4d87a6c1336090b058587c2c1916168b04a585b2c2c561e1b0b358332c2f560a8b3d48ae3a4143e09050592ba4a556a216050b9f833bc2be26690dc74c200412921fff44749be0b51d3249139c298c8b11d3b59104c482bc43de215f104e482a041ada0d1d0fd294bab7ed30c0106a4877d42da61fe70b0b87f6c167617db067d93144166217313cb171da6999217dac3b4c318418020d490fffb7ea41a220b110b148315c3dae0c3705c087f242c160ccd7eb4a0da63fc21796feb4c7b4c13a6e66904c195a4418ce16670fed858ec2f760da70ff38345c2c321fd10f0282b742dba16050f2b82e741aae3a097cd4b0644d8c6738b1b04858ac3c56090b05858326c13b60aab70a88245414ca16330b3982a8c11e60cb30f498c46bccd3fa692f32858ec2c32c868fd34c274d98d20c6705338599c3fb60c3b0b1d85f1c1b4e1fe706e38345c15a616d33ec18244c3eba0cb30fe68214c12ea0bf4e634c586477329469316d858ed90d194698f6e82c4c3f7ac8690b1d8bd8ceaca085306418cd2c3f9a0bf4e434c21ec3fa21e050b02879343cae0d5730a1bd6242d46c84952c48d823bf5309d30fffa9ea42c160c0b0ff98217c19660d170b1d828ecaa79a7a9e4d4b66a57352e9a9054f833343dba553d0b0c85f6c1a7632e30fed82cec3d261f470be38369c3fce1e67270682b74ad2216050b6985dbc2dca175913d48d494173e16530f5687ef42bfa0bf4fcd4c2e55ea91b9a98567ba6a3b353e9a90ff085a3bd3530ccd0b0c99e4393531fff042fb46a4aa79b1a985788d39ba3530a3b069d858ec16760d170f339aa0cad22a728ef54c25243ffe0b250f0f99f6dd66242d92d75892441a56c8510645857c42e9609897a54b6aa62d622d7ccd54c79353c41eaa9adb5ad1443ffe92a906928787c9c4e5aeac954c7ffc3fc21e4d25489a59cd24e630d0b779935c98ea0c6ed654daa0cc705cca98fffa8944117df4a98f6987ffc164a1e1f2d75b21446c02163305c992763715348c33a68762a6164a62db40c48bd8b515362db6de88bd8b1153172525ee7c2a6129209850b58826c413922c21046582c2c2cd66e86df94c7b4d6662e929061e828f43ec608e3067182b8c10660d370607a2ca34e5317db051d834ec65c61fdb0b1d82cec3fce0d170f3398d931653546d0b5f8353410867af36194a8ca7f6620a4ee194c274c124a0ae10f36821fd56a2bd4914429936c2c760d870b238329c182e5e656ea091ccc2bdeaa215a60832cd930244def494c20059c52d629066a82b542daa1ed5056b82ddc2b9e089f0bef8580412020c052a368337d5c530d4d3581738a63c320ccf04e7951b517a1d6298602a58a618021edd4958b70a413aa15d50b6b85ddc107e0d810f26a48a5645264f55b586c8a6131ebb216368648a61306bc29326d858ec104e0bf527676f0a610864144ee14c30043dbae8490f8c8226419320a99042b826dc1a5e09810fc087cf42d7a9f490b26b3f243f9ed7c9040083334179e94d1327a82ad448fa39590b7a87f54106a1e3d054087c8c2db2179374786bf262f46d3c8e7e4c2cb4139ac7c973e4b5f26108697c9866682f3bcf931fff339f91aeb8f930c8906668274c179efdc90f198297418a617a30b22b8f243fb6d3c985b387f9c5435e3c98f3d82a1c138e08a759a47f72613a6b4c90b12b9b25cb920cb305598244c2da60983327a882453641e5c98f0b8245c3fb6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x601b2a3d76c163da60c9b054d85a6c12160b0b0f8587eac16d616db0aed8332c11b65ddb300d858cc194609e556407b417d63209253d48ad415a352c904da82c7ffc3eaa0c55052a82d548ec67ce30f7d858ec2cced8a90f0fb9e45f211c9058fffb13e535520983176487e0c19360a9b0b4d87a6c12160b0b0f858322c1896094b0b65832ac12d60b6b047582fac3c36085b04ad85b6c3d56166b066587cac11b617ab1248a88143c0a1605063785bbc18468f18d102f3be42caa0c0b0ff99aa0c3c2e0917068b82c5c3fb60c3b0b1d824ec3e0e1787059382a9c3fce0d670f738361c124e16670b83bbbe42e0a09057bfc82c15800afe9177fc8584c8275c00584e687ffc1ada1f1331e1832c41089eff98af882b143e261e9306697dfe618021edd0f6987ffc2f469df90b3c85a8c2e720ba364248258c12720c6f04e187f0c18f208790b1987a4414b2273905a087ef46b120b59063a87a0b3bf309490f6987ffc1a72f1f906378308d6c62fe3104b18245413920ca33ce1829a4534216330fc487ec4123a15cd06d97c7e7bdf21ecd0f898334c6b120a59049a82914145a0b7106ce77be612a61f1306697bbe63ffef6f8d77cedbe43da5cef98fffa1be5edf3e7910f0f6dbe62d4609630fe1858cc3bca92710bca61be63ffe17055a7c85bbda5f28af90b1d87c4cc5b58af98f7d8231c1a2ee2f8e97cc308d6262b630f17cc352413a61fff06378259411aa0ae5050a830542f2a0cb3049482acd1d21b4f98b5185b942eb2c849049c8ed4389f33609046d87c2c2d362ec97c84663e612ca0c6ef47cc7ffc104a1725059287e3c3c3e0c0573c8a7883c1f31fff0512a8de43be636090b7f85d6c11b6090b0f85858ac2e16169b1764b9de42e4a7218f3bcc7ffcc70692796d3c858ec3df6476379bc87e3c9b1616ef0b028eae3e6f31fff453c858143c9aa3990b7768de63ffe81790fc788abc3ffecd7905928787dcf224aa6e6bce49e5b4f2d17952bc87d548ec63bb931c1695e6186208314d548260cadae17c7061387f6c12760c670f0b8285cd5065364e8bcc7ffc3c0a16050637a1f642ddd81798fff830642dfe1725493ca29e43c0a1605063785bbc18461e4d0b51bac6412c6085b04858326c5d927266ed3cc5eec10f61fdb0b1d8785d59518a79bc91a6944d5069bd11a5c649e62fb60a3b069d87f6c2c760b3b0be387f9c1a2e1e6756286b1e7bf721f3f503c8333503b20da70bd387e9c3fb6163b049d85f6c18ce0827063d8586510f2177ee43cfac64f52188798b0598e0cad221e55061895b5c1061a0798666a07641b4e1fdb0bed954f3bf730d4904e9b02e43d4a09a506d28267c3c9a1fff54dc877cc3e2a0a950f4a82e546c1208df0bad87d6c11b60cdb048582c2c3e160c8b04a5858ac19560beb0f0d8216c3d56170b0b4d822ac5d9216190666986750ed263830b1d94b74118e08d50f02858141b5e176f04e69850c11d9a9b9846f8582d797209250b0c83335d6327a91595ca1da4c706163b0463823543c0a160506d785dbc184669277cd48bb243f060c9b0b4d8242c3e1616cb065582dac11d60beb042d85b6c199608db478c6cae6164a1fef798c89245a6322ec953f88d784c6f5bcb98b47828642e4a0ccd0ff09ce8cc7061e050b02858edd6320daf0bb785e9c18460add05cea6c043fde1e250bd287a64100216a33412a76c4bbfa28313c25b1a43817380d96b9c833357e7316190512a3ce41b1eb1517eccbbb631e734aa719888582dfb31d739ed1cb38e4124a16197a9c83184954e3311176487e0c2c160c9b0b4d8242c3e1616cb065582dac11d60beb042d85b6c199608db1248a04e33a730989057887bc4139222c766c87d4e783123311176487e0c2c160c9b0b4d8266c12161f0b0b4585b2c19560b6b047582fac10b616db06658236c151624913d48a04e7963296290f02858143f5e0cef0611b37639c731619551cbbb63ec73080104a4bacc4b5d672c30f15834ac16160c8b0435ba643b4731619451cb6b655473160b7d40728e61726ec80c51cc363c137e160b0b92b58a43c0a16050fd7833bc9c520c61384a8e9a413061e4d05129212c94f5f439860087b743ffe09d50aea85a7c2bbe0bdf06c082b7d01b2d03904c782864828ac6d10ff085d545be1d0398492905142c32eed90b05a5f6411de16054b148efc4164a0c61060fa3f67e6322491698cb5f665d924aa6cbecf2765ac521e050bd7a1f661846ebd91248be6a5c8a20ccaf5ece2f64e7165fab46ec62f665d921f83064d85a6c12161f0b0b65832ac16d608eb05f58216c2db60ccb046db37663c9a8f18c6ecc7b4ce716c1911d049b18c2cc6162b0f1582a8c12160b0b0b198326c15560a6570a8727663caa0b251df88307c18c2f9a9698c8bb2529327b5ac0ecc352413a60c1d050eb7a433db321c50b4d7bb662ffe0b3f0effb1b631db317ff059f877fc137e16ed5d6c79b66137e3311300971b662c3292d90602aeb6701b2dad986668289595b2e4d9654072b66aa7a0a3b0b1d8345c5802b8a8c96cc26fc180a80d9766c8318466226d4f0492a25446599ecd9998891aec81ae0825049287894659a64a93267793663c9a0ccd746c858143c0a0bef06b7a98645d91e8d9e86c954f41476163b068b8b004e9a1d0d99a40858ec147608270b33b80c301b31df30f8a82a543d2a36090bad87d6c11b60cdb048582c2c3e160c8b0f45858ac19561fab05f58786c1b36085b0b3587e6c2e160bab0b4d822ada2b21dff0bff82cfc3c9a1619176491aeddab2ac9904df7b5661aea0ccd64acb55643fc252190f27755666902163b051d9886410021fff3d488793c3eda08ed3761b3e643e3dc9598b028781417de66f306b7745663dba09d3612c826f419860ac30f618bb243c9aac99055f85864199ada590630954f45b921e390b1c828ec13deb0590b1d85814dc19da59a90c8313c2e4a27f50b028781413de166f3eae8308c187232a90f31709663dbaa85905de8586558b2164f17649486358b31725163987f9c2c2e) (ReplayFast.packedGroup 6 0xc9e5849292a9b13cbac795a7287afb63cb1fff047f82bfc2cfed8e5045f7079612fe0b7f563c7fb963ffe085f0f2f85d7d0a49eee58627abb97d632721d0baa858143c0a6ad704f7859bc18461dff41728260c3f062ec90b698326c3bc6090b042d85b6c12c62b510532836cc3c3a63dd0b6e60b96144a7266fe72c2095d9ca0c4f0b92bbb63d9cbeb193d48877fc164a8fd9068f6d39613a61fff6c7285ccc3e6e1e0f057f833342c327a8eec72c7ffda78ae0e50f928235c12ee1f9f0faf8582d6a329b64f072c7ffddeca17370b0782d7c19fe1619551c82ffbdecb1ed30fffb5594168617430fa1878dc3fee165f0fbf857fc2c1699910f26aad9536cb63830b1dae2a356cb1e551a40858ec147608270b33a21e4ef865691063d832d4181a093b05ea87e9c2dba0add0f0e82e742e1a25010bc6755963ffee9a50ef982fcc2fe61f15054a87a541b2a0b951b0485d6c3eb608db048582c2c3e161e8b04a5858ac19561fab05f58786c1b36085b04ad859ac3f36170b05d585a6d0cca1f57066b835dd0a4a085ec332c20058b4a8fa57032a89941a321719062b82abd11520b0f0b0cada04a34617ced132c586520ca2ec95fe8bb195b8cb0cb70487bbb63d8cb080104a4aa1942c621e3104988365d7e525f83059282adc18ee273f04c48231484925f9106096a19618020d49612c83444fb3ada790618641963daecd24f032c28c4132e0db70fbb8343c2c322ec967d285c94a43216b6e7d2d4865d7898fa585aa87955eb4adba505188265c3eeeebc517649362c2c0a0876edd2c2005a74a0ad50b6a87b5415ae1ed705bba9f13a74b0c0106a4a0e941a220b1157e260e963c0a9da56fdcbea04121d9da584008252414221e111bcc8595beb4b0801048c82c64da5a0c630b5c8c5638b4b1fff041b830dc2bee1df70517b0093d34bb1250602b4693934b09d30bd38345cabd627a0e8d2c30041a92faa50608834441622162906cb8315c3dae86a50412ada942f2e1725065b6da96196e0b2505abbcc644922c4a56bec61a979f8a17d0fd52c7ffdb24acaa50afb877dc145ea024e552c30041a9293250518830a41b6e1f770f4085e04179217c90506858641a1e160b7a5282094124aebc4fa52fa2942e4a16b7798c892443c9ad8a4e252c266da632168b05459ea43b14beb193d48b5c63d14b638375e28ee644032da790b1d87aec17761e870bd38345c4f420add0f6e8274c186208310bc887d443c9aeb193d488227419660a15052e87bcc11aa0bb904fc82d65206209831138820343fce16830fed8271c12e99325c29285865da4a34810b1d828ec104e1667355882abbda4bf5254692b3497f5020d3ec692c582c1a7df525eb9c8d2042c760a3b04138599cd562090ec292c79dc159e0a9f563c764963ffe09970fab820dc2c324bd57d40822db624b080104a487ffc2ff20b550baa87955744a0a11048887d5c106e21590b028255c116e63830b1d89e84184616a30f26878745ab60962dd12c30041a92ec250414830a43d02178105e485f241a1e63836d3c858ec3d760bbb0b0287814141a179114d87b09610021fff43e2b409419020919068c82c6418ae0acf051782abce2a20b0f04928793462b25ea30b0282d3c2d4683516424740963ffe8025061ba809610bec0258eefb83e3004b0c0106a4a3f141a220b110b14abf1617a2cfc5ed3c832db1f8b0801563c82b542daa1ed5054fa9f162c020901674861f163ffe0d970f3b857dcce16090ef5e2c35243ffe0c290efba8f0444b20d0ee9e2c7ffc2c9ac3c50666877db878b9dc55ee260f163ffe0ccd0fcf6f7163ffe0ccd0b7f677163ffecdc50666830db9b8b1fff5ae28333410bdb5c5866687ffc3efe0cff041b857dc145e1f9f0eefba3e43ffe08d10fa683015da0a1f8f060cb1b143c0a1605063785bbdd6320c230b51a96246c120963042d8296c12161f0b0b558326c12562ec905129d6eb8d8b0d490fffbac65fe0aabd105dfb56149a1a163b0f5d821ec160e08c7068ba23146c12175b046d8336c15b6090b0f858322c2d160cab0b4d822ac15962ec92d40824a418d23d4151cc8274c3ffe16ef069c83055fc62f38506376231610020d490fffbd1143c3e793d0f49a8914144ad945064aaed14d0eaeaa92d409c99ce3b609290b7782a0416a20c150ba08774411aa09650bc86ed163da609d30fff8bb2419360a9b0b4d87a6c12160b0b0f858322c1956166b0aed87cac11b617ab651c824142c660ac5066282acc3f8608f10bac87f641966164919da8214d31f22a56eca2c7b4d9c8a2ec9064d82a6c2d361e9b048582c2c3e160c8b05b5859ac2bb60ccb046d85ead947216330482bda439c8b08010fff9b08cd0eaeaa939338216c18b6165b38ed85bbc12160b0b064582a042e560aab06b587dac3e820cc1069c970ed15f1a24584e987ffc15ca08d504b28359416ca0b390659833ccf73262e2fa22c7895270a0ae5048a85c5411aaf7851764a2b44d846bc51042d8316c2cb6090b05858322c2f36175b0f6d87dac3da61fff5f8282794ebb6c0d10476858cc2fc61e3d1dc597eebef0b09d30fff8326c2d36090b0f85832ac16d6085b0f958236d9012aef9063785bbc2ecaf38590829d44c19e65008c9c2f0e141306ec85176470e161a928ad1361196a042cb609290645831a43ed63d410fd2a16142f29d5858f7d857ec2c760b3b0b33aa2a30b0b0c0106a4934342c76087b4f428260cad225a8106338799c12521fdb059d82dec1a761e490b2487fc412d2e6d0cf42c25241a921ed30fffbb2145d926c23755496a0410b60c5b0b2d824a412160b0b0645831a42eb609db067585fac3db6082b0ef4b28e43e5216330fe19806d75a25f8b06d9825f42c69ec858f6987ffc19360a9b0b4d8242c16161f0b06558216c2bb61f2b046db202418deca390b1987f0dc10a09630bb282c8c2d4675130b77782161a920ab31565aef441251ff05cd289aa0b7e0b1ed36d828bb2515a26c23042d8316c2cb6090b05858322c2eb6086b0f6d87dacbbb6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef705078243c19ee0bed66dac3335f5018db5cada828c43dee17f76d9a656d618020d490fffa06d412820a2904cb836dc3bee080f44da82894eccd89b5857bbd8542d6e0d0f05f6ad39418c209256f1a606d63dba09d30fffbaad4137a1f330459858dc125e08ff0b0ca6ad4157e0ccd4d9a820943bfe0bed0492b04d4189d9ab5c45aaecd3d56b0d4904e987ffdb66a0c1d050e858742fae082f0aef859fc16fe16197d9a9d68c2efe0c6d0b05833741b4e0ba70bd387e9c3fb60c3b0b1d824ec2fb608a7063385c9c3ef60c7b585ab02d5116b164d05129599b616b08250b9282c942f1e91510b0f702d7ee6a178f04a69c2542c921e4905128e2e4fc9e1e0504377dcd63dba1e6d06df9799563021fbd0589833f41459fb35d74a87cfb766b0a254d9a76cd6144aae34cd9afccd5c66a1eb70567824bdf869f3358400834043eae16377e1a78cd7fa6a17770b4f830fdf869fd35d96aa74d42feed2d4ce9ac7b7413a61fff571a8330c15861ec30459823fc3bfe1619689aba4d418c262a7062799d3ce129e935c11a8313c2e4a27f50f02a88d42cddd135855fbf8d4189e1725609ac7f85026b1e4d57727f8d63c9ac8796f1ac7934fd8e8ad17f0a6b8d7eeaad2d56b1a8786410aeac54eb1ac7ffdf86a1f57056782a7c2d3e085f0baf8237de8aa1619796a8582c18dac2350b929ce8c3c0a0daf511ac2534fc9dc2358b47a08d615c262a6fe1ac7ffd086a0aff041b828bc3bbe0bdf665485bfde8aa0d7578ca831b569ca0c61662a610d62c329fd5066a85b5c139e093f059fbd155e5aa160b063682534fc9e17af0f02a58a42e4a0b2504c7a4544183d9fd58f6e8274d2baa16e30f718278c166e1f2f0b1f82cf4197a17ff7a2a8582c18da7a8f0630a4f543d7ed3d50b929c2547c02afc8e9ead8a9c2c9d93d586babd854aa7a164f0bed87f6c164e1fe7178687d4c164a15f50b8f9cb0c81b624916c0a657561002a9d5058085c04116e52cf7a2a8582c18dafa812d516a7561002f6d5056a85b543daa163d0b00824041a7e160b776a831b43fda0bed3b5187a3bddabced57d408337b9dab0d7504a6b0553edab96d545e89d99de5a996d58400835d5e5aa0919068c82c642e320aaf2f5182fb538aacaa506309df33e5abfa95596ac31b5e8a9d2d58400825243ffe1f010440858c43c6209310564826dc3cee17770afb8283c121ef4550b0c8582c18da84d57d409835b09ab64f54568a54541aeafad10630be444d84694d1343aaab4418b621b90644879b4131216f7064a9e63c2c76d6b10592831dc9d2e42490f1e7dd5610021fff0b2694b3db6aa1f0104db879dc2bee0ccd552a76d57d6aa1e19562a7ad563ffefd55056782a7c2d3e085f0bafbd154199a0c6d04cf92a45ee29fd55eeaa85865caa9dd558fff82bfc145e1ddf05efb32a42dfef45506baba3e518a9e5558666a2f4572aaf455315e8337b72ab08010636bb95419aa0ad50b6a87b542c7e16010480834fc19be160b60aadac0c2e4a1e8f0570952f43f867ccef72afbb642c16f6555d9082b7becabba554b2a9599d7e7196558b279b08d29a251db052d8c2c558b1ba55cd2aba9543d7d9a55df9cba95615c2e980d52ac20041102177705078243d252a160b0636b546344ab1f3f0b76ab1e304ab1fff0592bdbe378ab0a9f590a8237b38ab0d7505f6a679358ab15cf4ecc73157bd5299e4c62ac31b533c9f455dc2a835d508aa1fff622a9d68c2bedc455bad1b32a308ab1fff3ad1820db70ab1fff5fca8265c10ae1f570b6b85f5c106e1637059b8575c116e52cf0b0582fb42c9a8114dfcac30041a921fff48caa7665752abb9504a0828a43bee080f068782fb569ca41230ff085adb772b1fff65ca82f7c187e093f6c8a72e5613a61fff41ca87ccc11fe1dff05f69048c3c9af014c1cac7ffd9b2a177f0b7f8237dddb2452339c17365613a61fff4cca82ccc15fe160b05f6ad3948a46164f0b92931458ed22c72cccac7ffd5d2ab215042f9148de32b1fff7b4a85c943f1d91958fff828c43cee1ef70afb85fdc141e0cf7048782fb592a1ae958fff859fd642a177efb4ac7ffdcd2a16ff4b4adce0dddb1e6958fffa679573ca0bed0fc77ea57e872ac78dd4ac7ffc117e0adf055f87cfc15ee1ebf594a7ca56126ea294d94af7ee5a52b0c6d714a64a56dfe60cf6f14ac7bb5cdb1a295860087ffc1482164106088365c11ae0c370f1b85cdc3e6ee49506369d68c2dda1dd6f24ac30155e2a164d04a68200412921dd777b283184196eef1543b485c94164a179705abbacc4cfb6f31939618d8244922f6392106b1143de2b092541b46bc5715a264f56d90bf853ee2be7150b0cadac5a902168ef38af719501b2160b6d8a88244124a4666ed8ac7b4c2c32cd151cacbb454104a0b25064799f6d96825a650b1582d8c1ac6090b05e187f0c19362cccf68ae58a5a1e22068e68ac5c94144a39594ed89a49d10b19515cc8a8275c2eee08f7061f824fd722b0adf6c8ac5bb5e8719915ff0a828c41b2e1e770f7b85fdc141e0cf70b768243c2c16c1158666a04562c32fa80ff0ac35254fcad61505148203c15eec9e50b5bbd8562fda1fe15a727585613a6b7e50b05a68543e660937055f82fb593caf014cd0af28543baec9e56ff272857a42a0b7f0f9fac85617daac78e90ac7b7413a6e8157f72b02e513ca16e30f718278c3d7e0c61400a89244aa7a17db049287f6c164e1fe7178687d4c164a15f50b8fb6057ec720cb104967a05618da0bed04cf85865d3c9f015ff72a0054189e0a190ff083335f9caeee4c00af02e569ca1fe10b2777f961a921e29049b87cdc2f2e17ed0ff0b63936fcb0cb70bbf8237dcfcb1619476c69f963d2a36090bad8236c12161f0b0b1585a6da7ca0d0f065b826fc2ddac5e4e9f2c35257bca0a29040782bdc17daf9e55a726f7979bca1dd762f2831b4b4462b08e6f2c352417dac5e50f14824dc3e6eb4e53ecea1da38bcbfee560f2a0363f3cb0c6133ed6e7961aea081d4cf2e1da569c9e9e5b7f987bb51db1) (ReplayFast.packedGroup 6 0xb42d0b276f0b63ffe0c1104cb8215c106e16374616c2cdde85b0c0542466d0b63ffed82d0f6b87ddc2b9e09df0eef87f7c2c7eb5ccec16c30041a92c2cd041283555459a93cd04a0828a43fee080f04a48301556ea084305c18bb2415ee0d0f064d82a6c2d36099b5a7282c9412160b0b0f8585a2c18c20a7704a5858ac16d6166b06658236c1516b59112488d8253a7193cd86a4b57343c521e37049ba8a54180ab0cd059282d5c10862ec9798c892458949b5cd8602b6833ab9b1fff4966ae7343efe0c0555baa09556199b9cdc0e68350c180aab7504218bb2413361dff667a85a2c164a0a8b068f9ea45a63181cdcf66b7b34127ed2ccef66fbb35b5999ecd8bafb4b33dd9b1edd04e9835d569ca553d0bed87f6c3fced2cd0b7187b8c3dfe6d370602aadd3b59bcacd065f87afc180aa2f4e566ecb343dfe0c055e466cb36180aadf4e966c3015611992cd84bf83015c519a2cd8602b8333859b0c050f6987ffdc19a94cd6a668350c168617430461878dc3feec0ccea66f933556e994cd84bfb8a33c99b1fff7c66877ddd19a0d0efc66c7ffd519a08ff0effba3362c16a0ccd466c7ffd619aa0cd0b05bbd33619b1fff0b7f832dde6e9e0cd8697a7663419b1e4d67a6703362cbe083f0f7f857742fbaa80d0fbf7bd3615fe0bdf6d4673d363dba09d30fffb41343d7a09bd06a18330c15861ec30f99822cc126e080f045e834cc11fea27555ba8260d99eaa34d042182afb469b0d750492835245d920c9b054d85a6c3d36099b048582c2c3e160c8b0b4585864199a162b065582dac2cd60ccb0f9585eac15167a914526afa45349a163b0f5d821ec3df617a70b6e82b74193a09290bb4b4c641a3e1f130b6987f9c142e1fdb049d85f6c138e0c272a9e9d4dc5e020bd10f0285e43349b17e7060b82b4c2c8a1752c526f313415a61e936624827bc2c0aec4d0b1d828ec104e553d04068bb153661ec4da306b4be42cddcc4d8ff38305c142e1fdb0b1d824ec2fb609bb0b53821ec2f4e0c272a9e82b74101a2f010b2e956dc2c0a2fb114d8741363dbae28d6bc682ef43e6e1e0f0f7f8b1cd56ea1fe70fed85f6d6f1a0d752a9ead3936f1b08430f5f75e3618020d490fffa9a3412820b310f98830a43bee1ff70be4aadd413060843057bad39418c2ccf506668586440321f8304928bb2419360a9b0b4d8242c16161f0b0b1582dac12b616db0b358332c11b636095f46821dc2c0ad319053b827342c26c48d0f899d76cc5b60ba50b1d82354134e17a7068b97e037d1b175952a485b94107208170bca85a6418760ba50fc385e15a6320a76d346c7ffd951a1f7f05efaadd5b51b08430fff822fc124a99e4e546c3005091a1641514a8210c124ae48cf146c7ffc3fae09f70b3f82dfd0919bc8d8f6987ffc168617430461878dc3fee165f0aee85f75e01a1f7ef246c78dd33ca1dd6e246d14f59349848dd84685f5c3dee082f04ef8577c3cfe0d7f55ba8210d44a9b08d8400aec3412320d190b8c87e5c3d6e09cf0f1785cbde6a21dcf7d8682c3c124a0aaf4e2a82fb4164ab4e50fa783184d79a0838fd86f2dd4155dbb0d8f69bd834187a1f63047182b8c1a6e0c0f05af878fd1c1a16bf05ff8582d2a1a0a4f050c87fb42e4abf29042182894465247330fb08258461d1950de11082b84124a990d6706831b42c32757f5f9466436164a0b1f5860878e596821e0b068585c2c12160b0b0f858252c3f56166b0665ac6a4492252470542bc2a39c1b1eed64a863837a9ea0bfefb06c2005b41a17010fab85b5c146eab7504218575da9ea08b6ed06c7b4d0fea1fdd05a185d0c11860bf70b2f820fc2bba17dd54068213c1432e80d0aff8582c3fda17254b148253410861e63042d8296c12161f0b0f058326c125639590512998543c0acb50f406fd854197da80df806832fda9ea15fef806c57fc2c16161904a68210c15c209250f319bfcc10b60c5b052d831b412160b0b0f858782c1556092b0b1c878e4d7f647fb4b1461fd797ea1e77054f85a7d56ea08435e2a8267b97ebcdf506baa77d55bea0801066a82b542daa1ed50b008240417ba0843727a677d61002088156fac210d56e9cdf584008252545ea08810b18878c412621777067baadd575ea0ab70bf68286569ca4c511764828ec1a76090f064d82a6c2c760b3b0b0585c951152090b05858345c3ccebf69197187eac2cd61e9340c48289459fa0ac5063b87f64122a2984dd7ac24945d92090f064d8582c17da090b5a728252c18c209890674b36d345eb82f5066aae45305eb8cf5767a8337dbf721eed19887b3d769eab21573f2733d73db22ec8c67aeadd419beb4f5869fb53d62c160bed608a793d619be0d3f0b05b83d42c3290f50f478249415c2ae351b0485d6c121616eb04a685bd321eb17255714783d6169abf750f47828642e4a4b82dfbac57a411c216f50b7587bac13d61deb048582c2c3e16168b0fa585d6c1456086b0fc585dac14b60b2b1b049920b56ebd37559ba72dd62e4a0a254e2a7cdd611beeed8d9bac234506e9d37586008352418821e29062bbca5306eb0c0106a487ffd1b6a1df30f8a82a543d2a0b951b0485d6c3eb608db066d8242c16161f0b064587a2c1296162b065587eac17d61e1b06cd8216c2cd61f9b0b8582eac2d3608ab5d3a8250414620a2904cb836dc3bee080f0f078343d8cea0c6d05f69bfcd7529c675d64c82bddf3cad8e4dd3ae41d41aeaf35137f9831b5e0ea16196e3a8243c116e08df0bbfbbb6344eb09d30f99822cc2c6e17f7406c771d7d8ea5aa329677b1d613a6d475523a82ccc2e660a0f406c751d62eee169f0aefb456348eb080104a4ab2642c621e310f7bb21d41912094d7c88721d6156e274904c47c1d63ffe08370afbab26320eb1fff7bda823fc15fe08370afb828bc10be0bdf0b3f822fc2dfe521978ca7ded62c326d2d75da87d5c2dae17d70b1b82cdc116e24d10aeb82fb50229ebb58f6eb4ed4137a17f7055fb37943bfdd3b5c1daa8ed42ddaba94d1daf1794127efa94c1dac79dc2eee)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xca5055285a942eae08d704bb85b3c113e0c9f0bcf87e7c18be0a5f04af8357c3ba6aead0f4f87d7c2c160c0547f0b66b4144a161950d687814129abf80ecd6c2b843ec209610547858643fda172549588581416de17591fd4686b7035ad295235d606b618da92b1059285c942fdeee1905476bab61aea1f5f05f68582d69ca83c55a8cba6a3cd5b9b2d0636beab410aef92cfd56c7ffd655a1ed7061b878dc2e6ef2ad59668775be55b0bed065b6cab63ffe9cad0fbb877dc3fee160f5e5682fb41a1dbcad857b8210ceb459cadc96687ffd695a0bdf061f824fde859b4ad8fffa5cb5895a17637a16833fb895b1fff545687dfc3bbeb2cd045f857b42dfda8add516a30b53d9ab72d5796b82b4109eb2ccf056ecb343da60b430ba18230c3dfe15dd0bee830155019af2d8602a12343d7e0bed0bff6dcb63fda17ff7a1665cb63ffe0d430fef827fc11feb2cd055f82fb43bfd9b2d8f6e8274c3ffebc2d5296826f41b7a0d430f99822cc126e080f0fef827fc11fed82d062782865659a0abf066687f84180a80d94b4a85c950269a52dc296830bd2599852dec96be4b62b9e08af5166764b618021fff6096825043eee1df70ffb8583db05a16b75966bd85415edc12d8fffb58b43efe0cff0eef82f7db05a1f8f596687ffd63ca1fe1045f758b61802ea2d0b2087b5c2e6ea2954d168210dec2a1dd6cd16ed0b42f2dea2de516aa8b62c7ef42ce516c7b75e85a0bbd0bb187bfc180aab75042187afdec2a) (ReplayFast.packedGroup 1 0x3ffecfad0f0c8315c1b6e0ccf0517824bc3e5ef42ce7d6c25243ffefbad051885b241b2e09b70afb85fdc141ef42cfdd6c25243da61fff735687c94114a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106)) (b20 : f 20 = true) (b27 : f 27 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 55, 65, 77, 79, 90, 99, 113, 120, 145, 168, 193, 206, 213] := by
    by_contra hno
    have : (neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 55 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h55, h65, h77, h79, h90, h99, h113, h120, h145, h168, h193, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b32 b38 b39 b45 b49 b56 b60 b72 b84 b96 b103 b106


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
