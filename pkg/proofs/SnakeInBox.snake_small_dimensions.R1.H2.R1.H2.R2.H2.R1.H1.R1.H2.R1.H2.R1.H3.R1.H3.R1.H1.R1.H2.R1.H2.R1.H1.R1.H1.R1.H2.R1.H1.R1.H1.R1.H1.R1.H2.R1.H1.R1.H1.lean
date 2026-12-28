import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(31,true,true),(59,true,true),(31,false,true),(39,false,false),(11,false,true),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(59,true,true),(31,false,true),(39,false,false),(11,false,true),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (∀ z ∈ ([(48,true,true),(31,true,true),(59,true,true),(31,false,true),(39,false,false),(11,false,true),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,true,false),(31,true,true),(59,true,true),(31,false,true),(39,false,false),(11,false,true),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (48 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (∀ z ∈ ([(60,true,true),(48,true,true),(31,true,true),(59,true,true),(31,false,true),(39,false,false),(11,false,true),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(60,true,false),(48,true,true),(31,true,true),(59,true,true),(31,false,true),(39,false,false),(11,false,true),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (60 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R2


namespace Packed33Bank.R3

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
  (∀ z ∈ ([(9,false,true),(60,true,true),(48,true,true),(31,true,true),(59,true,true),(31,false,true),(39,false,false),(11,false,true),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(9,false,false),(60,true,true),(48,true,true),(31,true,true),(59,true,true),(31,false,true),(39,false,false),(11,false,true),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (9 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R3

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81922811273347))) (.fork (leaf 81923079708803) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40134926016521) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (leaf 110511187435657) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))))) (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552966797))) (.fork (leaf 119690002524450360552145028) (.fork (leaf 1171471) (leaf 17043571204103)))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 43433863536647) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44531361898505) (leaf 44532435656713)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 97316511015053))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 1220629))) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46732801187861)))))) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 1253401)) (.fork (leaf 48930482233367) (.fork (leaf 48930482233365) (leaf 48930482233353)))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 101715094462613) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 101715094446217)) (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))))) (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 34636696870935) (leaf 34636696870927))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))))) (.fork (.fork (.fork (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 126945623549545180858433668) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 56628540137479)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360903) (leaf 127005338427527))) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 59926403964941))))) (.fork (.fork (.fork (leaf 59927477723173) (leaf 59926403915789)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 61026049810447)))) (.fork (.fork (leaf 61026049777679) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783057)) (.fork (leaf 106114751766673) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 64325524299813) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995733) (.fork (leaf 134702859460757) (leaf 131781917195880447467733156))) (.fork (leaf 34638307680295) (.fork (leaf 65425170161715) (leaf 65424633258023)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 135802505322647)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 106115288703129)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 136617030286623793684693124))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175)))))) (.fork (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 1646665) (leaf 40136939708425)) (.fork (leaf 48933703852103) (.fork (leaf 48933703852101) (leaf 44535120437257)))) (.fork (.fork (leaf 48933166948361) (.fork (leaf 48933703852041) (leaf 99135754527527676485877828))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 121509793849541))) (.fork (leaf 121509793849485) (.fork (leaf 130306960629957) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (.fork (leaf 52232238784527) (leaf 61028197523471))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (leaf 100949364644899552838074382) (leaf 122609439695047)) (.fork (leaf 113813078204559) (.fork (leaf 122609439662223) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 62127843434569) (leaf 62127843434513))))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981)))) (.fork (.fork (leaf 48933972254741) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134704470319253))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307415701) (leaf 121510330671253)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 135804250415303) (leaf 122609976533143)))) (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 119311441764505))) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 123709622493385)) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726983244) (leaf 105181121531399715726917660))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 1826911) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (leaf 140202699514015) (.fork (leaf 141302345490653) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 1892455)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835899593))) (.fork (leaf 147498100659037338362216616) (.fork (leaf 147497805479605312215908520) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662957)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946257))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329169461) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 69826975162423) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310192311))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))))) (.fork (.fork (.fork (leaf 8389615723) (leaf 8389615707)) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833435)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))))) (.fork (.fork (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4276489))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4342033))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227361))) (.fork (leaf 4325665) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4325685) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4292945) (leaf 4211027)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4309349)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4292975) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4407711) (leaf 4456863)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4473253) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4506033) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4440533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))) (.fork (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))))) (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 109962706092076) (.fork (leaf 11543470124) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 100067235512366)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 11677687854))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 12214558774) (leaf 14698332214)))))) (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 942139) (leaf 1990715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14228676692)))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035))))) (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 13422518344) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740))))) (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 97) (.fork (leaf 13087318147) (leaf 10939949187))) (.fork (leaf 77524764762243) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 109412615250051) (leaf 118482109776547054372307076)))) (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 79724190736521))) (.fork (leaf 97316510998665) (.fork (leaf 120899075936032527735685256) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 118209782145159) (leaf 101715094462601)))) (.fork (.fork (leaf 119309428007063) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981590152) (leaf 10537361547))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 103914386186381)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 55528357404677) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 22542605918217) (.fork (leaf 129363770408739961713229964) (leaf 131404458745999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 135802505322675) (leaf 136902151184567))) (.fork (leaf 69823350956063) (.fork (leaf 125908377215173) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 127008023044231) (leaf 112713566560397)) (.fork (leaf 131405532717199) (.fork (leaf 102762974726248130400632900) (leaf 134705007206611)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323896930263274913940))) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 118211661586583)))))) (.fork (.fork (.fork (.fork (leaf 135804116164759) (leaf 135804653068439)) (.fork (leaf 136903762043033) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 123710025212121) (leaf 15504023779))) (.fork (leaf 134705544192165) (.fork (leaf 146893563953245979992965286) (leaf 147498100659037338227769512))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 140203773452495)) (.fork (leaf 68727329300533) (.fork (leaf 64328208916533) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 140204310323415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 141304224768245)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 154751987681179281534091488) (leaf 4227349))) (.fork (leaf 4276569) (.fork (leaf 4342105) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4424073) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4538781))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4522421)) (.fork (leaf 4440509) (.fork (leaf 4506061) (leaf 4424149)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4407783) (leaf 4473333))) (.fork (leaf 4473335) (.fork (leaf 4456953) (leaf 4555261))))) (.fork (.fork (.fork (leaf 4424193) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 14228283476)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 11677491246) (leaf 12214362166))) (.fork (leaf 122) (.fork (leaf 98) (leaf 64))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨extraU1, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x12e0e2e8317408b810bb002e0fce83e740f38373b82e700e743b3a0d9c059d8267006743d3a0e9c069de1a9c0a9d014e872703276049c089d004e87c703c77038e0d8e82c7406383a3b068e028e8247402383c3be0e1c061d050e8087070760c1c041d040e800707fb707f603f686fb417d807db0ef606f6817b413d803dbc3dd81dda06ed0d760576c05d839da0ced02760476e00ec1f6d07b681db06db60b6c036d0eb6835b015b7e096c016d0f36839b019b61a6c0a6d0136871b031b702360436801b43f581f5b03d60dd682eb407583b5bc1b580b5a09ad00d60f56c1d580d5a1aad05560156e1cac0cad0256822b002b61f2c0f2d039686cb02cb7c06583a5a0d2d02960496c02583c5a0e2d03160d16e0a2c022d0e16830b010b6082c002d0fe683f301f3786f302f34079a1dcc0dcd817302734039a1ecc0ecdc0d98359a0acd01660e66c1998099a08cd00660fa6fe0f4c074d0da682d300d361d4c0d4d02a68253005370f260726819343498149b01260e26831340898109bc00983f1a0f8d03c60dc6c1718071a1d8d06c602c6e098c018d0f4683a301a361a8c0a8d0146872303237c0918111a008d0f860786c0e18361a0b0d01860e86e0d0c050d04868043078360e0c060d0506808307037830301034101a000c1ff583fd01fd437ea0bf403f5c3be81bea05f504fa00fac3de81dea06f50d7a057afc05e839ea0cf5027a047ac01e83eea0f7503ba0dbae0b7403750eba835d015d6097401750f3a839d019d7869d029d404ea1c740c75811d021d400ea1fb40fb5c0f68376a0bb501da0edac1b680b6a09b500da0f5af83ad01ad4356a0ab402b5872d032d4096a08b400b5c3e681e6a07350d9a059ac06683a6a0d35029a049af009a0f1a838d40c68346b051a011a870d41868086b820d000d43faa0fd407d586f502f5407a83babfc1ba80baa09d500ea0f6ac1da80daa1ad5056a016ae1cd40cd5026a8235003561f540f5503aa86d502d5780d5075541aaa055409558055079541caa06541a55c14a804aa1c55062a022ac10a800aa1f9507ca03caf86e502e54072a1d940d95816502654032a1e940e95c0d28352a0a95014a0e4ac1928092a0895004a0f8af078a038a86c541628062b0e8a068a814541228022b8785038540c2a0a140215870503054082a08140015f87f903f940fca1be40be580f9077941bca05e409e5c03c83dca0ee503720d72c15c805ca1ce506720272f0472007287d941ec80ecb0db205b280d943ac81acb81590259402ca1e640e6581990699414ca02641c65f063202328219400c83f4b07d203d286e941748074b8769036940b4a09a401a587a903a940d4a1aa40aa5e02a41ca5065281290229600a41f25079281c906c9705920192874941a480a4b04920092878903897f03120d12828940448384b061202128209400483f8b83f101f14378a0bc403c58771037140b8a09c401c5e1ec40ec5036286b102b1602c41cc5066281310231700620fa283d140e88368b05a201a2875141a880a8be094401450f228391019161a440a45012287110311702220422801143f081f0b03c20dc282e1407083b0bc1b080b0a098500c20f42c1d080d0a1a8505420142e1c840c8502428221002161f040f05038286c102c17e03041d05068281410241601041e05070281810281701020e02830140808100b00020ffc83fe40ff037f3c17f007f21df906fc02fcc13f003f21ef9077c037ce1af80af9017c873e033e604f808f9007c87de03de7c0ef036f20b7901bc0ebcc1af00af2097900bc0f3ce0e7806790d3c829e009e61c780c79023c821e001e787ee03ee40f721bb80bb980ee076e41b7205b809b9c03703d720eb9035c0d5cc157005721cb80cb9ff025c045c802e43e701e73039c0d9c82ce406703a73834e014e4127201381e39838e018e434720a380239e1c380c39021c820e000e61fd80fd903ec86f602f6701ec0eec837640bb013b300ec0f6c83b640db035b3e0ad802d90e6c83360136608d800d90fac83d601d670dac05ac80d643ab01ab302ac04ac805643cb01cb3c0cb034b20a59012c0e2cc18b008b20859002c0fcce0f9807990dcc82e600e661d980d9902cc826600667e1e980e99034c86a602a6602981c99064c812602267004c0f8c83c640e303633058c018c874641a300a33c123002321e19070c030cc143004321c19060c020ce081800190ff483fa01fa61be80be901f4877a037a7c0bd013d201e90f740774c0dd035d20ae901740e74e0ce804e90474803a07da60f6807690db482da00da7875a035a40ad209680169879a039a40cd21a680a69c04d038d20c6902340434c00d03f520fa807a9fc3750175203a90ed406d4c0b50135201a90f540754e06a81aa9055480aa072a60ca804a90454802a07ca783ca01ca436520b280329874a034a40a5209280129c3c501c5206290d140514c045038520c2902140414f800a07f241f9207c81bc982f200f243b920dc805c9c139003921ec907640364c3590159202c90e640664f02640464803243e901e9303a40da482d2406903a93835201524129201481e4983920192434920a480249f87120312408920848004987e203e240f121b880b89c07103b120d8902c404c4c03103d120e8903440d44f0544014487224191009130444004487c241e100e1386c202c2406121d080d0981420242402121e080e09f03040504808243810181302040404800243fe01fe381fc06fc417e203f01df1837c017c413e201f01ef1e0ef006f10d7882bc00bc61cf00cf10278823c003c70fb807b881dc436e016e301b80eb8835c015c7f825c005c43ce20e700671869c029c404e21c700c71c08e010e200710fd807d8c0f6037620bb101d80ed8f06d802d8826c403603d630758035886ac415600563872c032c4096208b000b187cc03cc40e621b300b31f01980e98834c40a60126300980f18838c40c603463828c008c438620c300431820c000c43fa20fd007d1e1bd00bd101e887740374605d009d100e887b403b4703680d6882b4405a039a3066802688234401a03ea3f07a803a886d4416a006a30ea806a88154412a002a38794039440ca21a500a5180940714418a204500851e00501f9107c881e406e460b9003910ec883640164704c800c887a441d200d230d48054880a4439201923e04900891004887c403c4607101b11058880c407447068802888244402203c23070803088284404203823c18200822081100080ff0c1fc00fc21be105f001f0e1de00de102f08278007861ee00ee103700d70fe0ae002e10e7083380138608e000e10fb083d801d870db005b080d843ac01ac302b004b0805843cc01cc3c0cc034c20a6101300e30c18c008c2086100300fd0e0fa007a10dd082e800e861da00da102d0826800687c3d401d4206a10d500550c054039420ca102500450e00a01f21079081c806c860b2003210e908348014878248004843c420e20062182880088438420c200421c104000421fc107e003e0c3780178203c10ee006e0fc0b80138201c10f600760c0d8035820ac101600e60e0cc004c10460803007d060f4007410da082d000d078750035040a82094001418790039040c821a400a41c048038820c4102200420c00803f020f8103c00dc0f82e000e043b020d8005818260006043d020e800681c3500150202810e400640c0900110200810f800780f03800d8082c0406003a03068002808240402003c03838001804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4b0b5585ce240531f350ffa4ff26100e0d07055489f2614ba16310f744af261a96082b0bd5826a410f20b909ae4c332413f21ef906b483742639308d3066982c0c2d2609f90435831ac13160b8b12a485cec56112cc98f4585e2c13161f8b051d895243e7637089fa4c2d8c131e0cd319848ed261476098b0f454cd261166169305f94f52612d20a5496a4c5e041612092892a4c5b6c14760c6305018234a4293224906318280c3e4608d30459828ec6493098b059d489262db609db04c587e2c16761e3b045985a4c11a520498f4585e2c13161f8b0b6d828ec3e760c63046982bcc11652d898b0a85a8c4b130df90435831ac13160b8b0b6d828ec3f360c631d44c334c55130d7d0f9e4ca262ca20aa89144c58542d460c6306fc85b6c7113098b04354a2263d4609cd0f3148226199217e906f4824a26e1308d3066985a4c56130a7304594cc2610020b61067085e025a130d7d06f18318c2d4608b29484c378c116531098fc58216a4213098b0fc585e6c167609db1bd04e82613ba17fd1ff84c826180209dd055a832d42e821e7d0bba859842d06170c9004c7f8c19a53ff18401823ca5fe308010bc5832ac77e32ea10bc04afc6179a3b2099f8c2f3447e309431d904f7c613ba0ab50f868343459e20a830f3e4c7c611960acb04c58292c2f360b3b05ed8de8255e31f3d1978c262c2f3522f19968878ea79e30be306694b3c613ba1f0d068685bf42e9a0b8c9878c24d43e7920f19db887caa7ee31f8b06654bdc656e2163a9bb8c262c14752771851d8edc6131608ea95b8c2e2c2d35337184ee8260c3d0608cc96b8c274c3f46216092b8c348c11e53971855a879d41a1931718fc5885c619560b389f38c2bec5ca20a7b064e8e9c62f4e1edc9538c300457620a9d160887b7410f617a70fdd82fec14f60afb06f885d041bc21fb10fd08232257630c010564886c41bc21fe10ba087eec4262087b050382aa243630ac91c588c5042dba08c904d385e9c1b760a7b040382bec155217690fd84e2c6159209d31e9882aa4100e090706dd879ec134e0c171998c7b74193a2f509e98c2b2415d208e90fd88e4c611920cfb1898c21ec17f5213184e9826ec3f760dbb043d8269c3fce3b111608488c613ba0c8304418382a68630da10638490c613a608070483836ec3cf61ec704d38305c1baa1edd0b6e83274592123d1856485ba469220dd5064e85f1c3dba1e7b0fd348746141a3ed184ed87e2c2c3536d1852e87ba24da3173904b1832ac65a31f8b04ed48b46153a2c109e68cf60415512cd185548201c120e0dbb0f3d8269c182e3f518b6e8bd4618ba08729ba8c2b2413a60a0706e382e9c3fce2c11055485b742dd2165d06ea8c5463ee6087290a8c371c1ba93e5197c8837525ca30ac904e987dec15f60dbb053d8201c17ce17a70554821cc2cba16dc9428c283460a30b39048d8292c2d552f918f8a821ca6f230c0104ee820d4146a0a9d0f6e89b841b192d918bdd8249a6b230ac904e98dc443dba16dd064e8d244155208070483836ec3cf61ec7060b8375459230a0b04394d246159209d30b2e85ba410e60dd505f3836ec3d8d3711948882b224e23231105644ec462dba2b11864e8cc462cba08729188c33ec140e0ba7043882aa415d216dc9488c269c2f4e1fa706dd829ec3cf60807057d85f1c1552087106748375258230ba70ff38904668021edc9c08c277418ce1ee70f3e8ff8615a60c830f694df861b76178693f0c2b2419f60a0719f0cd80410e123e1840087a842d420ac49af0c291414261f349cf0c367417e529e18400833243c2209110f584bb86688224a104b149b866d4209269d70c22cc1676098b05ad8588a79c3094b06a58262c1716179b059d822ac3db6344114d04bd8616f21ffd0f3c49d8610b63b618fc587cea56c30ac904e98201c1a0e0be719d04d58613aa3401046e8a58617ce316186dd8269a42c3177305914f98613a617230b5187b3411660c5d1930c31cc10e522618f458918444412c6186e58ef0448c3098b066182b0c4e01306184ee85bf417fa1ed297d0c58543df137a19a208ea824f431f3d053a8c1043f3533a18554821cc7b430a89044a87ba26b430a230bc84968610020d6115c04a686100225411d50486863fca0b2505624ba8615b20b389b50c5eec1b4d26a184dd85d0275433ca105618e284788208b29e50c298c3cc60cc31250c2c2c116538a185618db0251430d630f1b8363c2e5e08df047f82ffc76433bc111108c48411960acb04c58292c2f360b3b05ed8a7026243080106648ff042f021f5106b0836c446821fe90494488863d16178b06258262c3f160a4b0b6d87cec14b629c09fe0c332411c22d4111a0824a277830dcb0be587f2c13161f8b052585b6c10b60cbb14e0cd10411660b0b1e208798c6d830ca30f9e49b0619920b5f06bf824a265830cc90fff8797c2cfe09289a60c5e742e3a08dc9c60c2974155128c185d8827042e7120c18bce85b727e8316dd0f6e8dd0614ba0a9d05544ed0615921619048c82aa246830be90668836c25a831fe90b4882ec24a830899064c87b841a71314184fd82fec1b76087b05f382e9c748334010b6e4a90619920c290514822ca78830b0b04118258a68830d0b0b518798a70831ea30b688253260830b8b040d4810611923f818f448be06101217409bc0c5c743db92781847082cd41c192b81847085e0267030b8b0f6d48e063da217809ec0c36ec100d2d818f9e85e0414b60a4b06254a6062f521edc98c0c5d0443031e8904644fa063fce340111404da0618021fbb05fd85d042d1208c89140c33ec140e0ba71a40c29c418e20ac90b6e87b7415d21fa905544bc061a2a0aa89b80c36ec137527018b6d8298a760308a50f2185ce266030b650492829527a030c010fdd82fec1192168914004a406160a16f89880c58542d460bf89f00c281c18e236018b1882aa24c030aa90fe885d0254030c230b3c4c80613da165f06bf823fc6803300104e94900618021fbb1400c7fc42e813001844582a2c10e5) (ReplayFast.packedGroup 6 0x3a158511821e2542b1f3b171c4c8561346082306314f05612061e62960ac7a2c2f160c4b04c587e2c14961f2b0b6d87cec14b61739171c8af963e7a177d04b148f961002093d066182b0c14c616db04ed82f6c13161f8b052587a2c19560acb1572ca3042f0132e585618298a45cb08590f488f1142e7134e58533879f249cb28e51f324e3962ec217809472c3004159209dd04e987a6417321eed05f882aa4100e090706dd879ec128e09a7060b85d142dba0d1310ec4f99618022ba512324d99610021e8b1752834842f01326584e98b5a478cb293916084b1962ec608e30b62491962e821eed1432c2b243f76087b05038b0446f4b17a9055449e96594a094305074ae9616da3325054e8bf127b4b08eb06758262c17161f2b0fcd89b14167121a5859c8eca45d4b166b047587a1415893aa584bb8321411dd32a58b3b832142edd3ca593e282002594b08010664825c41ae21ef7059b8321415ee0cd90ff282ce441e20ac49592ce2243e553325856487b74134e0dbb0403828241551392585648df14155208070483836ec3cf609a70b738305c444932258f5085e02444b0b6d04e985b743f3a087306898294c15a5302586a182d0c3cf93fc58589879f25f8b0c9d161c4df1616da2d8493e2c7a2c5932178095e2c372c2f96098b0fc587cac2f1639c492e2c2aac738b0b3914e2c20042db22ea10f9e8ec642f0136c5861187cf24d8b08431ebc4eb1614962ac5852d87cf2658b0a4b052d48b162f36085b04c587e2c2db61f3b1a208eba45dc120c5975085ce45e8b08590bc04dd1619860ac30b314ed161baa1ec705e3836ec14f63d59057d829c24a8b0b1d06964e5161afa096294a2c2df41c061f3c90a2c34d42f013e458ba8824a25c8b08cb05658262c14960b3b05ed8c5e2448b0ad106d84f11619563f7105d84d116167208b3192487caa508b098b046582ec2408b09d304dd87eec1b76087b050b87f9c66d13385841687ab2470b179d066e4f6162f3a1eac96c2cfce4180209dd155c895e417aa0835061a828d41aae1ff706678267c2fbe1e3f0b9f82af41b7a0bb70f8289c14179a1edf054e8343457b22c109382ce414153a2c110f6e821ec1b4e1ee70bdd887e4607139059e0287b9c13ce087b053d8371c2c4e0dd50686822143dbe23f10b374f01613a628f91e7c836ec17ce21f9043987e4c2da623f906868289c10f60ba719fcc7e742db923f98fd187b7c3e863b210f33859bc10f6088510a8487e63f460d130b4e87b4c5822087b05138799c1a1a1f429e7cc7b1c184e0dd50686822145af128f984e985e0c128616d30f6987b7c3f260d130486821cc7dd20c269ebcc290c3e792d798f6f8ec842cdd2579943c87e4c153a217898bccb8e412c5217984ee8b0443dba087b04d38319c3dce0dbb056985b4c3c2e0b130f3e87e744461287984e98c2e458221edd1cdc821ec134e0da7058987b9c1b7617bb183082f9c2c2e33689cdcc274c58221edd043d8269c70220dbb068982f9c10e52ab986008d4e4153a2c11043d87eec417124b9843582cec620208b2985cc5ea4159120b9850485d027e730c0105648277413320b99052982094118e087b0bd48b0426a731fff05cf89b64187d29398b4e8bd4262730ac904e98f8e656220aa8971cc342c49413639859d87cec13161f8b0f958bfc410b21738961cc2b2459a209d2921cc5e74119938398fda85e0250733e19057d4c0e63f46092705b38cd625fb30a711894836324fb30be319744ef661a1a2bd9843d8289a67b31ec705e385f1c1b760a7b0f3d8201c15f61fa71a40487663f3a08729f6cc269c182e36d9999885b724db30bf104c48836255b334d906ea8f7a42f8a0d1305694d36613a616e505a2821cc3f260ad2906ccad641b7609fb1bacc5db41191275986ea835143f892b5990ac82b2266b30b2304c648d66433217409eacc3004159209bb04038e5662e821f9105544c5661842174090acc201c5e023428972cc28e419ea1660932cc5c4c3c4608f2952cc2b24140e17071e2ccdb4415512c59860082b2414e21f7b06dd826ec100e0d070ba0837c415520d15064489f226733169d043948e6610f622d09eccc33243fd20be904944966614ba16dc9cccc21ec7a01299984fd836ec2e8d21998564826ec3f760dbb043d87dec7c012a99864e821ca6533179d04c48f266628208c8964cc200410d6179b0f9e8e2843d86232906fc4fc6619860ac306314dc66111a0d4c938cc7f8c12593b198f2c85ce256330a9304694cc6615921fbb16b4821ec14ba0a0716088227415513119866c82b12423321d104b14f86614f617a6970cc2a747ce13619860082f9c3fce0dbb043d87dec3f760a711a0cc31442e812419840082a843e422900980ccdea413160a3b0669829cc50d127e98f6e8a58410e52be9857285b7447d3085d05544f7a6159209d3068a82c54155208730483879ec182d3ee986dd82f9a5dd31eab059d87ce475d30a2304594aba63e4217809974c334c1476163b04c582e2c167616bb05b9822ca61d3094706a3836ec2f76080705f38271c7682242899b4c23cc10e523698400889842f012d6984dd87eec1b76087b04d387f9c748121698f9c8a4027cd31f8b1734c32ac2e713669845982e4c2e760b8b061d4c9a614960bda9134c38347da209629634c23d42f5934698b7c87be43d460dd09434c81a4639225889034c5a8c7142276104594dea610d6179b1c50837e25753098b1b544cea6131616da91d4c28ec1a76098b05258372c1396208905244c6a63efa0b7d1f54c334c45e209629b54c7cac167126a986008b04410f61fbb0ba08314414e21f7b057d836ec14f60be70bd3890427e530c710538858c4651127298fdd85d027653098b0f954aca619a608fd0b9c48ca611421ef89e94c7cf4714217030f7c494a62c5a16129c94c5f8c116529298bce82b7262532d91047d484a61a56173b045987d9416ca17589d14c318c45e20cd29914c2aa42e820a071614c21ec3f7534299fe482b224853340106ea4e0a61236)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc9178185aa417e217f104948593c139e0a15066887c94182616f90b22821ac13160d6a9781c2b246e070a89055449c0e159209d312fe831a4142a23fd1c018262c1ad636031481c2aa4100e090706dd879ec7db136038fb882fc42fe2164f04e787c94182616449601c7c942fc60b6506224e00e10d60b3b1eee8a40411660b510668831cc3e6e25ad1728831c247fb0ac90b7685b3c179a256c92fec33244efa1fad0b76833b42d9e09cf05e682734475a098b05a58372c10d60b3b04948f77468d235c9045982a542d2a0863048e89f624efb0cc911de8fef4125216a91ba8821ec17f608c9068487dc444fa08b31eee821ac14d6098b0fc5835ac15d6287c913ec2cec2e76098b05c5835ac19d6287d90d08253c7a023f5c9fdec2f2c3f960b8b0525831ac197633bd9eee822ca477b0dd3169e8593c17e20ac91ba8821ec3f760bfb1e80891341192094f05548342418120b250ff28201c466a09cf0562836ec3cca0ce505f1823ac134e1f8f04c587b7414460abb0f0e82dca5a7b0cc90f9285f8c16ca0c4506b582dac13160b8b06e5823ac1076163b049485d4c2d523751043d82fec11920d0905c987f9415893fdd9fc68a2b466da281d16ee8276c3f160cab1ad64f7762d462fa096eec2b243cc609631a2085c8c3f86278d0fc78ca745cba098b06b582d6c2eda2b5d05548201c120e0dbb0f3d8269c182e275d0b114fd762c9e1f2506b2821124ebb09d306398fd4256bb0cc90b54824a43f960a4b065d822cc1ae60a730fb882fc43c8a164e972ec3324159209d306e5821ac167609291480822cc2d520b51063982aa4100e0c0707038241c1b7617bb053d879ec1b0e09a705938261c182e0ab904398317415ba16dd0b6685c743f5a0a8d1f7a8339416f1329d866482b2413a617e5054a85a54743a098b06e582cec125208b30b54831cc155208070483836ec3cf61ec704d38305c1baa087306728317415ba16dd0b8e87eb47de93a1d86b5828ec75c20a730669831143f5a164f06728d332503b0cc9056487cdc4bda0aa90b54824a41b960bcb04c582e2c3e56174b06358a5324bdb08070503836ec10f61f7b11d68262c1696086b059d8d1a42d2a1fe50b0a8253c1166376d17a68593c7a021fad06768f834139d376d84b18288c3f1e2b6d8f28829c266db0cc9056485b24142a2a6d12b6c7cdc775a0aa90403836ec3ef60c7105a885be4675a086a9536c334417d216f90435831ac13160b8b04a58232c2db6173b04d88258c688235a104594eeb63e6e25ad19d6c262c475b1f2b1ad64f6b615f63e190f6e4d6b6114a093892d6c274c10d60b3b148087be416a216a30459831cc18e21f7b057d836ec14f60be70bd3821cc18ba2cb49456c3324159208d51a0082f9c3fce0817060b836ec10f60a7b0f3d87dec1b0e1fbb04c38241c15720aa90b548a73412520a15121687cdc645b0c010638829c418621f910ba0490b67b320cd10b7c821ac18d6098b05c58232c2db6173b04d88258c68820a910fe1822cc16f20a230fc74a7361b961fcb04c58292c2db60cbb04b18d1043f8608b3051187e3c12a20b789a66c5f943fca0dd504a78e6641b8d20cd852a8ee543df12f4d8b6d87b6c13160b8b05a5821ac16760b6b1a3482a542c2a392906224a53668d21695049c485361802340105f387f9c1b76087b04fd87eec2eda08c91226822246099244d860082324111228009826cbe047de9204d852e8de327f1b176d17c6c21746f1b0a891e4c49e3619920a23045982cec1976098b052582eac3f96092904c885d943f71218d859985ccc3fae0c8f1f8c87efc13b6270d0fc5823841a6a161b07064923614061f3c9c46c200414761e3b049d8262c3f16084b11fa49c36100216db04ed82f6c13161f8b052587a2c1b96161b0565897d2621b08b31086c9d843e793e0d8b6d8276c13161f8b059d878ec79e208b29106c22841b613c0d9ecc836c2581b1e8b06258262c14960c1b0b6d8296c3fea096305be87cf24feb16db1c44827e257eb0889049887ba247eb1e8b06e58332c3c3625f58bc0896847b3231f58506832841b613ef58400833241132169905bb82d3c179e164f04e787c9418260cd3051d858ec13160b8b06e582dac12520af10b224edd6147621090f1d4cdd618260cd291bac31c4140a2d759bf087dea6aeb0c510bc68c4a414e129758f8985d1262eb0ceb1ed282e2c1b1634949b3ac2b246ea2087b05fd8232411d21f69163ac5b741baa1fa70f3d85f1a50eb0bc7183ac29ec15f520758fb4837527f6b087b05fd8ded6151208c893dac27743e1a23b50b7e879f2476b09dd068682a0c3e1935b586648372c6f2a0cd104944c6d6109621b5849d8334a7d6b0df105544bad6159209bb0fdd836ec10f609a705038de943db92cb5854e82b72696b08510538492d613f60bfb18a0836ec10f60be71e324bcd6180216ed046485b7414420aad068648cd613a608070603836ec2f761ec704d385b1c1baa16dd0505832526c6b0ac904dd87eec1b76087b0fbd8281c14e20a510554490d6159209d30fdd8b5a410f61f9d050387f9c5822339905544af5616721f2b065582aac45aa098b0fc58212c2c2a179b059d8276c127608b306698378c14e638a1063148b563e560cab05558262c3f16084b0f55821ac2f360b3b04ed824ec3e721ef906698b42471412355840082b8471c92d558f9b82a143f1d2555868b82a143d2d295585b185d8c153e170b0f21822943fca0cd90ba989dc458c922558ff283364432a0cb11a4a8362c2f160b8b0fc5831ac135621689bcac7aac10d621689dcac5a8c11ca08b299cac3324174a170b052a4b65615921fbb043d8281c3fce3265055448656434a0b390f958262c3d961eab043587ce452022419066885c22692b080104b087d842f012895996289b12612b0801066487a2c1b9637159f2285e024e2b26c50b9c8b9143cc60b391e8ac5df45a2b09030f9e4d456182a08b2928ac250c1019391585e685b7a522b0dcb0be58262c3f161f2b042d89b142e71) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e0d04b14986e4ee60dd51da282f1c10620a7b10554b06e134e37011eb54906e1bfa17449c0dc2b24193a1edd04d385e9c1b760a7b040382bec18e20a7105188ca227bd70be7060b836ec3cf61f7b04d38241c690121eb96058fbae18861f830f9e4dbae192e1f57066b87a5c59d608ed1a008e92a59d70be70ff38305c1b76087b0f3d87dec3f76090719a14ddae3c620c710fbd836ec17ce3e6a91b5c7e642c453d6b84d385e9c1b760a7b040382bec6685316b84d387b7242d71fcd0f164f9ae13a6087305d18cb2a4cd70ac904e985a743ee6277305544f1ae19921fb904a285bc43d520d909435cceac11660b3b0f9d8262c3f160a3b042d8923411a533ab8f9182bcc3e7a37cb04694d6ae46aa16590b9c4e6ae14b2178094d5c21ac167608b30b51858541bf136ab8f6e85b743e3a2f509555c5e6c1676258a9155c200419921e7106b882912495717a71b95829ec186220ab857d831c27e57179d0f3685b726e5709a70bd3836ec14f60afb0638829c42c623d589a95c5ea47b5a0a709c95c2b242fe20aa90403836ec587209a71af9498ae3e4a27ca9d15c5a4c11652a2b85388b1643ef616890618836ec12f62e589c15c219c1b7616669815c300418a2165111ac4bf2e3e4a08d29be5cddc42f3527cb866182b0c3f7e16bf0b858590c18263a289ae5c2b2417ce1fe7060b836ec10f61e7b0fbd87eec120e3acb86388c8b46c0132cb8f188274c18e2179d0fbd82bec1b760a7b069382f9c3c2e17a70f668d00410e616dd065687c541c153d4b866487ffc2f4a0dc90fe4830646729314b866487e9413093e4b8bf1825125c970be304964d92e19920a691ea44e92e7216360a9525c215c154a17969125c59d41a193c4b8bcd82cec7815344b8f9582aac1316084b0bcd82cec1276258a97c5c204c4185378b8b268268a4f170b3b0f9d8262c3f160a3b042d8334c501608d292c5cb02c1165398b8b6e8a62e62c2080698c5c7cac1556098b042582cec12760cd312858234a65171705049c48a2e3e560cab05558262c3f16084b0bcd82cec13b6093b06698234c7a1608b3057985a4c55120c629e85c29cc1bc6248d06314942e2fc62e129c85c2bec74160a7b044e8e9c27c172435042e8b5a26c1722811614883ca74170afb1728829ec3e3a3a709e05ca4243e792c0b86698234c102616930f9e4a02e102609930f9e4802e13a60dc70ff38dfce6b660dd493f9c588c18c53bf38439822541ba933f386b9879cc7d513df3846988bc43cc535f38f8e87b724be70ac9121882aa42e2a23d1163a4fbce65e60c009779c35a41be6278c9379c21ac167633bc9579c2cec116532f38638829c4106234189679ccea43cc534f38641879f249e70c71053883004186234189079c300418e234b5041885d024ee7171505188375450ea0c7091b9c201c120e0dbb0f3d8269c182e29739b6c8274a62e7393312d98e18c2e0a38931fe98eecc3e6e327396aa83214189e09390f95822ac13160b8b043582cec2f563ddd045989ece3eca3a149dd9c2b2413a60bcd0b6785bb4409a29029ad9c279410e525b38b828bacc712529b38b6d828ec12c60a7306694bace18020ac91e498c64c2e8209bb0fdd836ec10f609a7050387f9c1552340112cc8274c2dda0d490b6782f343e6e0a5d0b1882b7454b20c9d044a821ca72670c010564834a45fa6340105f387f9c1b76087b04fd87eec50661705049c8a24c792631930ba04a0ce53c60ced1d098273a7fa735e31ca14bf4e56a60d0510698e24c71a616ed0b6782f34139a1f3716aa88eb4190a098b062782d2c10d60b3b049c8f7746b9208b304558218c3eca0b8b0bd5821e271a709d31432892d453c520d386008e24c792631930ba085d245b292b5391298313c160a39430ba48300413a638931e498c64c2e821fbb1f498b5a410f60a0b1529c7f9c67322c109129cb14c2eda3c129629c30042e0a2d930b7685b3c71263c9318c982f342e821f3704dd878c42ca20dbb0fbd821c25b27389306008f24c632624350ba04c64e1bc217e11a494fa4e159209bb0fdd836ec10f61ec71608821a41ba93c93860887f84692716cf05e687cda712709391449c7cac19560aab04c587e2c10960b3b04ed824ec3cc6231384b18334c11a60af315844944e3d8e0dc706dd821ec13760bfb14f14b84e3d2608b29b09c5eac670209629d09c7dc417e2164f0f928c30a78272be31c31830046ea2087b0fdd82fec11921e890ba087fc42c9e1f251b314af8e15920d2914328a78c47320bfa9af1c2b247cc60d2910f14a78e18022ce304644878e180234e31a0082f9c3fce0dbb043d827ec3f7637591671c37c46d8534e385648274c5ac61e890bb68232413f60bfb06dd821ec17ce0dc71608821a42d3a3e5096b1c30042eda243506f885d0252c70cf5061c82cc42cc13e639c318f68a5cc70a3105544d98e18023751043d87eec17f608c90fb88830c18263f8104e74e18e1592340105f38305c1b761e7b04fd8241c15520c6910a687eb46f693da3929188a8c4346176d1ba8821ec17f6218090d1c5db418023751043d87eec2e821ff104048fbd245470c010fd68dd4410f61fbb05fd823243ee21e890ba087fc41012164f04e787c941826164505b582e2c115609389291c2b2418d20aa904038281c1b76087b0b7d827ec184e09a70fdd8bf0c3f5a08c90f44830042e82080904e7821b45e6a16ce97e1c30046386164f0f928d70c2e821f7104048c30c139d35c3860087e0443020ced04844c70e2eda0c011f61c23243fe236c38f4485d024d8709dd04e982814180a16550f8a830e410e61e7d064e8996251870b8b04554c30e182620c38669859142c76374385c582daa4e870c01063087e841c093343860082b2418e20a710418828c472b1394386278ff744e06340105f387f9c182e0dbb043d879ec3ef609fb0fdd8241c5f0616ed0b6782f343e6e0c7106188d8625f0708c90fb88a60c3e6e2e8306e58fef45e06098b05f8835ac5806164e94c1c300418e20a710fd08c5625d07) (ReplayFast.packedGroup 6 0x96311348d71c2db631c704c58372c47ad240f9d738e39c77cd280f9efb88d54401f1e8b0bc58cf1c13161f8b050187c8c14761f3b179d4f7de684e09630b6d87b6c13b6098b05c587e2c1b960c2b068d8326c1b36179b06ad82cec3d76169b04cd8796c2d76161b0f1d8ae9c13be3efb060487c9413dd3b7794ad8c5dc114617b511038798c141a16db1a2b8262c762d31779a3b8cc5c1546267711aa4d9de6cf6357a933bc7a2c2f16342704c587e2c4e0e2c778f9d822ca68ef21b70551881dc6f6e39b71a13481de42320a0d1343896ea6f6f08010fda829342f0239b71722889a41a6a0dc10f588c71a736f29bb1d7382c946af521b784008881c678e1e630706828342db61fb504c585e042f360b350f9e492de432e08c3066182b0c2d861ec3049782ffc17ba0c3d0be9830cc14c6170b0b6d87b6c13b60bdb04c582e2c3f160a4b0f458372c10d6166b047587fac107617ab0fed832ac2c361e3b05658f75c4c562bd7070688f5c2cee1e6d1afd4af5e4b422dfb0b3b48f5e7dae08009eebc20043fde1e8514ab83834141a2b57136b8fb5e7b32270d06e082ec24daf08010b3b8e35c59ae0ca10f50827e259af08010bc087f04760138d78bb78ddac2dca261b0bf282454113e0b2511f0829d256af08010fda85e041a6a161305a98334c164a0b9294abc20044b421677142b8d15c2e421781046082b042eda0c7906d78b15e3ca22a709a2bc20043fea16c11d9d4a15e495623970bb78ddac3c620c710fbd836ec100e266b149448e5e100231970ffa85b042f0209210590827e2632f3d7b04004865e2e162a67110b8ca5c3e763a978fc585e2c46a93297904b8ac5a452f1f251f7d4f25e3e7224971a4bc29cc2c45249785a98334c160616950f7c4825e662e0a030f91822cc14e626169d8bc346c11192b17918b8cc5e678e2354918bc845c5a2d3d17925587b725a2f1f3d0bcd8262c14762666948bc29cc12e60d2c908bc208c1afa08b305798985e16a60a3b04c587a2c46a9221793438eb9c71ce3be70f9e85e6c131616db0bed828ec3cc6330704528a6ca77cf25e711038798c141a1edb04ed8340c5c0d25e787018280c3e460a0d04598786c14e6084b049d82d4a75cf0b3b0f9d8262c3f160c1b0b6d8216c49cf213b0f314e39e66ce0a0d060d8786c440e098b042585e6c12762ea70f9e4cd9e10022967043a8380c440e33c710a28383252cf1f3d0bcd8262c2db60a3b0f318999e4e0e08a514354a99e684e09630b6d8276c13161f8b06e585e6c2c362355070689e9c638e35c7187849e9e7b32223b13864ae9e10023b270ffa834d4126a088d0bc087cf412420d2105908aa9c5d4f1f230501822cc17c60b529553c33243ffe1f031d9d85a4c11662e1b04ce82f8c3f2a169506ca82dcc16d2091d04944ec9e10020cc90fff85bd42e421781066082b04584e1f3d070185ed41a061fcd0469858b45c961695058e822cc2d9239e09613c7f8c15f934278f4585e2c13161f8b0b6d8ef1a404f25a1047085e2c4e1a1f8b1de3ca85412c52bc7925585b72678f1e8b128385e2a7b8f235505064b71e2eda29729ae3c200442322269043a88512638f0801066487ffc2e160963108c889a42db61edb04ed8262c17161f8b0f4582d2c3d960dcb061587aac10d60d9b0bcd820ec2d96082b0bd58266c3fb61e3b13c387cf419fa1f7d059a8c6a416a617810fca85a541b2a0ca50f9282c942d421ea10650827c462760b93068e892e42de608b91c9d49e1e10020875068185e0411a62fcb06e085f043f821f950b4a83654194a0b250b3c87ce450f52687841182df41afa0e0d165d8881a790f1f3d0bcd8216c13161f8b0b6d85f6c14761f3b0f318cc1c4e0f0dd314d982c945375330784598a1ac15e61f250b0982d4a4a0f098b0fc585b6c3e7628069083c5c743ca23ffa9703c2e2c3f161fdb0f1d82d4c5f96373a9103c306c2c36098b0fc582cec13b62807971c8798a600f24ab1f954801e124217809ffdc29c411f60afb0bdd829ec124e17a70fc685cb43db92dfb86768d7ee4502087b0bf887eec17f63a0b194d4fbee2e163afb166488d524df722491f0d4ebee6cf6357b06e9893ec79f71f3d14358b3cc2f3524fb84008c6a45af60d7d0669828ec1276295b04c58212c3fd61e1b0ffa8f5ee2e420a7496bdc812446a9357b84598a6cc1316179b1e2587cf419a622f11e204d9ee16761f3b04c587e2c2db60a3b042d8ea2412c5347b8f8e88e1248f7228118988232250f70cc90fff837742f6a0d031e9487c2416a60bd10b09859cc1ba609a904ce8a4ea4b771f3d19788306a537732bb0f9e87e6c10b60b8b0fc5830ec3e760b93179d4caee10460d7d1b3482d4a59770c1b0f0d8262c10960b3b049d822cc15e60b52979dcac2416a5373b85398584a4e770ddd053a4ecee10021e630b6d8262c3d16171b0bc0824843c99393b95e48a4ee16d20928989dc374c1725213b87068a51414192e3b84008383444760dc1142285e6a64771f230459488ee10020e0d050689e041b821f3d05d88380c40770acb19348798a5fb7335b047088f6c13160dcb1ecc8976a47b70c1b0b6d8a6cc4f023e1a92edc5e6c59b60e0d0b0d8786c3f16084b04ed824ec3cc608d3066982bcc14063c4a966dc200463520dc10f9e82ec419960acb0fc58292c2c360bdb05068380c3cc5335b9c4689c3419a609630f31829cc1afa286a94adc28ec3c76098b0fc585e6c167609db1d2dc798c54b70aa30451822cc78821f3c962dc27643e79345b8fce8aa6248b70ac90b7389e6c79a1305b860087eec17f608c904448be024f370ac90f738379c10f61e7b05d387fec2dba08e904644e66e15920d8705c3836ec2f76080706fd8271c1552207504644ca6e530608c8914dc5da415513c9b8564836a46a55349b84e98b3ac5f22261a944dc36ec3ef62982904dc30041082084f0f728339412113b1b856482324175229831e8dc274c15f62e51053d87dcc74e1291b84dd8201c4c01211b957885b6a7c37286b0f314b86e2e16)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e1b0604821fa8e4309790bcc8d6b2b6431fff366082d548d82612104f687f3c2cfe320105f387f9c182e0dbb043d879ec8e0209fb048382c7c2eda5121b81082322c2430ac904e997004d4420c1d050e93e048e02171f04c49e88611923b1f06d65a886180209dd0fff9108413320b9905178d0042fce47010bdd8353c3e8e0824a210d8704a0425821bae08d002d043244d05f882aa2e04351c10564540863ffe47010f8f8e53c13a6169304598262418e608c904fd836ec148e17470b9382a9c17ce0c250439836142fe60dad0604820b2eb830be70ff38305c1b76087b0f3d827ec3f7609072a0054706c8023680b0e0ce53c14060d03110385db43ffe0bd70fb68f71c157d46c184ee8274c3ffe1ee306ff91c042d3e176d04c48232453320c24b660c277413a61fff2ba085b8c1b6608ff06ff93d048e02169f04c48232413f60dbb055385e741b594f418b76954041b7d57418fff95e049f0263413ea08325c145e16ed125b87b3ac6831fff0bb6859fafa831fff2e0085db417ae1fff1ca78280c1a0616930f318881c116616db0f6d8276c3eda096d06398262c17161f8b330082afc2f7e0dcb061587aac10d60d1b064d8366c2f360d5b0f5d85a6c13361e5b0bad85aec3c760a7705068f834574e1f2505118f25c2fde09af05b78339469354f818fff85db43cfd578185648274c3ffe4d81040e830743cfe0cdd05d3821ec17f608c92380826242e3d4d81860082774a302099905cc9a6048e020d4eb4c0c262411922999051254606159209d30fff8c27c17ae167f2e0091c043e3e09890464827ec17f60dbb043d8201c1a0e0a470ba382f9c1b8e394f050182c0c2d261e6304598276c18e61f8b0439832ac162a0c2506ea8361415ca4d010554829dc1aba16311ed051c06164a347ebd80c262411915b0184008c5fc692a172505d8834e41b6209c1184a826442eb14d0184528c5faea0333f904395540615ea2a1eb280c21ec3f762982bc80c274c1b8e0ba70ff38375459220cdcb080c200415c20e0d0fe085ce2dc031f570f708a782ec0308090ff88324acc031fff05eb82afc4b420a0cb500c27741376167b06dd879ec2dce0a671dcf57006189633c705258280c55895401a20082322c8030c891f5a5100618020ac90f448e5fad00309d30b9182bcc1c1632610459500063ff63bff0f3d8350c1bce16d29dffc277413f61ffb06dd879ec10ce0de70f3e82d0c2da529ff859d87cec13161f8b0b6d8216c491a1e629d7fc27741376167b06dd879ec2dce0a67181285b4a71ff1ee717cf8350c2da520ff8ff282fe27eff0c01056482f9c3fce0c1706dd821ec3cf609fb0fdd8241c1192397f8ba082a247d69317f9a4a82ce242ff0cc905b28cc04142608c5040a8291415e20928913fc2b24100e23e915b04d1fe10020cc90fff87a4c13261f3d108f85e6c3f360a5b04f6837b417da17ed0ff685b5c3f9e167f06bf823fc10521fd30bb68262c17160a4b0f9582a6c16b616db0bed828ec2e96081b0f8d8336c189609630f318334c727e17810f108957c17de0c011e9fcf82c50012d3f989f82b226a7f08d10fa88268a727f08010500890fa627f09bb0fdd836ec10f609fb05038e8fe11922a3f8bf88dc0a647f080106e087f042c4609650fdc490fe1002275f052c87f04178225289fefc200419921e250b5287a9442be1f3d0bcd87e6c14b6098b05c58292c3e560b5b0b6d85d2c10361f1b066d8312c12c61e6305798847c53660bed0ff685b5c10520bef058f8957c14020a5913afc24e476020cd91a4a88d5413a209a3063a859324abf08010bc087b6446d6093890afc280c3cc616db04ed8262c3f160b3b0f1d8264c2d260cd3058f8e4a415dd385f984f8d004182e1e7b04838f47a5f3f09dd063387b9c773f1e7d0b6987bf415a5239f84ee859d42f3a0d0d0b8685b7413fa09a70f3e836ec10cd2e9f84ba85d026d3f09dd0bce859d42dba09a705d3836ec10f608670513879f4196a0d0c984fc5e74663d209f8526829d27e3f0bc50b4a827126e3f17ad04648ec7e154e0dbb04fd4cc7e73163d1e918fc8dcc7a3f0ac90bce8f2643d120a8916b182aa2623f179d15e34847e6cee0dd31e7d4b87e19e608b29b0fc2e9c3fce347b04394a87e159209d31f378219418ca1665052b85d7c1baa170b04e385eec170e08a515f78377475dd2bef9b3b8374c79f635ef1f7d8ac3a6bdf1fc31343835f418460cd305578a56c16f2228f0f28826da75df08a5166489bec5366098b06e58b5bc3f860a7305118334c155e093b05bc8212c3ca21e1b04db8f6644b422e3b19ad4b5be12c609db0fc5878ec11a60d031f7d884627cdf080106648f63c3c22091105888355c3fae08370f1b838042e02170b139783774635e09630f6d8276c17161f8b0bf58586c3c7608a5137d8234c19a60d0305f1880a2635f26af0f708eb9c4bce203b0f5849abe1a2e08a5137d8374c18e60a7314d98334c13161e3b0bcd82cec3f1609db1d508ddac1b2d272f91178258c2db609db04c587e2c3fd6171b0bcd8586c3c761f3d04528f8be63523677046987fd415e616f304a6829d2445f1fc313a78df3c3e7a179b04c58232c2db609b10f3187e54431d37cf85be835f4459e3ecf04d887e5419a60a3b049d8262c10961feb0f0d829d43fe93ecf84658332c13161f8b0ff58586c4e761ff49167ca56c16a60cd30fca82c94136232bb046582a8c2de6098b0b8d825324e9f0d171ca78308c3d2e1e51053887dec1b760be71b274e53e3e7a179b04c585b6c3cc608a510c74d93e180209d304be8308c3d2e1e510538823ec2f760b8704138249c114a36770679821cc193a09e51ffd87e342ef2162105da4f63e496e1e3f0b858eddc421e2f0f1f4788d52431f29b314354fa3e10020d8b06258b03417160a4b0b908c23a451f25a106b08362c18962c0d05c58292c611f081b052d89cec3e792f0f95878eb9c4d0e38e71e434ac3e5c8a0963113485b6c13160dcb0bcd88f5c3e7a093518e34843e1bba280f12078b914684e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9db049d88c4aa3131e2b06f58f52a831308073f44c36ecf4c15e89866085e02dd133751123d8f9c4ca01568985648fa0448f6087b0fdd82fec53063b1b0fbd8d9d479a1428984008c5fc692a1ed915725322613161f8b0f9585e2c10b67608bc44c798c67526050b444c5f643e054889860082b241012305b0ba082aa414c208070686836ec3e5a316ab384c7a4c2ea54709bab082b22f6133743045556c2613b23f1eb584ce1043d462cf30b8d54c2615920d290b5485c2cd4115d098664822cc2e760cbb05c58292c14561fcb149d564264b422244b484c36ec13767109840391002a21308011ad588d543e7a0b390b9c8376473557609b8688c5fc692a0dd90b9c859643e796a09bdb098e44f8626208a904cddc42ea56209860087ffcfaa275c12bf887a244a260dd516b185bfc13fe0c2f041f837c42e827ff1169f938c2801316750f565ffc613a64f312338821ccd9e26270abf8c274c119209fb06fd82fec2ff60dbb0bdd821ec14f6172705538585c1b8e0ba70b1383754bde241f13fa88274c19660a0b3c80836b4113a082ca0f8c274c18167f50af78c7ffc2dfe09ff0617820fcc0e262f1357893cc4c4e16af18b3a82eb4105a16b5068658bc613a60c0b0439837c4d9e30c0139b88232413f617fb06dd829ec1376097b05638339c2c4e174105ba827748ee20c950f29879f41a1a09fd0b8651dc613ba091505988254c1b061660b9b8c3004159209dd0fff87a24131216ad0ba087c7c13760bbb169f82c941b7617bb0bdf8309c3ece0ae704a987dc417e217a9064185fbc161a6671860999ac28ce30c01050b8585c1b7617bb04dd837ec6301627186008274c9f6208c904fd82fec1b76087b04dd82f9c174e1741043987ffcbf627b513038c2afc10da17f10bdf57ec616ea17f1376853ec618020ac904e987ffc3d1209890ba08fdfc13762d3f0439836ec184e1e2704d387d9c142e1f7105f885ea41b5223850b7f827fc185e083f0bdf87c7c2fde086d05928304c157e66b113da87e32cd6309dd0fff878d474121e7d04498300c408a25710fe1826bc3f3209653fb0825143e7a32f106b5512c616c617630ba9562c6139e086d0b67522c6177e70b18436822faa1630c7f0436826fa8163085f043685e7abe6316bf043687efa9e6309d306058300413a64d310464827ec17f60dbb043d826ec154e0dc70ba08375414162c68a698c300415921fff0f4485d0413762d3f06dd958c4134e0aad0bd4833742f7e086d0b3a82afa9c6317bf043682afaac630c0104e99bb441b7609fb0f63823241baa1e89050595f442e817c3186008277413a60df1185c9f544b4a273d1065985e4c2da60ad30f7e879f4b4c20a8306ea8282cafa217410f448dc7aafa30bbb063d8b4fc2f760a7b0b538229c670973d184ee9f144b5a24ad10b6982b4c3dfa1e7d05648277413a667510b6997d442ee60a833768836ec3f8e1e2705da836a43f196ed18600826ec2e4e0aa70ba0820b43d120bacad68c277410a65150a568c300480023aff18c058b461ad60b6b04c582e2c3d1608ab38685d346100209631a138276c46aa17810fc5821645cd170d184008d2542f020a590b9c5fd46f6a20872afa8c244cf8a16f519ecc96c04692a1ed911f259d467fc209dca3a8cc58413757b518b4e88e12b6a308010b2c829645b0173519ecc82ec2a6a3093d0b5f886342ced7d5184338319c14ce0dbb043d879ec13f60a070b3d95002b2a3178b19e387e2c15462c76a8a8c79f43c265a511830823cc408a0a170b0b836ec2f76080706fd95002b4a30c010b738379c1b761e7b04dd87fec63017c5186008274c10e60be70ff3836ec10f609fb0fdd8c602b0a30a7b0b135a1463c260b430f695c1462ff20ab8a828c939c12c560518bcd82cec3d7633490f9e5be462fc6081323b05de4619a608d30409915828f230a3b0f1d8262c3f160dcb04f58f66414a96391866482b243ffe1f7106f882fc42f5217f106d488c7c2dfe09ff05eb87c3c185e1e5f041f859fc2fde17bf0f928304c19a60a3b0b1d878ec13160b8b0fc587a2c1b961eab0b35823ac1a36171b064d85e6c16760d4b0bd582dac2fd6169b04cd85d6c13d6089b04ed824a4f3c24fe10f9e8300c2e0a5911358891c4616ca09650b1188522d6230cc90fff829146c960985040a8264c14aa0dc51ecc859a43cd2170304818dc642f99591184008300413ba1fff05e6829dc14e21f7b047d833ec15f60dbb0bdd821ec14f609bb0b438219c17ce0b8704938585c17f6368105e385d043cfa08c90f8f837543c420d09040a8264c2f020dc53c7082f64135e08b904b28256478d54fe18b829ef8416ca1fff058e885aaf7c30801060087ffc128a0a4505ac83564130a178104d7820543c420a550ba08f6646c6a0a76bcf0c7ffca3c2170518d48f1044a8951e18fff87cf4adc20abf0b828258c3cc6229712f355b8610020af50b8291d8412c633f31f258a45c3f821734b170c7efc18260cd30f1d87e2c13b63f190f828f26c2ced44e19980822caf1c309dd17b08274c15721f1504398e82412461f8cbfb0c2bf4128a095b042587daaeec317430f6799d862cea170ca3b0c9bec423d7b6185d482b22b6c308010f318cf1c13b617811a4a87e2c3db22170aeb0c274c1b8e1fe71df95d58613760807122682aa28ac309dd04e987ffc15263fdf14ff96c842f7a087d04e185f0c2f66083706bf87bfcc0c24701064f5e986134e3780ad30c300415921ec704e38371c1b7617bb043d826ec100e08e705fd87b9c11920ad33b0085d0411120aa905f885fc4192560618bb692a8487421655056482624119209fb05fd836ec10f60807052385d1c174e0c2515f48361287430ac91ca78280c16061e630b6d82624131608c906e5821ac13f60bfb06dd821ec100e0dc706ea85f941a2a0915055487dbc2d520bf913608334445021e76a550c2d5411aa394f050182c0c2d261e6304598276c13121f8b0464832ac13f60dfb06dd85eec148e174705c3830941b0a472105d78288c114a) (ReplayFast.packedGroup 6 0xc44a5dcc2004167217390f6c8bd12877345b904b18798cb37279990f9e884ec12063050a2dcc5b6cc4b22af0acdcc33243cc61723225c8328ce8720903050185e943f4a0c6f1ed285b142c3e09150b5283004613e179d1f0585b74134e082106dd85d042d0e17870598820e419720904a25cc20043e7a179b052d922e613160a4b0f9582fac18360c4b059c85ce410b217812b9cc7a84f8716739841085d028e7308010664825c41ae20c2904c7824043e0276390bcd87e6c10b622c504c582e2c3f161f2b0b6d85cac19d61f3b059c8258c3cc67439051187f6454820af32a745d8e63e7a74390f6d8276c17161f8b0bf5832ac2c365239859c85c0c141a7c398406821b43e696c399520833ccd7d1743984b18798c144609030f918d112b0731f3d312c8258c3cc60a2326ec580e610020a01042c88b942e721eb704bb87cac195674d104c587e2c1446179b04ed937643cc563d98bc08240c1b72539906f9829529bb30cc90f9e87c8c12060b390f95832ac13161f8b059d827ac11660ba50bd282952bdb30cc90fff827b43fda1f330b6b8275c121e0b0f0fe78597c2fbe167f06bf87dfc11fe08290fe9828ccf0b24e990f9e835bcc4b209630f3185c8c120608a3070182ce43e5608ab065585aac13160b8b0fc58292c16961eab0bd585fac2eb60ccb048d822e44276080d058c98d24418209a706d3836ec2f7609bb0b4385e1c17ce1617065c97964e1621f34af2cc200418020a010fa08c8fc1b8217d10ba082fbc3d620b31043b832144d856259840085b6c13b6098b0fc587a2c19560b390b9c837645e897859840085e6c3f360a5b04c582e2c14961f2b05ad85b6c3e360cdb062582ce42e7209630f318240ca7321781042c8588aa7330801045087a8415b2378aaeccc32ac76322ff0a6ccc308c18b226d0aaccc258c3cc60c231c505e6661002179b052d8262c14961f2b060d8312c16725e9985069840464494e999c5087cf43cc616d92dc451a66159216dd062e82974ba320aa8b94cdf2643da55299843d82e9c3fce2972be4cc277413a61793042992922e93316db04ed8262c3f16179b065594422d1337f1906ea9c266159209d306f2821a44fd17f1984e987b1c2f8e0dbb0f3d82f9c3f4e08730b4e87b72b633179b052d8262c149608cb0f958312cac317d199c8a836daba332a5304e95b46615920a07042382aa42e2a0a3105025e4662c8e0b4705c285d1292330b39308c8b16aa23308530f3e5846610020b391d8c90522bc33080106e287c0c2d421708ab0ccf66485116619852e858c479320889060085b745ad217a70ba0829ec18420afb0fd85b066d0420ac8a60cc2b2460b64968aa0cc200462fe3495110687f62b0330899064c824e2903309d312558d72c4c3631510f6e5ffa613a60d070583836ec2f761ec704d385f9c1baa3151066e5afa610020cc904c08360412e20d710bbb87fdc3e0245e90f7982bcc2de67888a2f4d1ba43cc634410f9187cf42f361f9b04c582e2c3e56172b0675953a43fb279a90f3082ce28dd316db0f6d8276c13160b8b0fc5823ac2f361fdb0655878ec3e7a54e9327489beaa9d30c150f62593a63dee71690b7b96da43cc2098932b48783cf6d2087b0b238231c1b0a0b390b6c8236415ee09150fe25eda66c3e09d2adb4c274c131275c10464821cc13f60bfb06dd821ec100e0ba722b48783ccad30c130ba9515a615921f1d2cb4c3374d2d3085d24b4c5fc4155171698bc29d9a2a2d351a9216482c4c168609bb0f69836ec2dcd76698ba98584c10da0a0f04c496f2413a63d013ae0821ec10e60a0705648f2645822085d0b4e82aa2a8d348691e208258c11660d7d290482cea90d316db04ed8262c3f163c4b0f1d85d4abf53165936d48204c9d52164504c582dac16560b3b05c58a9042c766709045587b6c651634410fec5b6a678820b650f6d8dd0c108a08fd05225e6a6b042231eacd4c2b24b29209d2a4d4d4c24dd1171a984529eaa2a35309dd2164859ec75fe1e7b06298d3929d530d6b0b6d8e5142c8966a98554822242e817aa9b4148783cca520b192e14821ec3f760bfb051385c2c8e5277290f9e85e6c10b6098b0fc5828ec3e761ea50b5285bdc3dee08d3066985f8c3d262a40a794c5dd42e8177298f5285bdc2cb22f8aa394d98a4141e4b290f309ae2296534329108f8c6a44d0e2268a194c2bd4179a4bc9059b8d7ec46e6512113d2594a61632170b2e14821ec3f760bfb05139d8a4fc5216a50f7b5f8a613b209931f8f89dc411a57629ad148283ccc5342c9046485fc491115a29b5c48798497922893059c8240c2e065248be14da9243da55c2985648274c140e0ba70ff38b0442dba1f1d044e9a522d0534ac9058c85c2c8b921e6123e49ef249792476114498374c16723e0d1e0a51f26d7927bc9850796f267c1642c8b5e4c847c97930c01056482f34166e1fe106f088dcc2e821fbb1098821ec45a20aa8a2e4cc27c3d4a16f706098334c1476163b04c582e2c2f360b6b0bad87cf48e220a44ab64c7c342e1a0d7505ba879f43d6a1740a564c25f416327cc90b8599d228593774906005f32619fa09350fbe8283cd1926b490f3085ce41556170b18da5a32615920c270513836ec10f6080705d38b044de9316dd054e88fa2ee9317e1060885d02ce931fe328a48334af6930c670f739b922d69309dd0f1a88ed43cfa634985648274c10ce0c6706dd821ec134e0a070ff38b0442dba5949854e8f8e2d293331105545252618b20c23057e545265ee22718b0a4c288c14f141498f6c85e02fc930be12f24c20442e816e4984ee9a92471fe1ed30b8687c34130608030f3e5a926604a09dca524c79f43c260872a924c881c14196249860082b24eb822f8d05548201c140e0dbb043d827ec198e1ec704d387eec11921e890ba087fc4df12165512185be261baa478904e982f943ee62384a3c4c274c13ca7500adc4cc5c413b56b89902083002971308010bea87f543d3e0ddf051f85b7c3fea2207060d8586c3c36098b0fc58212c1676))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdbb053d8365c1b0e0987274c88b141572179b0f4b8262c12f21f2b0bcc85ce28dab08cb066582b2c13161f8b052585e6c19560bdb138a5f356116273553eaa85d549eaa1e972c6a8262c3e565f54ac6ac5e6c9d320d973f8a878c43ca22973141c821c2beab17390bcc926929eab0a2333ca82ce42e721f9906dc8a92c94aa09d9108d5cd564aaa0c8506cb90d56458a4e98beaac274ca72a1e97051199e54167217390fcc836e42f2e4a550b6d8262c2f360b3b14d587cf411660d9704ec833ccfe2a08570439824542dca689912f9529563ffe1e633a1c881a43e7a179b0fcd8216c18b6098b05c587e2c1096162b0f7585cac19d61f3b04b587f6411661e85060a82bcc14aa54e90bc483062cf2b1f2b06558262c3f16179b04ed9d0e43e7953958f2899a54ac2a35910bcc82a742e721edd0f958369c2f4e1fa704c585eec14f61e7b0bcd82e1c15f617c7274c82de410e20dd50bfc8365acd2b0c010f72827944e222e51043d97852e52b0c0104b18b9142db629e104c58345c2f361719274c8365c190a7f151a008a5cc134e2c1b06dd8204417c226a0bf8ac30043fce2ceb043d8204417c22728b38ac30049b321e97220a8258c5c8a09db14f087e2c1a2e2555065585c642e7217990b2c85e5c19ca1e510f529585468020be70ff3836ec10f61f7b2f0ac7eec10e20a7104d097922ac2b3591054e87b74134e0da70bd387e9c1b7617bb053d879ec2d0e0b87057d85f1c3cf20871382883752882b082306be85df42e721f2b065582aac13161f8b042582cec13b6093b04598798ccfcb0af30ba951f9615ea40e506ee936643d2e44e50fd69fb9416fa177d0b9c87cac195616ab04c587e2c14961feb0bcd82cec13b6091b0f318203454b60a74bf72c258c5c8a09db370087e2c1a2e2555065585c642e7216590f2885e5c3d4a2a711a0082f9c3fce0dbb043d87dec3f765679053851396e1ca096311348276c19fa3e68b872c2df42efa3829070650396964a1e9729b287eb49ecb211f3bb2d1d941c060903142851d963cc6220704ed828343f16170310b854d968d4a4ba52bd28798c440e16db0f6d8276c1bb60bdb04c582e2c3f16084b0525859ac2dd6179b059d85b2c1a560b6b0bf5832ac1bd60acb274c82ce42e726e0106cb85c0c13b21759068b89554101a0a0d18a58215c2e3209150b5297e9419e608b31094878546bc20a55051687e243de15fa59005920649f4b087b0fdd959e2af4b0903059c832ac3f1609db2c528258a974b1f3d0bcd8262c11961f2b0b6d9b8042e720963068b895542f321fc30b8c8b15c2eaa49a58f2885de41b0e0b8706dd85eec100e0be706d39da963dba56a5acd485b72cd4b3e0b2b3c51a962daa1ed504ea8d0043fce087b0fdd95c9412c61e632c5287cf42f36098b04659d704dc025679068b5629612061f23050182ce43e560aab04c58212c1676093b04599dc9614e61752ab92c2f6c14960acb37008345cd64b56791ae552c962d726bc52a1282d543daa34010bf38205c2f760a7b0fc38261c19725a250b6d8276c17b6098b0fc58292c2f360cab056593a6416726e0106cb823641a2e7a258f1887fe2b44b09630f319d0e414461723103487cf41b2e179b04028262c11b236a8aa12d1714e04a442584b18798ce8720a2304f98c432e04b1fff0b6d8276c13161f8b0b8d8366c2f360cab0f9e82ce42e0609030f2683672d78b1fad32e285b6c13b6098b0fc585e6c1956161b0f9e82ce42e060a0cb2e2dd0e4423d45c5af6c9f314a38a0a57041b878dcea8951c5b5bc91ce4ed8a45b904b18798c144646c4bb62c358c19be17ff26c251b16e60a49853a1c836942cae1f4f04cf82d7c11be7378be62c2004159209d30fff82074183a161d0f6b8343c14be1e7f067f916e412c61e633a1c87f0c144620690f9e8b0542f361f9b04c582e2c3e560c1b0b9582ce497721fd90f50820343c6a1f5d137082632ea8b0801066487ffc9b0a0a810b14858dc1c02170104e485f24f70a09630f319d0e4144620690f9e85e6c3f36085b062d8262c17161f8b04258232c2c561f2b0f758306c2e560ceb040d87cec12d66e01059c85ce411661fd90fcc836e415460af306f987a1414aa1ec5060c85e2414ea0a0cbdc2c5b6c3db609db04c582e2c3f16179b0bf5832ac2c3652390f9e536163ffe6b79239c9c61413fe1e5f22dc9d0e4930b5a850f9e5c616fd0a09370f9785cfce6f17e85a2dc98a1415aa5a850f9e9d0e42cae1f4f04cf90ee2b50b08010bcd8296c91727998a942c7cd4101962858400916e412c61e630fe18288c2e4673052f02827a42e324dd9301c85e6c3f36085b052d8262c17161f8b052587cac3dd61f1b066d82c6c18960b390b9c82234c7b17305840087ffc3cbe743910348b0543e7a179b0fcd9e66413160b8b0f9582fac1836172b059c85ce4977208592b9c87f62bc0b0801060082b249ff217110f8882244192216573a1c881a4582a1f3d05cb85e6c3f36098b05c587cac1836172b059c92ee411b20c570fec824543d420905040685e1c3c6a5ff986dd8789c17194ff9840082b24edf273790fa79d0e440d22c150f9e8293c2f361f9b042d8262c17161f8b046587cac2e561f3b059c85ce4977208b305dc8353c3fb20cf3048a822843d62237327bc822daedf3080105648267ce8722069160a87cf42cde179b0fcd8216c13160b8b0fc58232c3e56172b0f9d82ce42e724bb9045982ee4123e1fd906798245411421eb111b982edc9ef31e3106429a2642f3a098905549ffa43dd16b79860085dc415917379858c91ce487720b630bb18238c1a660a3d041991ee4183e4fb9059c85ce410b27e790b5282a7c97723b490ba95f9e68cf2627904bb939e67c16309f2b3cc30041bc267b8a33cc2004180216db04c587a2c2f021e211e9f589e6100209630f3182ee4d0f217810f4585e2c13161f8b046585f2ce6a168798400822843d6208cb04c58346c2e3608db044694e629f730aab0425824ec896167b98ff085d028f731f9904b285ce4f612) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4b04a58232c2db617cb0f9d8296c7b322e39136288984684e33c7052785c8c46e662ed05a885cc413620aa90b5485e44a5db416d1d7458bb6180a095504825f3b61a4a1725062b87e5ca53209dd063387b9c71fe6a4906298ff143da570ed8bdd82c9aa1db08012236951b4dd5a0bb106d8969b415a208d1255689b14bada08a3152d87cf4582a09db0bc087e2c19563b18aeb6c20043cc633c704ed85e043f1609c117345e5b62f0e1f8706dd85eec134e0c070bf39da9282db1e6304b187c8c6d896e6d86648798c12c609b90bdc82ee45de60a54ad36c2cec2e761f3b04c582e2c3f16092b0f9585cac2f16085b136293b32a8db08cb359a91b5288db77ad171c82cec3e760cbb04c587e2c149608cb0bc587f2c176261ad06d85deb68daa0bb106d89aeb44d8a4d992c1c5aeb610b60a5b0fc58292c2f960c4b30d65f6b685120b3904ec8b0529b5b0801059c82284e1a165ad859d87cec13161f8b0f9585e2c10b626c53b04586b610020cc904c887a446e296ead86d893ab6199223410fa892ab44d8a2bc52d56c8da45a820928a556c20041992085b052d87e2c149617cb0625824a45a821780aa56c2ec41b6209910f488c252b15b087b3456c2b24140e0ba737a487b72c15b0a273da4502b657b20ba6bf96d8d24bb9a6d2d043d8289cd459572d84dd87eec2cf66a0106dd821ec3cf616e70ff38299ce531432d84e98322c3e160872b696c7eec5ad2087b050387f9cb3522c10bc96d98b4105a5e2d04ee524b612ca1f850b1185ce45186175abf16c5a94a2415e2d8b3a85e74121a1ead065a94462cc5b08b50b3a82432f45b1ea5360c568b6116a224ab516c300413ba1f0d0b86832d4156a4f290f3e570b62f3a1eccb616c2ec41b62096304529a0b4af99442da16487eec10f65dccb416c332451120ad132e6824a411ca0a73051187aa4d99a73cd059c55f3619920b390b9c82be4177217d10b6485e42e79b0a550b9c87f643e8a0a450bac57736140e0ba70ff395a94582155cd9e4d95a22cb9b0943128a8306c440e098b05518abcae39b7e49060054736134e0ba706dd821ec100e454cb766c281c92994ecdb56685ce2ed9b0bf90b7c8e28418b21f38bd66c296482915acd85088c27ad59b080105d890a24ec12541904e0837742eb15ccdac0c82002d99b0d250b9287f64e19954cdab3c9933613761fbb06dd821ec134e0a07234c5c3362eb20d38a866c241c8a9960cd86c99a222819b08010f4585e6cbc996f4d8b1587bac7a95774d8fbd833ec1b76087b040393062b69b0ced046e8269c174e17a731a6c36ec10f60a7b04dd82fec15f6329abaa6c36ec10f609bb34a65153619da4c18bca6cfba43ef5594d843d9a53617f66b88a4a6c2e9c8d31714d8bce826b2a29b0ac904e98219418ca0dd4af26c7cf410ea1780a726c32842f01764da1268f6641b9617cb04c587e2c183616db042d94142a49b170b227293d92849b768d06d85f136b2a208231a135b1361836161b11038262c3f16179b059d8276c54b5684d840083834141a0b351c1c5813689ca77653ccc87cf2bf1b530931245be362f6a1f3ca7c6c200419921fff054085a043d0216110f08824441a220b110b1485c5c192e0a5706ab87b5c17ae08370f1b838042e0209c90be485c149919718d8f2890a32a31b08eb06758262c171616db0fcd85cec74b5768d84658332c15962e4504c587e2c1496179b0b0d82f6c49cd628d8fbd90a363c620870be46c37741afa67e504d153236f06a1e6139ba82c64ae1a1fad0b85822948ec24b0d108f9ec3418e60d9727868ddac1a2d4f0d8f7085bb43ead570d8b859b1d4ca1a309ebd86c5b64194627f50f3152c36a7aa4761237a8a6cc3d2e098b0442821ac2f360d971c50827e2ca1b1fff0f1283354cdea1f3d0bcd87e6c10b6098b05c587e2c2c9608cb0f7587a6c2db60a3b06358206c3e360b9b066d830ec3e7609630f3187f0c423e5ff5045982bcca01a700d068b85b843d4a179732b4859b2e01b3deb3f7a540363dc2086d068b8c01c19ad5ff586e991bd41ae60a730f4b85d4ce7ea1ee104368345c420e0cd6b9fac7ffcf3ea09e10b52826c410ae1e95063a82e742c9a09a3066c85be2f3eb16e10636821241a2e36eb05c9829543fca0d96bf7ac274c1166206906798365c70360872b37ac300cd5e946f58fb29852414463612b57ac274c171216a50f528215c2f2e09d904c99fdd43dc20d171ef597dd413161ecb04758356c16765b750639821cc18ba2bc6bfbacda7c3ead5f758f9582d6c2db60a3b19458258c2ea61f991a4b56dd611660c150f9197862e6eb0ddd04be9d6d41a2e1ee10fab82c642dda52751722826c418aa0b950fca8258c3db609db05c587e2c16d60cab0f1d9b1d4613e16a50f528215c2f2e165904098311465160cc50ba9549d62efa0d7d041185c2c98ea6c758b6a9608298eb08a5184f85a943d4a57b5042b85e5ca8d208b3059d8262c11961f2b06b5826c465160b95066283112af6b16a50f528215c2f2e1e930ba9858ec3c760b8b0fc582dac199609b105ca87dc4128975b5845885c64896a1fad0b85822946cee2d8906cb832149d6a1fc316758d0041ada364ea75ac258c2db61edb04ed8262c17161f8b0ff585c6c2f56161b0f1d97cd4114a367706698f8bc45121fe31b758365a896b4a35379a8258c3db60b8b0bd597cd44aaa73353f9acd72c68015f35862c831e2de6b090b0bca8b8e4e66a0b3b12aa8262c17560a78b59ac262c16762e38b99ac27747d02087b05138319c3cfa170b04b187b6c13b60b8b0fc58796c3c961e3b24d487894ac6a0af50f5285e5c4e5e1659040982fd415f956358fab82784476a08b5066b831b440114a35861187a5c4aaa1e51053887dec15f60dbb053d82f9c2f4e3401170c87b72f06b08a50b8591f943eae46d514f08345c2e325bd527ea87eb4ce294fd5a20a8258c13b61f8b0655878ec56515bd5b9aa9f75451260b3929eac847c12060b031ef95f7563f5a72950fe19f35411aa340105f38205cfe2a) (ReplayFast.packedGroup 6 0x1f4906f88a8ac1baa174114b183252b5870ac904e983274153a087305548225412923428ae61c20042f360a5b04c58292c3e560c4b1df85e30e100209350ff18334c1476093b04c58212c2f360aab0f0d99c0c16723225060659d0ebb321f8b04ed87cec5a120cd3051d824ec1316084b0bcd89712ba870801051d824ecf286098b042593c0c2f017943851d824ec1316084b0bcd82aacbd061f3ca0a1c597cf8857e438f9e8e2842db20c631ae487ae46515664385648274c15ba0c5d052e821cc155216513db09060a8487544326215f10ed886544311aa5b10e46aa4c4386258b324758954438f458312c13160a4b0b6d828ec14b608d306698f42c1afa2048bfc1c200410b20c5916c053e0e3f261624bbc1c20041992170b22588fd2414760d3b11d48262c14961e8b06e58272c41120c490f3696ff418fd55838638829c418a216512cc1c300452360ac8a4c1c5a1c2f0e53fca8c1c317417461ecca0c1ce8243c461f8caf41c376416716e838f6a8d004f29a0870ab41c59d413596683a79e82eea8d0717430b865ea0e2cea0cccad41da924d4596a838b8e87b74134e0ba706dd821ec13766082ae41d62b43f756c838fb482aa2990716511bc85d20e2e86090caa41dc7346b9564838600827742fce7f150bdd826641b321f873d125820ee39a40838513968b2fe0716cd0666833d42f454f038bcd82aac3c36670384008ec642e720b390f9e87f042e060c0ca981c7944164563038bf287f9468520d8906a75b40e3c621ff90438859542ca225f2a281c2b243dba2373200e5a40e2f5a1ecd0ff987a0c2f456103856487b744d5209a70bd3836ec14f60807057d831c414e21fd119445a80e1802540304ee5c80e10020a7904e0821e284071e510672879e2b8070a710638830c46055740385b688302a8071e9904cc83664149e084f0f289400c97fa0806a801c2b24e31a1f7b047d836ec2f76178705c3879e42caa1ee5173187fe2b7fb0cf104788b52297fb0dbb31465cff6df220cd2a9fec32e43ff163fd9a4a941f287fb7afd2ae65f7f63d160c4b04c58292c3e560a5b0b9c82ce42cb22c5aacfec241c46e61e7b060b8d002a3fb1fe5066c883346b697efd8b6d8276c13161f8b0bcd832ac538a317ea37edcaf4a8797afd8b6a8d0041192289b05f35cbf6159209d3050382e9c7682081d060e87d7299fb1e3111ba5d3f618021f0d0b8682ad45d3d78fd840083364127220ff056088e02a1fb0c012b648277281fb09dd11da82a0c19060ab53768836eccefb1f7b04d3829c43d1a1edcb5bec36ec134e20c0b9bec32d416ea0d0cb1bec31dcda5a6d1d268e968b410f61f270f53995f6105a239f3cbec300413ba23b505418320c156a36c305d6505f619920ba50bd287e9414be5a2d042f94ef43d6e309f0b5287a942c3e16ef06099b1f4132609d918ba85b12d8fb47bd203e941f43e5608ab04c582e2c2f360b6b0f9e859641889507d859c87b64e1a1407d8f458312c13160a4b0f9585b6c14b62be50b9c51ef6692a09610f4596d4413160d6b062254ef6116259bd37a694624195e098b042585e6c1bb65599063783214e37959bd8f2882a14837a0a70b8dec92acfe2a2972b0decfbcc837b3c9b1f385faf61a1a0cb5375ec79f419066d3cbb5ecca947b326f512a0c51af67b3277acbd5ec300411922a710f448d062e57b31f11630938749d5a3c0cbe5ec3004159209fb05fd836ec10f60807067d9e2f614e20c710b28831444c0170bd8638821842e8160bd866982f8c3fc64760af9ec2a741b52178ca79ec5eec2d4e6d3cab9ec2b242dba08e9175a5ecf610f60bfb359ec232418021e89220085d04100e0ab5061097fe2da7b179d2004534f62f360b3b152d554f6f87a3495390e87a2c1b16178b06258262c17161f8b052582d6c2db60a3b066d87cec14b62e3913628798c12c62a5b29769c8f6114a7c8d2e009dc942c457c3d8f21950f4125e175f05ff99772a87b170b0452951b489ba3d9905d8836c4a1da77dd0b6d8276c13161f8b0f45832acbbb977dd8f318258cb14a2c152eee87cac1556098b042585e6c11b6093b3e4687cf2bbbb08011d8093404ebbb09c1045085e02cbbb6f5d04ee8274c11860dc30be185ecc3ede170b0f2182294a8da44dd1ecc836c4a1da446d05a89ae74175e0c9f044285a94122a0a050bc387e1c108e0dbb0bdd821ec13f60c072890513761b9617cb0fe58262c3f160a4b0f9585b6c2f16085b065d9b572debb455d06e585f2c3f96098b0fc58292c3e5616db0bc58216c197608a50f219b574198632e4b6aecb8e43cc60963148a8f45462fd455d9ecc96674159209d30b858790c114a50ed2a3682ec41b620a9105a89ae7498ba081d060e858742e3e08dd0b528369c174e17bb043d8249c6d020ab506c65317618026d1d3696821ec1af60a2706338e17c19aa16d50f2a85a94f2da086f3bce85d049f3b397111cf5de763c4209752eb6834342e46274319045ae76fb5a5b190f95832ac1556098b0fc58212c11b609db049d8798c12c67c8d2c5287cf2b33b0c3d0b858790c114a37450b6d8276c17b6098b0fc58292c3d160b2b065582b2cac325418ad4ed3c7411860c370b47824bc2ebe1e3f05bf82ffc2e163745369685b6c17b642c904c58292ce43a4d1d06e582b2c2f063d9906d887d44114a23e4a78eda874cc3a3d99270e9ac728e3b0ba70ff38d00452e56b1d8664836c446821f51049492ab45a823eeb11b45b4763fce6e1ca68edfcb4da5a340105f387f9c1b76087b06138319cd459711d86868309c144e0dbb043d82f9cdc3b34012ee653876692a0c4b144a88982cc3b08cb18f88262c2f363eeab50ec5f2cc83a2c60b90ec5c2c6e8a441d0b6d508762db60bdb04c58292c1b960acb1ecc952b2c83b31091f755107613161e8b1a4a5607613761fbb06dd821ec134e0a071fa0500766e8216dcbff6c349c164e0dbb0bdd8269c2fce2972b3f6cc7c41b620cc911a087d44955a26c5163096ab2c7db0ac91a4a87d843d16178b06258262c3f16))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x460b860087e8468615a0bb7e19b4b4ab454a0bb205858442e2e0c97052b8355c3dae08370f1b919cae8171ed52f198d002c8170c0105649c02c2ee252f2b405cd6acba8676d2b805c3004159217110f88832443e5208a90f8b8595c13ae0a37069b9ba0ccde60d05064282a14172e099738299764c5c721fa3212199d0c8b725d43066985db42f3a7fed0b6e833342d9a09a70fba85c8c1b760c630bb3829cc5c3e17a2b379c21c43ef60afb06dd829ec17ce17a716e354bce2e0a64f2b179c7a2c1896098b0525828ec14b60cd310f58e4a2c9e70ac904e9979cc103a0c1d0b0e820bc3fbe177f055987acc92e60add27b9c269c1b4e0dbb0bdd826ec1a4e1767049382d9cc6e656792a5958dce13ba1fa3064282a14cae60d8d0bc685ff416456573860087e8c18a217b13f8185d0292e71ed530b9952cc82e56173bf39905ce2eda08dcbf39d5f8c134d5e73ae39836943e9e099f05af8237c8ce76a732b3c85db4da596a73b13987b5419aa176d38c9589cee9265e331a008b71ab8e75a53048582d5411aa16d50f6a85a2c11160a8b27d987984c0e609f720a1581cebc6632013e2182a3c1b1e3400a7d9c274cdca64db30bbb827dc3fee0a8f06c7821cc17ce1fe731d9c36ec10f61f7b0fdd959e4b8054db38600918ccafa650b304679090c91660c5f2fe18234c19a65f1305f187bbc2eda5ab30fbd833ec1b76087b04dd82fec7d855ab38638893cc3c6209bb0537836ecbb2609fb0459823243d2609890f0f552ce134e17a706dd829ec13760afb1279522ce2e3a179d2da6542ce13ba5b33053e9700c3ef60cfb06dd821ec1376080705fd85db4a8015b3384ee8274cbc663401043e8270c1b860bc3045e9700c3ef608fb067d836ec2f76087b04038349c104e092722a69834c131a357505da578ce17ce0c1706dd879ec3ef609072bd1518ce18020ac904ee8274c106a0c35051a82e7c127e1f3f055e821cc17ce17e7060b836ec2f761e7b0f138359c164e090737e982a742eba0aa90b1883332dfa71fa306c694c0c131957d3a12194d4c18020ac904ee8274c3fc256d32b3c87a6417320d2f045785af461d2087305f38305c1b761e7b0fb38241c2eda41d30b8e9cd4c6ac141d38f898373c2e8a5fc30f279db4ebe260cd2ab69c277413a609bb05dd87eec1b7617bb043d87f1c3c4e09a7059385a9c140e1fe723a9821cc13860dc305e1822f4c1a6098d27a9833b4176960d3856482a742eba0aa90b1885b329ea70ac9046e85e3414ba3288a3a9c277413a60ae30b7185db4fca573538bf88e302a6a708cf056f959e413760bbb063d836ec2f760a7b04d385a9c114e176d1a60820b418be5fc3046982a4cfca7179d0b24836b2dca71fcf0b2f85f7c64021fe7043d87eecd6495a53b62987f3c2cbe17df06bf823fc2eda6d2d30299568ad8a76c930bb69914c13ee7052b229c300413ba579324295614e149608a315625214e80a6705391aa9414e2e164242b029c3354e32540538bbb9624aff271ea31130886dcd09a210d171c55e4e186a0a35049f87cfc95255b93859c85ce45d4216d93fc196d44109e42030f275764e16761f3b04c587e2c3e560c1b042d99c0c5fe1599386429b40ad327581d05645264eacf25400b8c9c2b24da5a59fd1538959e42ca26619055453a4e16721739175085b64ff05469385069a134df195a9385388b864c2054a93a64182b24b3fa7fed0554858c414ba0cccb649c5c2c84864b12ba49c269c2f4e0dbb053d82becab0558938400833243ce2097106b882dc4151e0d8f3d5457c4ee93208130bf18a1ac5556344b06318262c2e720b5b11b552c4ea7c609f7046782e7c2eda6a130b8e87b74134e0ba70bd387e9c1b76087b053d879ec13760bfb057d85f1cacf25a1328a6829c43d4a16a50f2887bbc3c3e7c6305575684e19aa6b88b509c317ccfc66fe3064282a1414de0aaf2fe185e746c7208d3066985b7417c609a705d3822cc1b76087b0f49826ec17f61e1f2b3c9ec02dfc7514d2df187b1cafc737012b3c59f8e3d4a1eef2fe18cdd2b7c7514d0f638371cc69a0bc6a9f1c277413a640e30fde821f413860bc3054785db4b5c6087f3d7183354bf8668ad0bce8334c10f616dd060987eec17f609a7040f959e41b760bf123845eb8eb90655a2ad71c5c743dba09a706d382e9c2f4e0dbb0bdd821ec14f609bb04038249c15f6567904c685e348a9a0db50b2883354b3060c70a071c300413ba4da3067685c743dba09a706d382e9c2f4e0dbb0bdd821ec14f609bb040385e1c2e8e0d4704938329c16ce0afb2dd199e8c3d32099906cc82e642eee08af2e31825543eaa0cd5064282a14149e084f33a19750c11a60cd305498278c104a174506a78793cf8c7318b25dc5718eaf460b4936818293cce865d43046982a4c2fe20ac9055482a242c620a25113f830241a9e0c730f2789e2c5c2557a39f9482b22cf47567922a68335449555ba3860082774106a0a350b1a82af4131a0d8d0456879445ae14da3b59185db4a34555a3ab3c9968e15923d172e018af1c153a1f7b052e8f342a34768ad043d87eec168e1f270f5399a8c2eee1ff7279159a8ed54609df2d1197f0c56316aa3860082b2413ba77232ea18234c19a60a9304f19bc8c18264f230f4c82e64115e1e4f041685e7446e61ea506d685d1415127b6105545bc8e1b9e4f23ab3c8c47aee4778c333a18373c14fe096f2b3c986f2d6471f55066a83214150a176d3456821ec3f760bfb044382d1c3d4e642320119750c11a60cd305498278cb4464e2306098373c14fe56793d5e5388e180209dd291187a64173217450f275688e180209dd061a858d47b09522384ee8274cacf27abd0f71832f4143e1ff12a11c7d642e8964238400833243ce2097106b882dc42eee1ff706c79c6a2804778c333a1825babf8778c32ea15bf0e18020ac904ee8274c2e925c0312558d72c3ef608fb057d836ec2f760a7b04dd825ec100e0ac704338249c2c2e0bc72d6182b74cc860c5d052e879f410e60aa906f2859441292) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25f2bd5dc7954a8b55abb8fd187de4a57609a53a2d54aee48f63c9b06849ccec12121785205d92cec3f360c5b05c58212c19d6096b0f42826241a9e1fe5188c502ee159209d304278826c1baa399b1b3a85d1412f20aa90bb98f7a446694b3b8b859f4eae6770ac91c958e82c2ed20c70be9dc793cea760d4f156c9096aea7708010ff283364434a2ea504c58592c3e5616db19458216418b209e11c508248418c61eb9180c558ee100209550faa83354190a0a8505278213c84b6435b23ed826545c720b3b0b9d87cec1176363904c582e2c3f16084b0f95835ac18d6178b0f358216c1b565e5b066c8ca2c10b220073b6651f6e1002735b0fcc8259481b65599356d9e76c1316164b0f9582eac65161739056c85b64f5b609e0bcedc20043d16166b18a596b6c16d6176b05c587e2c11561fab194585ce415b216d90bc09eb6ee0561f3cad6dc7dc410896adb8ff28336465161f2b06558262c3f16086b0f5d8226cc1b61ea30631883fc3df20c231774831343e7a0d9305f95836e3ffe17cca06dc5e6c18b60a5b04c58212c14961f2b06b5825ac1896328b0b9c83364bcb5735b8f27893947f6a6d1ca1adc5b6c3db609db04c582e2c3f161e8b0b3585e6c16d60cab1ce29796c3fca0cd91945821643f323664af2dc20041a9e314b292d83224e4b61f9904b28ca2c108a0ad92f445c96e724a1e4ea92dc232453321fc4a12dc7e8cdd9a087b05138799ce8b7174333b05516e3c621ff916ba831c2f0b733d906ea878c499fa0ba3384c8f46c18e1405b86649ee6c18520a290ffb8323c131e08a50b829624af7370c0104ee9b46ce3360835061a87b7c15920a1106868309c144e0dbb043d8201c17ce0ba7160885b742f523138b8cdd39e43c4a0cd5214d9cc6c7d02087b0fdd8289c18025a93298d9840af5371edd0b6e87c7443b14a9b859c85ce43db209d92da850a6e2f3e16bf045f85c2c623e1e612c4d5526e2d4a0d1f066c918ac1671589b8b8282004848616a50f528347cb9960deebf8dc5e2c76c262f2b78dc214cae594f1b8f3783214bdd5571b8b6d8276c13161f8b0bcd832ac73894b1ba6cc916e2e63764cd38e654c6e153a1e8d06288f9c4e17a0d0cb68dc2d8c2ec61f630b9f826fcb59a1e25066a85c14e4361e611ef585a9452aa170b05a9823bc2c762c1b05c587b742d361e1d250d9142c18fd4a1b8fb8878b2e43708010b8582d4c1476093b04c58212c3d160aab0f5285a94183e776b054f5606e7c1671ccb40dc7ffc15ea4eeb06b182d8c2ec61637049b8263c171e1f2f066f85cfc19fe17ff04ff85c64ead60d0505428ea942f5e49eb040085c2c114a0b53051d824ec1316084b0f4582aac418949eb91aa87a2c13160a3b0b8582d4afdd754cd24d457baeda5a61bcb775c7944b5254eeb8fff985ac11860cc30f6187f5c186e0c8f0b47824bc2ebe1e3f05bf82ffc17ba0c3d0b7f85c642e0a576b195285dbcb41634010ff3821ec3f7656791675503ae10021ea50b5287fbc113e776ba66585ce2aed7170b1f8c85b6c3db609db04c582e2c3f161e8b0bd5832ac46aa796b06d782a14ead75a0b3a05959e42e926d2cbcb5d25ac5fe216951e52525ae10b2720306ca85ce2c2d71fff328587bfc1bfe0bd70beb87c3c111e0a2f0f2f8257c187e167f0f3f85c14c5560c85054282dbc135e446b042a8b8e43e763a972ec9511ae114a79ab11aa85d843d160d8b0bc58312c4442098b05c587e2c149609cd06fa87cac1756165b0b6d85d2c18d61f3b052d9f90c18460c5924a48318c651616a3047c822cc3ce60878bcd5cd8e4848667432ea18334c11a6684b059c85ce45d420b033fc153aae10020cc91379892e41166166906e8833e419420c6330668db12c5575f4b0b859eb2c1a32472b0b2a87ffcd15617ef0f929e2ae848658ab91aa950aad1571fff0b728339415ca09af2b9587c7c164a462b212188d549771572b85649132c13a5472b8fff9a0ac16aa08a5212188d54b8061f7b067d836ec10f609bb04bd8201c2e8e0bfb2a1585fbcf45a612b3e158236445160b38b095c7ffc3e3e462b1d80984642f325d433c8c8278c19a5462b8f9582aac1316084b049d8334c11a609930f498f12af8572401061885a242c4a0cad0b30550aed016642b85558d12c109617e310da5a0aea05608a53e215c0ae11822a00a815c7ffc114a42432e0187dec11f60cfb057d836ec2f76087b053d8201c2d0e0b8705fd82f1c1baa74cb2f6582dbc15725d9333a19750c19a608d334258ec0416722ea10bcc85b64ff0609af0f28879e2bd970ac90fff89dcc12da0aa90bdf97f0cdb157acb840087ffc3c4a42430f5285a942fde1f1f11aa9732e63163b012665deb34167174cb856482324a6126c82a265d700cbc661f7b0439836ec100e0d070554858c41912448aafa5c7ffc3cc2788b05b79842c114a6f8b0fff9764c5c720d192b3c826ec17760dbb0bdd87b1c3e8e724b24a587a942d4a17ef0f8f8c62c19b20b38a4a5d852c1ba9714b84ae82a243dd1614b8fff9090cce865d4306698234cbe26684b0bf78e7142e720ce52e6182164135d724b8fff85b54848667432ea18334c11a60a93342582ce411b20cd90f8f859242c49684b8f95832ac13161f8b0bcd8276c7a163a2b0f9e5be2e2fca16550f2a8355416aa5d93171c9562c3ffe56790fdd821ec4fc2424333a19750cdb170cd32f8982fc42fdd558b840082b243ffe1e510b28826bcacf21fbb043d8281c15520c69068a975843e3e0c73066c822cc167216a30f95832ac13161f8b05a58356c497209db06e88318c14020ca10611983347949448b85ae87ba2f1171e31068c82b24acf20de104dd82eec3f760dbb0bdd821ec3ef60b07064387e1c140e1e870438879442ca20cb905549b4642e2a0da30ffc878e41912550aba85d0cb41ba9550b84ae87ba2ca17171924855142e6d5609d2bc85c2b2419f60a071d655242e114a4a0ab885c21ec174e7402b085c2734d89a7f930bda82832dc171e230f3e5382e180209dd061a828d49525) (ReplayFast.packedGroup 6 0xd7105b8830a4f5515b97b68e821ec144e6d1720be85bbc2f3e1ee13ccc91dec89ca69e72acbc7cf4ecf608d2a2cbc7ccc121e0b1f05f79de441476093b04c58212c3d160aab31fe5ba5e3dd609eb04c587e2c3d16179b06558d25473896a9784a58232c3e560c1b05d8984042f217c9791729625c3d16098b0f958306c2e720a0d062c979eab12f0801220385e04195616ab0fc58292c1996091b18fa5bc5e2e3a4c1914c587b72ae2f7b171a4a913748d797b178f4585e2c1896342704c587e2c149616db0f9d8296ca5d96d178b859ddec8df97517ad4e954f2aa2f0cc305618323c2cee0a630b6d8276c17b6270d04c587e2c149608e106e58586c159623d707065985e76421ee1226e8f664c09a546d2236969b45c7162178b858bf6a842f6ecd043d87eec3df60bfb05438591c118e0a270f9387a9c18ce1e670b8293d9c3d6e0b3705db822dc10ee167720f385edcb3fa55e70f3082294180243e7055b83024105a5de6a1f3c5c2cfe36542aaef3c20842c9217410bd09c532abcf7e2d3d1685adc156e092530f35a79e12765d43042582aac6b5561e78b859e2aa83cf0af5216485c2c114a46e6a773c20b4da7a50fd064188e7a8dcf0c0104ee9fcb4b45a1fb704169e5f43cfa097d065a8343416ea17410fa09139c3fe20ab6a273c304c19a60a3b0b1d8262c17160c9b0bf585a6c3f9a17350fb8824b29ecf0bcd2ab39ed9c2eee1fcf2cb35ed9e86ce53672cb385f7ce6cf42c9045f54d9e3fee42c9050750d9e90f608a526b39b99c117d4d67acb38323cb12555678fa78267c2f3e42c937335659e9cce1e61243d9059c125e08a52f335059e114a77a72f33d414c69296e67a1d39d3f29ccf7867062a87a54172a1f951ecc91e441b9617cb04c587e2c3e5616db042d8fc642e720b3906698234c11fa0b030f9e5e19ec14e1e25066a879542d4a1ea53ed3824bc3c9e0d4f3efe85c2ccb4d77a7a9d385afaaf4f0c0104ee87e8c106a0c35055e836f4e9061edea9d3d0b24fe5a43a7ad16995f2fb4f0b490f24921eca54e6aa70b859169acb4f462b283e5169e18020ac92cfe9140c155209a706d3829741b7617bb06838249c3dd20d310b9885d0418423df12a4d879bad54f16bf2d1693e74121152a78600837c42fe21741041687884c94e1fef0b8598b82c94f170b34539229ca14e0d1eb453d429c1bdd48a7befe8c62ce1a150a784ba9c532c14f0c010564827743f467027041a830d4146a167d052082af41b7a1edf243d82434ffda59fd22818269c2e860dbb0bb39c89caa4f16492c9382aa41b523790ac93c2b2413a61fa3052e82334199a172305a885cc419d2166f0b1c85e8c3fe61625048f8336416722b25107f5c89e1a4a1725048f827bc15921fa305f88592415520a5d068a82334199a17310b1c93e0c2f457027860082774ad8e099905cc824bc18820bbd0f679ffb48a0609a706dd85dec2ece08a531e35cf1e19120d150fe258f1e2e16424324e385924e38e1fa30fe282454162a0d150f9885e8c2cea5c2ca4e3cca64e38f0d4f23159b31cb90e507d04279eb1c3c9e5e47052755b1ed18e16bf21648c27af58f0cd9059c87cac1956098b0fc587aac10d609eb0f9c947f2d98f0b3b0f9d8262c3f161f2b0bc5971eaf18f09650fcc9b21ad18f7f470bc587e2c3e762e3904529090afe8f309f21649e5b446e645033ff685c2c114a09a706d385e9c3f4e0dbb0bdd829ec3cf60d070b4382f9c16f609270b0b8311c2f8e47870b579d91c1a3e462b283e889541bde1e6f2f23c3394110a0bf112f95d91e18020ac9212385d042d1209a13e2382554e3f60d853123c2fc478b14247841083002f88f0c0104d085e84ef0e1e6f33a19fbf457aa16d90f9e85e6c10b6098b0fc582d6c14761f3b06698f984692e0c62bbc3c274c122a51831bf951e1e10020c01056485ae4b90e0cb9068f9261c104216490ba08788417421781042c85ce4c8560def05f88bc044eb149878fd1825543eaa168506008277413a608210ba09c7ec10720b310bd083614c5da518305f88368c10e60d510f3e8327483055c87a31592ee2d90f0a551d0a8d452e90f0b630bb18238c3c66093306998263c3e5e173f0bee828f417a6083304bb87c14114a6306bb83c28ec2c761e3b04c582e2c3f16175b06658276ca95a49fab183d741c3ea6441d051d5741ef1f66606b683c200417624a7b06d85541e10021f4b066585f2c3eb60adb04ed82ec41b62312130d68588c14c6353f04d185e04b2126c7ab303db7ec183e75fb36039bb34179a087b04df87eec17f6237322169b062d80f5ffb062a87a54172a47910fa95101e10021739059c9801c19961f8b0b0d97a62c00f080105d89d7741b615ffbabfd82aac1096093b0fa955fee10021739059c9cfec2f0208a121fd836c2e7f7080104e082ec487f70ccb0fc5878ec3ea56dfba3dc97becebf71e8b04c5828ec3ea545fb85c587e2c2eb609db24fdc588c12c571fb860085d046d02168905d087f12bdf7170b0fa9828ec2c761e3b049d8262c17161f8b04258372c11b6175b06658276c15563d993868936b45d420db106e68268c4fe578fb8b5287a94153e0c1f0fa9828ec1276098b042587a2c1556507ca7bdda924f259777ba1218d252aef77f2d31a49a9228ef71e8b06258262c14960c1b0b6d8296ca0a1637b86258cf1cf89a5852aebddbc6c75fd6d7b9ecc8372c2f961fcb04c587e2c149616db042d832ec74b5717ba69e8798aa2f70c49233d8292282f70c670f739f0a2bcf71f3d206685c0c5751767b850182c0cb7121e62a33dc200417620db10f608aba294f70dc127265c9ee1b9617cb04c587e2c3e565c7b842d92462d8f70cc9049485a445a8216b106e685f42f0f70dcd0b688c7c41b61487b860082774106a0c35068687b7aff770c0104ee822c4d036405b05a087a6413320d9905cc85ddc3e9e1fcf049787cbc10820c410b5e82ef43d9e08a50b8282e241422563b19ec8fa047bd6087b0f7d82d1c144e1e670f7396aec149e7abb3c2d859547936))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77cf0f9582aaceb9e098b042585e6c11b6093b1bd09f23288df09cd362698dec46aa749904b18798ce2f673af2c528262ccf5e080ca7d7c3354f57977afa5d79968aaf5f4baf188f59ebe3e561fb52da885ce2b75f1ee105e691bf2975f0cd5184f5cebe100209630f319c5ec16fa08a304c59d73c17d66bcf0b9c596be2d724b1b26cc910948b8969af916295662935f1ed51a00821b4dd5e35cb38e787b848df96eaf85e68d72ce39d76af845f85afcd8ea46af984f833543caa16a50f528347c1bde662f188f85edccb5a450304d3836ec17ce1e1733979f7f4959e507d054987a4c13260cab04599d73c3f16179d04118276cd0020c62b397c7ffc692a0ab10f4585e2c13161f8b06b587bac3d360a3b0be5859b4cad2217f1709554be19b21fe5374b978bc692a0cb105588362c66020b8b0459831ac62015e2fbefe9c9ec959e3d990f4991382cc5f422f20a798dec2f6e4f1b0f518798c2db651cf04ed508beb85e311f0bdb570bee57a46fd2b8b87d84692a5b610f458362c684e682f84c582e2c16b60a3b066d9c8f2805f09d31ef59d24cc206345b0b6e5df3e2e720b390f6c96d428f9f796b06d782a14ddd56bcf8fe087cd2979f75cf1a9f82df4413e080ca1e7c7a2c678e2c1504c58240c6d5175cf8f95832ac13161f8b0bcd8276c7e321f3ca4e7c21ecc15971cfab6787edaa39f098b0fc5821ac2f360cab3c7e924629d9f1ed53f9a5db3e1bba5fa8ab67c5b5468021fe7060b821ec3cf650cca567df7f4a0fa727b0f95832ac15563d9904c587e2c1096179b04f58276c127617530bf18204c11664dd9060a8318c925a0a54afa7c27742f3a16dd04d382e9c1b76087b0b9382a9c10ce0a2727735cd3eea9e6d4f1a0082f9cfa9f0dbb0613968b2da9f5c2926a7c21ec8105754f84ee859d4e23a6d1d268e827f410f61f270f538319c105a6ebca0a7c3734c6f63495237e5b93eb2ee090b05aa823542daa1ed51a0085a2c151630e905f385f9c3fce0c1706dd85eec10f61e7b0fbd827ec184e16670fb382c1c3e8e1fbb04839c43cf91e1f0505e69ee3c90f675c104ee87e8c2d7a0bbd3bb05ee3e180209dd0f3095e9c831e1e9904cc82e642eee1f4f0fe7824bc3e5e16bd04529090c931e0d4f04c487f12931f462b283e8793c83ee2974a0c7d4d9ced1e4e8f2164826fa9d1f73672b475da3e859216beab47d0b242f3e08a506009090c104217410f109e43c1bde642b38685f23ef5ee548f0bbb82cdc801e35caaa47c5c14891d648fbb7b82772891f0ac92f87822dcd0361ecf0508829c418e208c93f87c36a445355f0fbae09cc3cb61e670f043b9f43ace1f681b38e6822fc861d5b0f84bb9a06ce39a09beb987c59dcd03671cd0b5f50c3eacf27d0f8f5b90b242f6e08a52121962ac156e24013c87c3004159209a106d09891ae21f4c0f05b185d8c3c66093306998263c3e5e173f0bee82f4c16a60a3b04c587a2c1b967c0f04bb9a06ca3ee09bebe07c7c147b3234953b835303e19926ff70614828a42eee1ff706479e6a43cc2400f0f829a3dca6cd400f859b9a06ce39a0a0eb7fbdf7dc3f9e17df04bf9afdc10ee681b2a41822fad7ef1f052cfb822fceb821e61045295b5afbef61f70b99824bc3c7e69f7045887c14aa2e16bf2cfbd0b24eb8169f78b3b9a06c2d7e51f7b8e690ff2c3ef17052b7b507de1592171d1ab0829741c120aa8bb7bc7bf43e2556f7afbb9c3dcd5ee7af785db9a06caf4d6af7b27b822dcd0361ecf32418293c76ea08a5305e9cff41b9e0c090f27593deeb821e612164923dcd1ef08a52926523deacf217b6b87bc7d3c133e1eb7340d9520c2f3d5f77adbb87d3c133e75c10f3090b242f3e08a521ab56dde96ee08a5237e52dde3cc27d770f709d45c3d9e75c0bebbc300413ba0835061a9c4743dbe25a110138eddc926d5977860082774ff760b893a439085cf0ee4e3704cc836642eee1f4f0fe7824bc116e1f05253b9e5b4c7d94a77bcb6991dc57e271373b469d9348ef60a4f05a899b5cb36e62ecb23bc7b3cb53a543cbc3bc300413ba0835061a828d43fee099f0bef878fc176e1f053ff688dccda3a4503043d8269c1b4e0a2706dd85eec17ce092738db9b6dcad6e1edeb6dbdc4dced1a764d23bd82d44cdae0acd2cdbcf6642e462207326b5c6de3cc2487b12d08809c678e1fc30b9182634b35208ccab5bdc474b53a46b78f30950f2f56f4f37381b9b5ec1002787b06d88234415a24aad205b8262c2db61e63152d8228c2e760cbb0f9e82e2c14967c4d0ba587f2caa6d40b7840087a2c16960dcb2a9b53cde10020b0b062a8b8e4b2a2787b059d85cec1976098b05c58292c1196174b0fe5836c411a20ad12a9bdb1ec2f0165378fca834949fad7937842a83154b1ae7136a49bc803c7d1d7137862a8b8e416761f3b04c587e2c2f165fd6a71bc5c148aae1e6126ab920dc3d6e0b37043b9db5c2f6e6837042a8b8e4f3320b3b04c587cac18361739308083834141a0cfd2f3d5a0de114a604ca41bc2294a3ad7037846582b2c13160a4b05ed9c5eabfaf08cb060d9935a9faf080133f69d934ed1a64d7060d8286c2c36091b11038262c17161f8b052582cac2f360d2b04ed85aac12c671d706ee85df41a7208a10fec5c75e5a2a5b00a8ebc3324bdae0c2905149624abdaf78d72b6b822fcedaf64cd216455b5e2e164356b36bc20041b960bcb0be58262c17161f8b060d85b6c1036085b050691a4c3cc60e030650829d2c9af0e0d368382832f1af170b39ab5635e10020cc906e485e7cf3327c97354b8262c3d1644072c4b832ac2d561f8b05258332c12360bb106e083832e6af46fd21ab910b42f3d4357bccc91dec89ca5d432acb5355e166617332a8b910b42d7d4557984f8789419aa16a50f529315c19860ac3059985ccc191e0bdd0b3b8227c14c616db0f6d8276c17b6098b05c587e2c14961e8b06e5834ac19560acb37a85315e80ae1eb7059b821dc156e170b2121962acda3a17b7043d8289cc6f940578b8582004199245972dcb879c412e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ce146c0833dc9b324354c6c0c30042d7217910f5882d44ffda179d198c8de04bb9a09a7043d836ec3d4e176753808be03130323730bce83374134e1fa706dd879ec137617c77b408221419ee4d9933ca85ce43f320c090b7b7da061592f2814340b1a041baa171524b471a063dcac880c340c33dc9b32795f33ca82ce411b209d924c1824543dedf2818600826845f01d281add7821b481de1fb70600821346f027fed0bce8cc64134e0ba706dd821ec148e1747055385d9c18120ab706c2905bc2d6e42470ba09c7ec1342091553807220613ca2b60c440c22c4d0369c010f308229501021f4f05af95333010309dd6780821f4acf2086d04dd9fa2410fdcf01fb8085ddca999f701eb8087f3ca999d7018b85821b5360254ccd380c300413ba09d30fd1836842f426902cd80c300413ba1e9904cc8366417320dcf05a4b2804139a5c29043d9e5b446e6179d1f958231c134e0da70bd3836ec2f760a7b05c382becb3260a4f06048793da2020a8504278d8e49d2609650f95832ac13161f8b4f0074406b7269a010f95832ac109e098b0fc58d8e412ca9e0185a585e6c1ab609eb04ed85fc415920aa939e3858c4c6060d4f15b08295419b20c7327556680615921e510bf88cf839403b80121e78213c150a3f2b06d385eec170e6a030f2895c6c1af21fc304b167007b0020d2f04368373d48020cd51bc088dcc2f4e30752bd1690061592179d11b98a8fc7931b801bd8b983fbb00357af04ee8274c13860bc3043696b8c10fdb001859d87cecd98e098b0fc5821bc3e56178b042d8e712dfff09dd04e98358c19c60ae30b71878dc1b1e172f046f82cfc11fe0bff065e826f49efe0dbf2d7f917fc623e0d053a7f517fe180216d50f6a8590cd036086d053f82324f442774d04fd8217418e20a7106dd82a9c7ab2086105d656bfed9fe5e7f0b219a06c10da0a7f188f85b54b9ff2d3f35c45b3fe1a0a1ed53a7fc3354190a0a85067787ebc1286170b04529b6fc44c260ff91aa996ba81ff0dbb04dd8ba7abeff087b0f539b4f29eff0c010fd19b5fc19aa16d504d288a0410f61fbb05138799c2e861f0d0b86828845d3d6d7fae3f87b5494fe417f32bfc2b2413761fbb06dd821ec3ef60a0706389fc3c14e1417f94c19e4fc3ef55e7f8564827ec17f60dbb043d833ec18e20a71230585da47ab14a7f8464827ec17f60dbb043d826ecf2155c7fb4df82b4c80fe08c9283f87e8c8802080706dd8309c2cce707f8ba19d3f2a0ff09bb18b095cf280ff0ac90fd1827ec17f617fb06dd821ec14f6080705d38589c12ce16dd0f6e85d0c3e1a0a9d0f468f4c415516dbf86df82f341aee69932485821b414fe594d34565a6fe15921ee7122d821ec174e2980a0dfc27741376167b1d7f836ec3cf60c2705339a9243e1a170d065a8260c3cf972bf84fd85fec1b760a7b04338589cb5056cbf8fff8354cd87e733f055f96ebcc87e0a77043685efcee9a2d3f35c4827ec1b760807068399cfc3f6249df3d9f59cfe18020c3117c05ecfe15921fb10b289542c1551733fbea8859d4927e1e89269f826ec1b76683ea69fc30042e820ab506868309cf27f0dbb3884564fe5a7e513f35c4524fe1192413f289fc5fec116a583ea09fc2774119209fb0bfd836ec14f609bb0b9382a9c2c4e50fd041683434175a09fd1a79588fe18020ac904dd8201ccd516c3f8fff87eb4c87e1f6d055f590fe3ffe5baf340d829dab07f585106865a0fe184e1f67050b87dc418020ac904ee8274c3ffe7d513ae0859d415121e890b8683434116a0ab5065a85efc2e821e7d0fdd8320c10f657d10503879741552087305f885ea4cce217eea4efc2a243d123d58a8efc30043f762f80a0efc23d42e817edf840083324b4be1e7104b8835c418520a2906478263c12021f010f648283cd8ea5cdf0f709b37ab9bf4cdf366fd5ebc166d4cdf85e6951b4d8ea231f0b5287a943dee16f704369c37eed9e475f2faf827647b4a455eafafc7cf44f42179b04c582fac18365284a3afdb134a31a455f0f9e9d73c2f36173904c587e64129616db0f319cebc2f22080d052687ac28abf767b2d845e57e3e7a75cf0bcd8216c2e72098b0fc5824ac1ad616db0f9d8258cd8720a7306b98288c45561758ad2fc33241712539f05d285e943f4a0d5f0faf85e7cd8ea231f0b5287a942c3e16ef282f88d543dc21e8b04c59bd32a0bf7dfd254d9d2643e560aab04c58212c11d6518905e68798c973e75cf04099b1f2973f767b048185b12a73f669f05b185d8c137e6c7522cf88d543d16098b051d912c28b3f0801118f85a943d4a0a9f060f85d4c1476093b04c58212c3d160aab3bb55da7e2f963d992a8359a7eed5e531f066187b0c16660bdd061e8fc64eb9e16db0f6d8276c17b6098b05c587e2c14961e8b06e582cac1a5617ab056588d5481d60b390b9c9ac7c8e3e1677363a9ec7ced7a49a8a38fcf664c00d7b1f989091f3c2ced6b1f85e6859dc9d9e7192a98fc3324e9de0bed0ff682f243fa60a333c8f82f3410ee4ecf3bd75e47e916256cf31f79b87c10ee5c291f05900bc10f60bfb27d75b87e3dc26b0906b79a87cbf1a08853d0fc7abc9b3245c4b50fc20042d4a1ea5058f82fbc95367dfd0f95822ac195616ab3a4c8262c17161f8b05258258c3cc61feb046d8352c16d6175b06658246cd9de08a30b2c8204c9b324bcf06d887ac4172a17910f6082512c7df57af043b87b84613e16a50f5282c7c17de4a9b3efe87cac11560aab0b559d26413160b8b04258292c12c61e630f55821ac3fd608db0bad824ec12366cef06ee93664f91a4bcf0f9c833643fca16f8b677c588c2d7245c4ba77d26bc10da5baf2bd787edc81de2d3f35c482fec10f60ba71bc0503be2d4a1ea50b5b82adc9edf446f20b785fd43dea09f5366392a6c3e5608ab05558262c1716084b06ad8796c1276696f3ae78596410260afd0ba98208c5c25696f84c9827642ea61f030bf18c8ea82df466f11aa87a2c1b1622611a138cf1cf62e682ea337db31cfbfa749904b18798cb14a) (ReplayFast.packedGroup 6 0x99e1238e821ed73c30a270f3395e9b33c309dd36969b47410f60a270f9387a9c3cceaee10b5e82ef53dc2cee1045a859d43f467482cf70c7e8c2c92745ad770d0b24e69dcee18bce820b4ad05f6e1840087ffc17aa17d50fea8255c16ae17f7040782b3c1b3e0bdf041f858fc167e0b01064087f742c7a0b19547085b7cfa321ee104068306c1436161b048d8881c13160b8b0fc58292c16960dcb05958352c1a560b6b0665827ac13b616ab1ecc9b0b351c388e10fd6bae8311c380e10f8c8325c11ee0acf7db09b93c2dda1ecec070ebd842e2e0d575c6082f358f421f56d7b0f9d8417aa080f63d0a5d836ec31fe7161490b232ec37d1925c479d8618020ac90bb8aed856ac1fb6185e69885b76c30801044c83264153216990667834041102083d0f1eb8d8326c308a571b0cc5cc2d4a1ea52e668253c6316164eeeb0c229451265cccf6b0da06c176dad61dc6082f3492160d16fab0da06c166db5618bb69b93baac30c01056487fc417e23228e2b0c590cdc9e086d444087edbb2c316530bd6665862f360a5b04c58292c3e560c4b25dc6c5862e16be6150b0b0185dcc1a161850782f35e942086d0f076f9862d7e5f314f30c2f35e941ee61e83085e7c114a414f237e967f4da3a6d2d043d8591c118e1f270f53b91841a3e6cc74130837bc18120c010416a89842e8217a106d09c53344c30c010fc08900304c34a9b2a9792b3c3e560cab0f498264c13161f8b04599d73c11b609db190a7918618020ac9543083024104217f106c282aa41a2a71fad430c3004105a098938a68208483bdd06185e6bd2848162a06191f8a328380c31fff04f685b5c13ae0b0f0fe78597c1bbe17df0b3f825fc1afe1f7f047fb2e85b74208bee3d0c5bb5d74187a18b8c9606bf7431f05040c945ebb7430d6d4dd0c2c65d7435bc939a76ae861632734ee5d0c2bd4163283a1043b87c14179a176d7a50922c5178183a18458ab6851b42dda19a0087f9c9f4a6c74d6d0c7eb42c86681ac6d0c590c2e0a8880dad0c2e8c1c15d5a185648281d4b41e5a1b97e9b4734b430ba7397e8fd030b43dea168a082f341b7e0d5368d082324d2121fa306138599ce8b5d1a18fd1827ec2ff60dbb053d826ec2c4e0967383f77a862e0ad1413a8ba2a841b7dcea1860082774106a0c350fef824fce23a1eded350c2b2414321e1905547ea86f56e637b1a4a76a86cc2e477b329b7aa86be62170b0b2194d43154309d30fff8358c1b660bff06ff85c2c2c86c4c16650829fc10da2a67110b924dc4b41cca1a8e68d30319431ee12a1e7d286185a94a104a1ae30329438f2106d2827dc2e9e165f0baf8337c2e1616436050a42843c4a1ea50b5287bbd1c421e1ec850c5c742f3aaf21046e702863cc2bf214760826db7e43567904dda7c861b7609a71a606bc86134e754d05d363c87e7829e212b67a4c8412869d210f1283355b6421ee1188f87cdbb643dd21372766c8610020899064c82a64169e0bcf0f9b8229464e59321f290b0c83c6431e8b3b4f68c86114a5a5ee190c250cdc9e9d210f12b74862e167edece90d73fc17f6087b2e1473486128688813727834cc131e08a540607948610020899064c82a64169e0bcf0b1782cbda24208b10b218229464e6311ed890c5c756981d12184a18ec041156171d506082e2d90421f8f0bd589ecb3c431e617b10ab8862e3ace218bce8d5831c43446f20b77d8862e3ab4c15060820041286ac2106048229588428a210b4cb20843f1e164f0bf191ee314436e4f4210833243ffe0bed67a087f242c6616ef065782e743f320d9b1d948ec0358430d3d066182b0c166617330647859dc1b5e421d05317108616c6a7c0c210f9f059782cf410b77832bc2e16081339bc720861002089905bb82d3c179e0b2f0f9b8ec042e1608a50f95832adfe82098b0fc58372c199609eb04ed8f6641b626e6d05d879f07f7826e4ed3e0c238c183e47b90bd77ef061992cbc167a087e942dde47b9065772f062e167a1ec5e0c590cdc9df3c184ee8274c118609c305e182a3c3c5e0b5f06bf85ffc2c86171d64e0be7041162179d046e8269c174e0dbb043d8201c8a9a1e2540a07e70711821e770b6a87b545a7e7cbd2e7f7270615921e614760879dcacf209bb0fdd836ec10f61e2704d38281c2f1a08dd0b2888fa35d83650b0f3b73b06ca1609b6c760cec84a879f6c1860085d0449e609751dec833eb4d837d4f04dd71b06b53a46b72a9e7eb0613ba3b2105cb8de04ffda2c1104d38369c10f60dbb0bdd8319c2f0e09270bc6836342ffa1e7d06d182b34170662ecd660c283c1a3e170b20a7970bb69836d1d5460821ecc2060cd5378b71306c6f625a13d5b7e306ca160d76dc60c33243c521fd70b1b93e335183567923a887b73118309dd04e987ef413860bc32d71879db4183ec4120c4a3d030183170b29cf7fd062c5e083d2e66822ac1956170b22fd73d062e16c780c7a0c300413bac24106dd826ec1a0e0aa752a082f54106a0c35051a858d41aae1ff706678267c2fbe1e3f049f85cfc3e7edd410564859242fe223e904d677506e23a1edf4aa082edc3e0ad5410f128790cb75dd5419d1f82b232a831e5105428bf634a830ac948a09ae243caac141066e82e9c10f617f1055482a243dd20d3128ef74506dffe0d76c8a0d0b24acf21705472070506d2d20ac8c0a0c230c106e0a8f05af835fc2ffe1e772dd787afb1c83bf815520a5104118608370547878bc16be163f06bf85ffc3cee1ebf19f887dbb54830d630f1b8363c2e5e08df059f823fc17fefc41067770906159209a72cb47f1068592567906df8cfc41aedec418564827ec17f60dbb043d8201c174e5968ca20c3004159208210b2485fc41552085d066e8269c1b4e0dbb0bdd826ec154e16170ba085e84134209ad63408ad84165a2570dfc0c2b24d2d20c01056483374134e0dbb04dd8341c2fe20aa90b8a8afd4ce71c781840083324a8dad2810f38825c41ae209010f8087b24166e086d0f0785c75bb0289810f5285a942dee70df0f7b7760615ee)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fad184f87985dcc1cbb18452a2383176308a573b087eb5db6216a50f52ab6c4cd3e0d1f06f7837343cc29db1b663a0983db63e5b12fc66b6c63c4a16a55660636c62daa08a573b087eb4d8eae5b18f30ac5834b6317b70b82aa6c43daa08a55ab087eb4cd4a46aed4d8e46c468021fe7043d87eecacf24ecec8d8f06c56ac21fad3f75706c63c4ab5610fd695334fdbddeb18fd6962c410da94a0d758f2ac416a60a3b0f1d8e23413161f8b0470b8c834d631fad50b071ac6127a0d3d0b5fbaa842c865517061687eb52941cab18fd6bd284a161f2b185038371c3fcea6a13a8578ac6acf2774d525870ac6100e63b305037f2c769627cbd0fbd8f6049325ecb18f2885fc44fc1ccb18b8e85e7588a1f4b1de68a62c369630c010638829c418623158d258c300415920c710538858c418623958cc58c2775e862f7310b3aa9a84100e0c070503836ec2f76087b061385a9c3f761f270633834342e1a08b5065a820b5d021f7318f21b9cc43daa1f55399f79cc63ffe7d51599887a25e6621675269f826ec1b761f7b2e01b74c414edf3318fffb4cc366631675249f74cc76462414f053b78cc63cbad960d198c25741a2a1ee90fe285cc42c71dd318564827743ffe7d512c9f904fc2f7e0d0904c487a2415121f1f269f970bc13760bbb0fdd831ec1b7617bb043d829ec184e16a705038229c1a1a170d0554820b43ee2d561065a85aa42fde1e7d32d6b2b441826826106018320c7b3232c1065882584b6a21ead68e882054c5a209450f4e87a4c16ca5d08d918ff0c54ba209bb169f836ec3ef616fb67e87f0c7386209fb1b809f2f3386308c90ff882fc4cafe289b311f7d0c619aa0ad50b6a879542e0adbd104dd82eec3f760dbb0bdd821ec3ef616fb06138245c3fce1e430fffa80c43d4a17eed018c5e14b45a1fff0b5287c7d9fa20a7765688f665efa1cfd18538859451221f7d184e987ffc829e65ad2e17954bda3a20b6f054987a4d25a1dbd18fff82e242d4a1ea50f8f85fbc3c86a5d1053b9053ccb5acad12e17a09847b32349504b0b47443d164243316887a4c131608b30f7587a6c42fe166cd2e8c277565a2087b051387c9c3d4e0c673516bcb44105a797d0f3e832d44495d1d1a0a7996b4b85e4acf1a4a954bc3d16178b06258262c3f160a4b05d587bac16b616db051d826ac14b61753045c8204c2fc678c70f9e822cc2c461f23063172b461b964c890be57cb469a9eb2d1867d8281d05a192d18459831cc10e61e5d5ad060b46180278bd05646f34799a2432d566882b5549a1acd1cc68b134399a30be70ff3836ec10f60c270fdd8319cb505a4d184d2b1346837e60ad395f821ec140e5400cc68c275415aa60ad043d8281d4d41f0d1c868b9d441b3edf50c868c5d3c2f9ed3510b45a4d45cb420ad524e777d47cea20ac9065482c65aea2168b04d29c42cc159d7518b858790d9f21e751c6a8acd4415aa72fd043d87eec144e0c670f739b924d45a17830b85a494366a3935169a8c5c2d6aa1935185648274caef6081d0f6e8269c174e0dbb043d826ec10ce0a272d41635461216168b5aa8c790d24a1d55184ee8274c3ffe09c306e182f0c2f661fb3045e87af43dfee1511da08301c2f760b270b3a890e322a30dcd7d50785463f46ae510b6a82695fca3d5a134c9821ec144e1e67383f6b947aca2b6510b459ecf5ab41b651e8d09acf3aca30ac904dd82eec3f760dbb0bdd821ec13f61e2705938281c1192d2510554823a42ed216cce928d7cf41591925185648274d70a2081d060e828742e1e082f0fefb1144134e0ba77c28836ec10f609bb05538219c144e95e0e228c237413aa1f5cfc28ff244134db851dfc882f542e7a080f056787a7c1b3e0ddf051f834fda7c2734f0b8c85c141b6e08a57b706fe479f221f190fbb85d3c199e9ba0e7c8f0185cf220da506fb87d3c133e9ba0f3c8e1e44181e0b9f6af061e46114aeb9105c787cbc19be9ba0f5c8c2b2413a6cbe104328319414ca1665052b827dc17ee08cf0baf82ca42d6609b3058c85c15212209b761488300413baf291636085e742cea8e910613836ec137617870b9382a9c19ce5f4f041687b543d5a714d0f44826242e821e1f04a987fc41b061e830f7782014cb5a552f053763a461a1a170d055aa1a441b76172705538219de7c1869186c38269c11ba16dd0f4685a342daa1ed505bcbec43e523171d045a85e742cea08dd2056834338523dc910613bf2461b7609bb21647724613ba42c904dd82eec18f60dbb0bdd829ec134e0b270b5382b9c114e34c1041685e742cea1ead38a6823741312095306418cdc4191a090cc848c2844180209dd468887b5419aa0a853541bb445d622fb1106dd826ec2e4e0aa7043385d04d45a082d3cbe9cdf43cf9fb118b7d87c1c128e1f6779087ac4613ba0ab5062887c341a1afbe10b7e9adf410ce8311708887ec306233df1049387d342f760da70b6e7b446184e0dbb04dd97d3b1a23e6110b6a9aa0c3d4ad7e104eebb8443e1a0d0d7df085bf5e2220dbb0fbd85bec14e28911862882423e22309bb7b608314414e2e111847d82bec2f760a7b049385e9c171a0b4d0b6e7b84613ba0cb533be836ec137608670f3e903f4d459e611fff0bf0441b761f7b0b7d87c1c128e0c270fb38adb414e20c517908c2425c4220cb50f899508bc42309dd0f86bef84c91e241afe08c30041376172705538219c105ac4110ba082ad418a20a71067d821ec144e224ae208c277560226a2d540883434196ae811bcbe879f350230c0104308298472620c70d808c289c2c4e087b053d833ec2ff6460b04647ff86180208b56bf083434101240ff0fbd827ec1192a6c114c175f86184e0a2706dd821ec13760cfb12797ef8613ba1fa311da87c343cfa382b0ba172f8767c208f76af07cf86105ae5e0d9f0dade53741d3e1858c9b4b48591e3e186dd8789b47c30c010564b57843e220c916ef0c2c655bc27fed5af06b786680217e70bdd82c9d6bc3179d3d41757861632c5e0caf0dd3f5cbc309dd0b3a9faf38bc3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d1d0f30821ec150e08c70513ae784121a168b04d285e0cb3fa45033ff68269c1b7617673913bc52338530ac904e982074183ac450c614c7ffc2d2e0a2f0697822bd08529e4906b687b3b08530d537f247e0a63cc20c01056487ffd379217110f88832443e5217d70b45a40a61632471d3ff6821ec18ce38ff20bd8277413a687c953e4879f43c260cb505fe821cc171ae3e105f369f2613a6080b6de461f2613ba1e750f4182b33b7931ff30b6666f2613a61fff49e485a2c19161f0b04afadd8410e593c9c1e490b2416326b7d04dd60f263ffede4906178257c107ef9c9171c82cec3e76098b0fc587cac2f16085b4ea487c7c4d8a4918fce4e6724859217832ebd667263ffede49057abd2c485920a110bf0826ec17761fbb063d859ec14ee0dbb0bdd821ec14f61e7b48a88309c3c4e16a7050387f9c114e0a67056482775bc9246fd5464820b42cea82c90554b0b24196a1e7d7164826243ca60bacf164c7ffdbc92ccc8e164ef324121982c984ae82a241359bcc9856487ffdbc920d296a64b33263e3e6cc74130b55842fddd4c985648277413a6098905d6b8cc41b5217a90641821ccdc161f8cd464c22d42fe216750564827743ffede492164828442fc209bb05dd87eec18f60a7706dd85eec10f60a7b237ea4544184e0b07064387d1c140e1e47048682aa54d42a3490604859242fde0d8532d6a09843e3e73c70b41a8cc346931fff6f2485a943d4a1f1f4ed885fbb3a9342c972a487eec16aa08d50f6a821ede561d54986b6a5527a7c2f0d0f2a4c274c859251a904dd87eec75fe0dbb043d87e4c2dce1fe73428821cbe293552705646c5261712bfb0e8a4c20043d029e490fab6852610020d814f248283bfc939e4969a887b3bbc930bcf60306792615ea08010fff85c2c2c86c4490f8c8226419320a990b4c8225c152e0b770fbb82d3c2e9e0ccf05e785f3c185e162f0f1782cbc2e5e0d010440820f43c7a0b19662487cdc3e0a0bcd6f58b7583989308b10b82b51243f5a9360ea24db4b4acf2740b4d909968b88931fff6030af6241ac60b630bb1878cc1a661637049b8263c171e1f2f066f85cfc19fe17ff0bee828f417a6083304ffa1e241632a78904bb9a06c3f5adda1335285c159a41a7898f8282f355d6187898652829b47e9244b13bc1828ec3c760d3b37278262c3f160a4b0b8c87a2c199609cb04bb82f35f741bd898fffac624118617330feb830dc191e168f049785d7c3c7e0b7f05ff85bfc1632c98904589a06c3f5a66a50b82a8c83931316770f8282f358d61b189856487ffc1712c1094884afa242e52be0904476fa26159209d30fffa2a24103a0c1d0b0e87b5c1bae082f0fef879fc2efe0ab30f5982c6535129e09063b66a261162681b5544c7eb49ee608dcc544c2b243ffebe090f7f837fc17ae17d705178257c187e9e09053b9a06c1a321fad043685efc2e0a08a54444b82243daa09550faa9b2fcacf20bbb0fdd85eec10f60b070503bb42311131fff0b5287a943e3e4f6f0bf77822610020ac90fffab4242feac2b1715882eec3f7617bb043d82c1dd96209af4e8485f942caa0b550bf882aa418d217152eb08345416deb001063987c7c9d2608b3066c87cac3d263da504c5837143d9624b90f9085c233a130ac97684f442492d1ad09fcb887984acf20bbb0fdd85eec10f61f870f4387ffdd96209af065c996bc96360b5534d78798c16de17230f1882813a213163138a5644263ffe0a5f5f048797b82131fff068787c3d7c13bfb1058cbb8233c131f0566787b82788120da5052b8795c13ee0bf7046782e7c15be176d5104834143daa0cd54904821b418bef4a105e6826dc7e56171d5460abc832413cec10452bed8344139c09062f821b59d821f0505e6b3bc33813cc0904db87c153cc1cc09ca04959e413760dbb04d3b32c32813a4090b6aa4283481354b31f95710262e0a0c010564a60242ee2c5f0cc04c300415921e4104a0858442e221f110448832443e2e1657051b834dde7e2176d57f8821b51fe20ad6d7f8d942d9de20b16c7f8e5fc4162e171d6710beb032fe36e8363f8aefc410e1c7f185428265c114ab800ddf8c274c3ef60afb06dd829ec17ce17a73d4d7cfc613ba0bcd058b9942cdd061fad04369ffb48e3a0ad7043d85e742e3a3f2b0633833341b4e1f750bdd879f4124e09b506c6717c7d8e2baf14cf887fdc133ee2f0ccf8e07c43e9e0b5f70f882f343d6e650b0fd6bebc48161e1f18bb69b93de94240b0c0f8f8bc42eee0a8f4b78bdbc4166ea6b16778c22943dc2524cfb78c22c4ca161fad75b865bc6179a0b377ab087eb552e2faf1eed0ac48375e30c9706ab820dd7182ad6105e687eb4da5a0d172b3cb7684af5de2f1c678824fd99e20bb776b087eb410da09df0b8eb38849c15ccf185e6a818319e3c37149b887eb410daa06106008277516e2ab7175b887a6413320d9906978373c114a888105aa823543daa340105f385f9c182e0dbb0bdd879ec13f60d870fc38241c1812d5410f2787984879e74990f318258c2e461fc30402825e4149e69af04277adc7e942a970d5b8c7edc116e94a0c5b8c5b551102c0717a5087edb26e3650b5ab0a81843cedc37185e685db51ae20d2f045b9b93c10da888157108373b1ae3a9715cb8879dd5d8288c10bfa85b543daae1717cb8cb4fdf961b971b72785fd5c2e208a53a776a5c7a2e26e4f62b0821b5bb421fb6e8b8c21fc10daaec0f0b8c30b502e2bf210f3b605c6dc9e1ef504fa8f82cacf259fd0b8e9b4759c4208a5043da830481de1647046387c9c3d4e0cb7723085adcd98e9961060482adc95361f2b045582aac13160b8b04258356c3cb6093b34b787cf410264948f638c277418fa0a7d0f1b8363c11bed87105e6835ddf1821fad0436b45057e420a7eec38c5db520e2e07106bbbe304acf2086d04dda7c8414fd9071e8a0b81c651428ca0d038c5b550b41c071c44082294b75e08b6dfd8c283c3eae1ebf0b0787b3c3dbe0dbf0fcf8235c2f3e0b1952d8822c43e0a8db145d8833559762) (ReplayFast.packedGroup 5 0xa1490b76a1e43c9d3ff695874a792413ba09d30b85b56a52b520ae30b7182ecd5b52f0e98452b19a361d30a5706ab878dd71820d1705e6a55243eadff69cf2485bb52b51df698b85a59a33ed308b17bb47bda618020ac90b20822a54b51f7698b858300415921fff4db4835042e52088f0f47a792538d2160ecdb4c274d16d217b346b472da61422d550c5b4c2b2413a61fff46b482074183a161d0be787f7c3cfe0ab30f5985c65b7520af555449942b1ad308a50fffbe5a592d20ccf0617878bd3c929c690b677e5a63ffe0d5705eb820dd3c929c6968a4725a7e2d21ff74b347c5a63ffede690fd69a06dccd2966904fb87c3c151e0d8f55d4779a63ffe966904fb87c3c151e0d8f4f24b99a5c5529ca8cb34c354d8cd1e66986a9a85258cd31fff693482f54101e0d9f05ef820fc2c7e0b3f593485c648ce5b269d1d4836dba4d39e497e3487ffc187e093f69d487b7bf8d3dc690bbfb6ea3b8d36b795634671a62dda0a114e546b1a63ffede495a34ac524157db46984ee8274d10d2986906e182f0c117a1ebd06b6a3ea5c0d1986984ee8274c2edaefa94e54621a63ffe1eff06ff8257c3edafba8f034c7e8c2cea179d04668349c1b760c270b3391a0bdf53d5a9057185b8d87518fa984ee8274c1b860bc32164859d42f3a0bbb387682333f7539ca90f30a6723b7530aff45d4832fbd753d5490b676aea61ada87a14e5462ea63dae0d0f052fb76a3a7531757060787cfd7b51a3a9ef24bdb8387536683216460ea6159e8c28fed4c5bb5a251bda98b76a78a3bb531fff0b87a8aa43cfdada98b4582bb541518da9a16487eec10f6d5a0ead4e78a55a5195a98fffa16a4157da5a9851ba06a38b53f9a942d4c32fda351f9a9b285a66a418eed1a8ccd4c7c14179ab8c16f2487b84f26edaa0d8d4e79242f3dd1a9cf2485afc1712de490b85af82303530c01056487ffc3c8209410b0885c443e220c910f9487c5c2cae17d7061b824dc1a6edaa94f24835b411addaa98b82a792411aeb72951f085a2d2552e9290f129f3b325530ad5481478aa70f420b36d154c5bb55a51c2a98fff87bfc1bfe1e7f605482afb395309dd04e987ffd81520d63057185b8c17661e37069b8363c2f1e172f046f82cfc197a09bd06ffbc2a413aa5f7f397e7c2a7bc92e0a9503887e8dfca1e0a98b45a82a6befed5a0e054c7ffd3e52165706fbbc3443cbd9f298fffadca4126e0b8f066faae8413fdb7298fffb1ca4186e168f786885bfb8e531705060082b243ffe8b290f88832443e52dde10beb62ca63ffea329549487c3c111e0c2f7e9468ca63ffe1717786882f5bfa53095f041f822942e16de497a586b4a76a520cbf6fa8be1453851b529e49487e7dbea2d7510b45ba4a43c4a0d250b928787ca2d21eeef494c2695f051a92986a9b4d439253170b05c482c657c52d129b68e821ec144e1f270f538319c9ef6d350df14f79243c86be08cf14c300413ba1fff041a830d4146a0b9f0fef830fc14820dbd0f6f82c659d42))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8a905aba96a332331fff408c8203c111e168f05c785bb42c1e094344f49942c3e0a1736c08cc7ffd4c32ee1906b1adfa413fdee198fffbd8642dfe083f760c7d867003216ed4f2485afc3c86c5a8d30cc230c2c7e17ff760c7e86613baa2190fde821f411860a370f47858fc2ffe90190f3bb5fa596d21ebed10ce0864105e97e8c10ce0ea55832080f0b4782e3dd833170554f46b0663ffeb8190b7f827fc107e0c3f480c829ddafd21fff615482844157db819f00ca806510320b3f06db87c15b7d18819dbf48358c17fe0d77480cc7c1553d1e019e00ca806616ae81a8e00cfffa500330b3f5bf47ffa613bab7e9063e8358c17fe170544f48250d38d20dbedbf4c5c15b7d1d7e98b82ae7a32fd3177f0b8287ffc1bae170f0f3f82bfdb7d3d3e90be782f7c3fbe0b7f067fa27a41286dba8e9f4c200507d20b810b1782cbd53d183e9e6f482cf419be173f56f4a7924137dade9857ab55239bd308016af487a043faea9e8eaf4f67a4127a175f0f1f82c653c92fda90b5f6e7a6128689e8ecf4c200593d20d8154f4c790d13d1c9e98f21bcba313d3ef694fb49ade43ffe9ee90ba78333c2f9e0c2f0f1785cbd3c92eba8cf74c277413a61fff757487ef42f661fb3041b82a3c3dfe86e94f2487afb0dd316ed6aa885c2de1d2168b46d47aba63ffeb2e905eb87c3de5d308a56fb46cba739d21ed7068787f7c15fedce90fd6b16a415eadba8ee74e79255a519ce9ef24b93a43fee0d8f06a985c2d3c92) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa3190b38830a43e2e17770f8782a3c1b1eb7e8d18cc7ffdaa320da50b2b837dc3e9e1e9f04cf8297c3cbe0b5f046fb6e856351d519fd0c87eb507520c010564a64642c82) (ReplayFast.packedGroup 0 0x3ffe9b190f8c82a5c3eee0b4f0617878bc2e5eb7e8cd8cc33243ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 104 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 104 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 104 ||| neg 107)) (b20 : f 20 = true) (b32 : f 32 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b74 : f 74 = true) (b76 : f 76 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 76, 86, 99, 113, 121, 123, 149, 153, 168, 193, 205, 207, 208, 215] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 104 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 86 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 149 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 215).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h149 : (2 ^ 149 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h65, h76, h86, h99, h113, h121, h123, h149, h153, h168, h193, h205, h207, h208, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 149/2=74 by decide, show 149%2=1 by decide] at ek; simp [b74] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R3.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b74 : CertH5.Sinz.extAssign p w 74 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (74 : Nat) = CertH5.slot 9 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (9, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 9 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b38 b43 b49 b56 b60 b61 b74 b76 b84 b96 b102 b103 b104 b107


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x12e0e2e8317408b810ba005d87e703e740f3a1b9c0b9dc07383b3a0d9d02ce04cec03383d3a0e9d034e0d4ef054e014e872741938093a089d802707c741e3a071c1b1dc1638063a1d1d068e028ec1238023a1e1d070e030ef828700874383a0c1c041d040ec00383fda0fed03f60df6e0bec03ed0ef6837b017b609ec01ed0f7683bb01bb786bb02bb405da1cec0ced813b023b401da1f6c0f6dc0ed836da1bfd05b601b6c3ad81ada096d00b60f36fc1cd80cda1a6d05360136831b6046c086d003687eb03eb703d60dd682ff41758075b0ed602d6826b403583d5bc1d580d5a03fd0d56055680ab61cac0cad0256822b002b70f96079681cb43658165b01960e96834b40a58125be012c1e2d0716818b068b4145b01160e16830b40858105b800b07f341f9a07cc1bcd82f300f343b9a0dcc05cde09cc01cd0f6683b301b361acc0acd01668733077f7066602668233401983e9b07a603a686d341698069bf837f075340bfa0d4c09fd02a6c1298029a1e4d07260326e1a4c0a4d0126871303136044c084d002687e303e3781e306e34171a038c1d8d06c6c0b18131a018d0f460746e068c1a8d054680a3072360c8c048d0446802307c37c1e180e1a1b0d05860186874360d0c050d048680430783707060306828340418381b060602068203400183febc1fe80fea1bf505fa01fac3be81bea05f504fa00fee01f41ef50f7e83bd01bd61af40af5017a873d033d7e04f408f5007a83bf07dd40dfb07ba03ba86bf436e816eb80dd075d41aea05740975805d02bf43cea0e740675e1a740a75013a871d031d604740875003a80bf07ed70e7e07da81ed43768176b01da067e876d41b680b6be09b401b50f5a83ad01ad4356b055a015a872d4096809fb802d07cd41e6a08fc073586cd02cd4066a1d340d35e093401350f1a803f07df60e3406350d1a828d008d7061a07be810d40ef8106b001a0fea83f5436f816fbfc06f83afa0d7d03ea0dea82f5603d41dd506ea81750275700ea0f6a86b5415a805ab0e6a066a815f411a801abc12f802fa1e7d0faa07aa81d561b540b5501aa87550355702aa04aa805543ca80cab0d2a052a8095438a818abe04540855002a87e503e540f2b0dca05ca80e543b281b2b816502654032a1e940e9581a506a54152a02940c95e04940895004a87c503c5607141b15058a80c5039f7033e0e8a834540a28122b008a0f0a838540c28142bf010a0e0a830540828102a001587f903f940fca1be40be5c07c83bca05e504f20772c0dc835ca0ae501720672f0272007287d941ec80ecb0db205b280d943ac81acb81590259402ca1e640e6581990699404ca1c640c65f02320432801943f481f4a07a5869f06e94174a03a41da5c1b480b4a09a500d20f52c1d480d4a1aa505520152f0e520652812941148014b053e0f9283c940e48364b82c900c943a4a0d2405258249004943c4a0e240625fc344804fa0a2501120e128309604240825001287f103f170e3e063e811f40f8810fb0de205e2877141b880b8bc1388038a1ec50762036286b160ac402c5066281310231700620fa283d140e88368b05a201a2875141a880a8be094401450f22839101914348b05220122801f43888188b811102114008a1f840f8581e106e143f7a0b840385e1d840d8502c28261006161e840e85034286a102a1707de0e4281ef43778190b05de01de812143b78110bf00420f8283c141b780e0a05bd86c102c14060a1d040d05c0a08120a01050f020702c0c08140a02050e020602f02020402800143ff01ff303fc0dfc82fe407f03bf3837e026f40bf209f801f987be03be40df21af80af9f017c0e7c806f409f011f200f987de03de40ef21b780b79c06f03af20d7902bc04bcc02f03cf21ebd073c033cf0d3c053c809e438f018f3023c043c801e43f701f7383af01ee437720bb803b9876e036e40b7209b801b9ff0f5c075c81ae43570157202b9872e01af4197208b800b9c3e701e7207390d9c059cc06703a720d39029c049cf009c0f1c838e40c7034720a39808e070e4187204380839c00703fb20fd903ec0decc17b0357a03d90eec06ecf8176027643db20ed806d90d6cc15b005b21cd9066c026ce08d800d90fac83d601d661b580b59055e80d60756783560156412b201581e5983960196434b20a580259c38b018b202bd0e5e065ec08b010b200590fcc07ccfc0f3037320b9901cc0ecc836660598099900cc87a603a67034c0d4c82a6405303933064c024c8226409780133c3e301e3207190d8c058cc06303a320d19028c048ce01181e19070c818602866021808bd0e0c802f07cf7c1e780e7a0c190d9e059e80cf604181d3d07f481fa02fa7069e01f4877a41bd00bd304f400f487ba41dd00dd3c35d015d202e90e74029ec01d03ed20f6903b40db4e0b6803690eb4835a015a6096801690f34819a024f7f0d340534809a438d018d20469821a001a43f520fa807a9c3750175203a90ed406d4c0b50135201a9009e0f54f0754035486aa4155005521ca9832a012a4115200a81f29c1e500e521b290f1e0594c06503a520d29071e0294f824a004a43c520e2806290d14c145004521c2906140214e082800290fe483f201f261bc80bc901e487720372781720272403921ec80ec981b206b24159202c81cc9c1990099208c900640fa4c1e900e921b4905a401a4fc3a901a92054904a400a4879260e48063d032486920292701240e24831240890109300240fc483e240f103713c171007121d8906c404c4c3d101d1206890d440544e02881c8906448122022261a3c00890f8483c201c27c3610161203090e84068481426090801090f04838201827051e010487024181008130404000483fc40fe0047bc3878187a043d0df8041ec3be00be209f100f80f78e0ef006f10d7882bc00bc61cf004f10478803c07dc7f83dc000f40ee21b700b7101b8c3ae01ae2057104b80feee01701e710738819c069c60a7002710e38831c011c7821c03f7400e21fb00fb103d8c3760176203b10ed806d8e05b009b100d887ac03ac606b01ab1055880ac072c7c1960096208b1005803ee87cc607301b310198874c034c702980498804c43c601c6303180d1886f7417b81463c07b83bba02310e1806eec1860106200310fe807e8e07d01bd105e880f4077460dd005d104e8807407b47e0ed006d10d6882b400b4439a3066802688234401a03ea383d401d4436a20b5003518754035440aa209500151e0e5006510d288294009461c500c510228817702147002804ee86e44172007230ec806c88164413200323e01dc1edd074881a406a44152301480e488324409201123802407c441e2207101b1182c400c441dba1d1006dde1adc0add016e8044073760a1002110e088304010470408066e800443fc01fc303f00df082f8407c03bc3f83780178413c204e008e1026ec01c03ec20f6103b0046ee00dc1f5d01b08758035860560096100b0879803987819803d740eba1a601b5d0530c04c038c20c6102300430e00601fa107d081e806e8603a01da106d0816802687c03403d420ea103500d5082a8602a01ca1065081280228700500f9083c84364016bb01ae059080c843a401a43c0a40124201210f100710c0c40144202210e100610e04200821001087f003f0607c01bc105e0875700f07e1dc00dc102e08270007043d830760036086b0415800583873003304098208c000c187d003d040e820d5c0b41e03401d4106a081500250601401e41072086900290701200e208310408801083002002ae87e0412b802bbe1e5c0e5d032e82e000e043b0306c002c08260403003d0383a001a0435020a800281872006974190204800881e1f000a5d0d8082c000c061d000d0102808240004070f00070081804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c298b7d8281c3c520d9d0518879a25053161d06544c0a616960c2b0bd582ca419720d9093e4c59241af2097905d4857424793098b0fc58362c10961ddb1664858ec7d1131c984318313c19a63a891b64c776c1b16098a9d64c22cc15260bf29964c36a4192922c985c085fc43b912cc98bad8776c3d4609fd04694a32656921ea304fe8308c11a608b30eed8ed261b160c3a95a4c5d6c11b60d8b0425830ec2fb608b305498234a5293098b0fc58362c1096175b0eed858ec3d462a49846985bcc1165224985728248c16f21fab04358362c2f16175b0eed8266c3d463789866987ef414793b898528878a257130ae5049187a8c16f2175b1ac4c362c3f552589869183134174529898b2485da41ad21dc89f44c234c19a60a931344c21cc11653a8984008358411c20b809144c7ef43ec61ea30491822ca49131f6304594e22610960d9a9444c237449c2172316f84fc261b16084b0f4d830ec11b62d609584c237419fa2e089184c300411ba08350fea83504177a0bb505308780c3be93e0985718334a5c130afd06794d8261146084d0f168782a54130bc30bcc876e2441317b506964f02610021f8b06558902664c20b809c04c59346b41280985c18d68260130ccb0b658362c2c961e9b061d82b6c5ac12bf1851e8cfc61b161e9a91f8cc8c42fb53df184718334a5be30d030f054d7c63daa0a3c92f8c212c159539f19f7882f6a53e30d8b0eed4c7c63bb60d8b06b54fbc62f160b1a9778c23741a06090306c64ebc62ba60aa31a704cbc6106a1eb504fa4f3c610962cf1865585f6269e30b7b1768826ec143a30f18bd387d7241e32b710b0e87d741b4e0cbb1db8c5fec19512b7186008792442e209e105f083504157621b10b5d827ec3c5121718f248e1c45d82175d06248269c2f4e1f3b04dd85bec16f61e290fd487ec270e31e490ae98f6c43c5216fb0efd87cec3b7609a70f0b8cec63eba0a1d17e84f6c63c920a69043487ec418920d7b18d8c5aec11f521b18ae985cec15761f3b0b5d8269c142e2b911a4848ac611ba0a0306018782a696309a10638492c62ba616fb0efd87cec3b760ac704d38785c12aa1f5d0bae8287458a123318f24859a468a20955050e8571c3eba1dbb0fd3484c615ea3e31846d8212c17d5363186ce879a24c631fd90bd1832ac6463084b046d488c62c3a34909e18ca6043c512c318f1485bec3bf61f3b0edd8269c3c2e3fd18bae8bf46133a17b29be8c79242ba609fb0f6382e9c142e34910f1485d742cd20b9d04aa8c74611e617b290e8c5f0413713ed18f63825525da31e490ae9879ec16f61f3b04dd85bec102e17a70f1485ecc173a175c9468c2bd461a317d90ff58592c2d552f518bf285eca6ea30c01046e87d5419aa161d0fae890443c192d51865d8289a6aa31e490ae98de443eba175d050e8d1443c5216fb0efd87cec3b760ac70f0b8255458a3160b0bd94d1463c9215d305ce859a42f660955040b87cec158d379198c8879224f2316bb05d34ee467b221e4895c8c5d7467230a1d11c8c2e742f653d9186bd827ec174e08710f14829a42eb9319184d385e9c3f4e1f3b04dd876ec2df60b7b0ae3878a410e20c6904aa4d246174e0a171c48cd0043eb92891846e8319c17ce0bbd1788c5b4c140609d29388c79241af609fb1988c980410e1231184228591c128e1f3b0b5d8221c130e163904dc48446100216a10550859126c230a850af182f527423089d05f94a846100216490b088784415612c1198608be842f45241191308289a702308b3061d8362c14b615c29ff0c352c16960d8b0bc587a6c187608ab0fad8c30474c12de186cd8d7861096163a92f0c79242ba616fb05038205c52c13ee18b328307419520d5d113085fea55c31e551a008257479c308171670c7cec134d34e186b987f0a49c3099d0b918213251c31fb30bd94c3861316376114504fd86179635211bb0c362c3c86094319804ad8611ba0d7d047e8274a7ac30ae504bc4b586618234609ab0c28f4156a374104cd4a5863c5217b310b0c58243fca1e689730c270c172136618400825846b013a6184008c70468c1326184ac85f6244c30cbb06d34f18619761e469630c5cec1a81346198308250c6f4238c104594c18613460ba30f218be86161608b29bd0c250c784127a18fd185cdc149e16af0b6f833fc17fe35a19a908a28475420ccb0b658362c2c961e9b061d82b6c4c413aa184008592466420b810fa8825843d6235c10fb4877225143098b0fc58292c1b16084b0b2585d6c2c76179b13104cc862c921f611ce08d7043b91352185e587f2c10560d8b04258592c2eb60d9b049d89886618208b305858e30417463c218b11828f258431649046f82dfc3b913821854e87fb412b9302186ce878a240430d0904244ff06136216c10fec4df06153a175c93e0c5d743eba2bc186ce8cf062c3a1e2891e0c79242dd209e90f144d70616d20cd10f584e7063ed20a9104d84c7063fd208190b7082f625d83177b047d87cec2d76081705d388b066802175c9e60c304c17792cc18b2485b243d9208b29c60c2c2c2d8617a29860c342c12460ba29fa0c348c2da2168c9ba0c5e2c13d527418400828f43d36099b0bcd8362c2f16164b0665857ac14b6175b0435827ac1496204105c087d4412c20ab10f5882bd4112a16150b5085e8c72020d390ae14810610020a010fb085bd415ea1ec1055a85b44156123818ff687d727b031f610aea85bd26b031f6105c0496062f161f5a9cc0c7b44170129818f9d85bea63030a3d05c085e6c2c960a4a9b40c350412120c489d40c285c680224809940c3004157608fb06a0878241891248186bd827ec174e30818538831c43c92175d0fae829a43e521e289580c7cec2e7533018bad8268a4603082506c187f625a030da50ae2832524a0308fb05244e40617f21e789480c2b94124617789080c270c2f4a1eb89700c27ec18e226018518878a274031e290be88350264030b6d06af82dfc19fe340198008574a48030c4704a382c1413093001844582a2c2f65) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c9586318598c3c8934958b9d892563e7638958bbd82922512b17ad168a4c25610020b590bac82e0413160a4b06c58592c3e56179b17d28e0525a2b2be50b0e8a5924a2b0d6b05b58362c2f161f2b04cd8be942fb136158635835ac3c0a1644950ac78a42d3a2258910ac5ddc140a09ee960ac35dc140a16ee920acf9941001381590b287f62502b1e490ae985dec5d821f3b0b7d8205c7a721e2895f2c792469221f5d0b5d8269c1b4e0c470f9d832ec160a16fb0bfd8cd6419521e289372c792462ca1e290b7d877ec3e761dbb04d38579c3c2e30e49472c5a84170130e58bd68574c2eba169d0bd98204c18a616d295b2c23743cda1f5d0bae8cb646acb17830fc182ef272cb0a1305de4a596143a3a3898b2c5eb47c492165844c828f27ccb098b1f4c82e026ccb0bcb0fe58362c10961f2b0fc58b19278cb0aab1632c5f6410020d591930828f449320b809032c214c17793fa58f61828f25f4b0a8310c24de962c9627a58bcd828f2774b164b0bcd4ae963d360d9b06c58212c2eb6163b18608d064582129a5993087f64434b1f1905c04fa963c86094306d14da9612aa0ac704e387cec13763f5905bd829c2594b1fbd0bd14d29610fa15fd051e4e29613aa0b809452c5d443b9130a5866585b2c1b16164b061d82b6c45093b25856887ac2564b17b30b4e83572464b0cab12f8826c25a4b17d904598ed243e55392586c58332c13613125854e83572424b0a9d04964f8964d720c01046e887e46d0a0d550faa8235419aa0cd70f078773c2f3e083f069f822fc1a7a08bd043b820146b8a164d0eef8587413ea2dc5901c8d2426b8b26c50b0e8d2443eba16bb06d382f9c19763245161c49b16418a0be70bf385aec13761ec704138255413ea0c050eef8a0242edd20c58ae98ee14408a1f3b040b8c9142f6617930f698c51413ea1fc70b5d82e9c2d3a175c98a2c2a8c3bbe0c431ad08259c2ede16bb06028fb42648b0aa304098787413a634910b5d87f1c12ce09f5062148116158e17c704aa827d4180a3e849dc2c574c11060b830f698274c3bbe1793040987bd42f6632190be3486163d060a3c9f42c777c6b42176e9b42ccc142f26161d1e424aa161a821f99042248a166a7217a29e42c237469221f5d0b5d8269c18ce0be70f9d85b4c3da61717050982ef42d3a22b09982c574c4ff232051a4887d7467f216bb04d38369c14260be70f9d832ec56c20817068b8e7a2640b08dd0ae9878742f660817050b87cec2d7616470af38319c177a0a1312bc49fe611ba163d0b0e8cfe62ba634910fae85aec134e28910f9d8204c63f308170bd9487e6180215d3145c8e1e42c3a34910fae85aec134e0abb144887cec1a820813040b8dde42f6520f985248f1e478c21f7a9bbcc5e44195217fb065d8369c133a0b5c9ebcc7eac187629010459495e6180208dd0ae987874108a1f990fbe8350415a60abb0bc985aec142e17b29e3cc300411ba1619068c8261270f30c01046e8284c63721f3b0b9d8fd641a821f9904228791c1a8e0cbb04dd8779c3f7609d314dcc5df42c4131b9846e8591c2bce09d30fbe821124d730c01046e858643c320d19062983314168e1f3b0b238261251730c01046e87ffc3eaa1dbd042f858fc167e0cbf0bc0834f46fb13d398f0e8bf425a7333910f144d4e61a162fa0929cc30ec2c760d8b042587cac78121f190fec4d8e62da61f4505c24e8e63c922c310ae94c8e6153a0d8c911cc7cd417013c39998c82dea58730aa3051385d9c61b1383984718e06250733a8104fa880e62d761fc69fecc294414e12fd98b4e85eca6fb324d90f4a85e542c0a0d090bc485dec3ef61f3b065d8341c3c8e1767042c8211475e23ca91b1449b66134e1e17156cccec42eb932d98ae98274c3da60b73060585eca49b31fad1c6cc292463623a80986cc7f0c2c1920d99ecc835027eb30c010f2485cec2df63b5986a085e443c5133598600822ec3c8e0d410410826124ab309130ee1833ca52b31e4904fd8781c6c621e28972cc574c19520b5d04b28bf4254b31f99069a8588244b31e1d0bd94f1666f321648962cc7924102e1e170f9d876ec2ef61dfb0f1482824109137998fb482da43b913b9986ce85d72573316bb12804ce662ef61f3b05a34f6663c92173b055d87cec2d761e7b17004c666143a17b290cccbb0418913e99840087eac3d360a3d1bd082d0c5d520b78914cc790c12861ea2964cc5fd43d193499857183332493316990fec4e266192608d2944cc7924157621e90b5d8367413f63491060e878a2563321310bd14cc66137617a6918cc587469e13d1986008205c142e1f3b0b5d879ec15760a711f0cc21441a812e198fae8f3842f65261986328e8662eba2a198f4e878a264331f3b040b488663d560c3b041c8d066138608b2920cc7c841701381986698776c17b60d8b0bc5830ec1a761e7304594efa62c8e1e470f9d832ec2df608170b6388f044c5139e9867985eca53d30801187082e0243d3173b055d87cec2d7609a7050b88b0255d308391c804cba6109622e9865587f6279d308b306c9828ec2f1615da9c74c77346b521f2714c088f027ed3164b056d4bda62dea3e310bd149da63f6a1f2c9db4c294418ca0ca899b4c79e412f20d230ae84b5a6124637a116f0822ca72d30d8b16344a5a61b16175a98b4c776c10760d8b0b2582f2c3b9629890f444a9a614fa087d066988fc42f452c698f9585f6268d30c011a4885aec15760d410428829c43cf60b7b0f9d826ec102e17a71c4848ea618e20a7105188ee226b5334910ee68e6a62d760ca694d4c2aec1a8131a986c587caa43530cd30b3e87f625d5308a104bc4daa6147a37a10ffe825e2555308cd05f14caa619c608b29154c2a7416b93ca985288587419520b0d0403826ec2c4d30a996a8825ea41530d2b051d822cc2f4a0da505cc4eca63c9216050b28829c43cf6097b0f9d832ec2df617fb1414878a242531ea311f88334a5c5316bb055d4d8a678521e489314cd00412a93a298ff58592c2d561fd89114c2f543ee9) (ReplayFast.packedGroup 6 0xa171881c896469212103970187eb46af92e03860087fe45ffa096d0be78ebf47dfa33fd0b26835042d6e173b0b18829443e761e7b04384bff675fa0c011f7e8cff460ea0d4099fec27843bc236fc9efec79242e760abb0f9d85aec158e34910454825527dfb1fe105f08dbf62f9e164d0b5b4ebf63bb22afd8f95832ac15560d8b04258312c187608db0fed82e8c41fb17a306698234c2de6268893bec5a4c11653b7d8bd5896042f45337d8f248574c1152096515924d5f67cba2ccd18ee4e5f664fa297d8ae987eb4149229750bbd8bb043c3a1f3b0b4e8c7e264fb2ccd163e489f618621e289e3ec23ec2f112c7d8fd68c77268fb090906a0491f611ba15d30f7c85be4152a17e50b6c85ecc177a0a1d12ac4aef62f1608aa99dec334c2d0a0bdb16dec5e2c12d535bd8600821842f4209f894dec23ac192931bd86008792418e20a710fe8830c476b13abd85a788774767a3401040b87cec3cf6177b0524825b42f9e164d0b5b831c410623d18939ec58243c513b3d8f248574c747a0aa906728f8f47cba253d8f1485bec3bf61f3b0edd89b627c7b1e4904b685f3c2c9a236c9d1ec592453ba08ad04b6859b42f9e082f0b26831344f5a0d8b0ba582f2c3f560c3b0ee488b7466d227c9045983054142a16a30ef68e0e273bb22dd04594a7767cba31dd95cc8df4243bb20cd11568ddb4503a3cdd046d8212c19563bac916ec248c7ac13cdd8f2482e8c2f4630c1041182b0c6e9a094f194e8b9741b160a5b0fd68f9743c5216fb0efd87cec3b7609a70f0b8570c2ba61fb31fe84f9762c3a2974972ec59243c9215d305e587eac18761dc91c80822cc12520b510fd9878a42df61efb0afd877ec3e760cbb04dd876ec2d0e09a7049382a1c3c2e16390bd98267416ba175d0fc687fb4115a0c0d1b06821941771329d8b24879242ba60b65060a82854743a0d8b05e5830ec3b9208b3049487ecc3c5216fb0efd87cec3b760ac704d38785c12aa17b304328267416ba175d0ff6822b46c193a1d8f358776c70220873066983214115a1f4f04328eb32503b16490f2485adc4bda1e29049487724179617cb06c585e2c3e561f4b043588b324bdb16fb04fd87cec2d761e7b13d68362c2e961fab061d8cda4142a0ae504598c3b44a0208ad0b368fa34105d30ed8bd18270c129e165105384ddb62c921e4904a4833945cda236d8b5b8feb43c5216fb0f9d879ec18e20b510f3c8deb43f552e6d866882da43cf21fab04358362c2f160d4b066585d6c147616b10bd18c3045cc208b29fd6c5adc575a37ad86c589eb63e563bad841287762575b15d30fd5830ec7202097905a88248c11661fb30638879ec16f61f3b04dd8205c2f4e17b304ce895d2455b16490f2487e5468020817050b8585c3c2e1f3b0b5d826ec3b761e7b0b4382aec150e1dfb0b1c878a4125223cd0ee483394545a16b71f16c300418e20a71041885e441a812a2d9e2c833443cf21fab04358362c2f160ccb0bad828ec2d6217a3186083244158608b305dc8270c129d23cd85e5820ac1b16164b0bad824ec2f4630c10561822cc1386094f06a882ee2759b0b651566c2554659b2b990f6348b3666d20a150eec4b336680234cd840b87cec2ef628cd8fd682922619b0d9d17a6483363f5a3f4d8f4e8bd362c1221989ba6c5924138608b3061d824ec1b16164b05d5820ac3b921e9105d2822e2629b0b330b99858dc171e2299043f8236c6f1a084b0fb08275417d616f49a26c27f41479244d84008776c2fb61fdb06c58212c18962d0c9bc6c20042eb608db056d8362c1096164b04c582f2c17d616cb14864a6361166318d96f0828f2431b1f7d05de4fa362eb608db06c58212c187617db1ef8822ca451b08a10f584f23678b21eb09646c262c14960d8b0b25857ac2eb6179b0fba85e8c10fa0a3c9386c5d6c6b120d789586c350418121e310f344f4361a621e689686c262c17960acb0bf58a436170236611e2c8f83615ea0ca10f584d836100216490ff48286411ee16cf051787d3c105e1fc50f718334c3bb60bdb06c585e2c1796096b0ee485bc42d0933f58eed8fc242fb53df58f718334a5beb085106868c2a414e139f58b898361253eb0c010638879ec3e76173b05038350418121e68957ac2dac4a2a178b05c58c8d259eb175d04aa87e9c3b7615c6947ac271c61eb09bb05bd483d62d7608fb0b04831226eeb08dd05fa8cdd41afa0bbc99bac237413ea160305fa4b5d6189635758fed8334a4aeb161d05ae4e5d63f220a7094bac29246362349090bac5dec11f62ec10f9d85aec102e2294953ac79242e760abb0f9d85aec3cf609fb0538831443c5130758f248574c157621e90b5d85a7413f60a171a48889643c513db5840083384432935b58b5b85814129d39b584698776c1b160c6b06b5878143c8936b5864b858143f2d3ab5840082d542eaa15df0b7089652596b086306318267c2e160d83041285d943cb2175318f88f2524e6b09831ad04ecd63d561fab15744ccd61002164904b8835c4171e0c4f128a85912526b16490b9285c2c19293e358f2482aec2d7609fb050b8aa543c5132358400879842ec20b80961ac9b94632934359dd28be92486b177b047d82bec3e7616bb0edd8219c102e0ba70ff38ad9257ab08010b248262c17962dd5945282e026bab0ccb05658362c10961e9b06558be94472a30950bec49b565f4a1fd9185282e8c2fb23cd5863e8b3563bfa0a3c9a6ac2394116524d585c1823d271ab164d0aef4a35617961fcb06c58212c3e560d9b17d287f6276ab09c3065c4ad562c76353899aac2c8c2d861ea29eaac77f417452d5584c587e2c14960d8b04258592c3e56175b0b1d85e6c3fb23539152ac28f418fa17a2912ac20042fba1e4304a18268c2eb608db056d8362c1096164b04c5832ac2d962b959fe082e02672b094304d148e563e321691119287f626b2b0a6705de496561706164d1868823d2632b3e95144a4865616c20b809f4ac35b441f12e9584008262c6c2a0d2105c04aa562ba621e9114acf4e46921))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f517a58deaa4ed70a3d0f4d8366c1b16084b0bad85b6c3bb6163b05d18b9ac62d71dd31e1182f1455952e6b84598e0cc2de61fc505f182d4a64d70d8b042585d6c2c763daa9a35c7fb42ca225aa9c35c5e2c10961edb0bed82d4c62a6354a9bd5c57ac17d60d8b0425830ec11b63dab9a9c82e8a5b5734d310694d6ae12420b8092d5c792414e21e7b04bd82dec3e760cbb04dd85bec102e17fb0bd382d741b3a2e590f144d2ae2e1630ab11e48f6d251572b4910b94c2ae70563a2b0ee98acac6e570a3d1c198de8c3d352b2b84008a9a44c561fbd06698776c3fb62a0b06c58312c3dd617eb0fba8d8ae2e420ab49315ca5247b693a2b84598f08c1b161e9b1489828f419a623f11c604e0ae1876163b06c58212c2eb61ddb06cd8de242f453bcb840e8c492579716490fff833742e6a0bfd1b548202416a61dd105f1831cc3ba60b290f8e8a92a4d970a3d19f8857aa559730cb051e8266c1b36178b04258576c2c760d9316a54c32e2d861fbd1e7482d4a5e9715eb0bf58362c18960c3b0fed822cc2de60b5296a5c9a2416a5354b843982f8a4a970cdd055a4e52e10020ba30bad8362c13160a1b05c08248415193a4b98148a92e2f521dc89925c774c1b25224b8b7a8d29415e92c4b840085bd440961ec11c9287a6a60970c2304594812e100216f5057a8f6043d820a3d04d8857f4471716cb1fb482e8a5b17310b0fb08862c1b160bcb1e2c89a2a431715eb0bad8f08c7b0221729345c7a6c5e1616f505f585fac10960c4b046d87f6c174608d3066985bcc13fa29129785c200454d21ec1051e826c4159616cb04258592c17d60adb057a857f41745310b92268de3419a617a305d1821cc3f7a38329505c776c2fb60d8b042587a6c187608db1c05ca7cc1745280b86008237415460d4105de83414148623f3040a87b642d8923f38b6c8298411f21f029af9c574c2ee60c650f894a7ce3c460a2304598e30414792ef38bac828f26de7169d18cc49bce2c121f889d79cd244103a17b29979c7fb4126a09cc9e79c5b4c3da60b7d0449493ce3c921f29052487d744f2208fa9fb9c574c61662f511b3949dce1b3a1fe518cc82d7266e715d305bd8bb44137608f31878495ce2e7616fb1d004a5ce2cda38d898b9cafc42eb521739c1982e8a7ce7170b1f4685e8a6ce729a304aa8da94138e1fd104dd8c34a78e709a715808a4ca68e71e49050e87d74134e17a70f9d826ec2df60b7b0638829c418623b8899d9c205c3c2e1f3b0edd879ec134e1dfb18404a6ce2ba617e504058302c15f2175d167082e1a75673ce31559c5a0c19060a3c9159c365c3dae15d70fcb8c2cc14da34011f894c2ce102e0a170f0b87cec2d761dbb0f3d82aec3bf631bc9199c58c418e21e7b0f9d8205c746539338b8c8570a526709a70bd387cec137616fb05bd8c6f24c6709a70fae4e8ce2ba617b3045189e4a44671e490ae98787411e629a30f144e0ce57a608b3061d858ec1b16084b0eed8366c689a08d295e9c308c2de60a3d10a98234a5ba73db5054c87f624ba70c9905c04e74e3f560c3b04598248c15ca0b789769c7d742eba081d17e84eb4e3d360c3b1e094cb4e100216490f38835c4150934d38bd38bd4c137608311869c2dec18e120d3854e826b42eb92f5384d385e9c3e7609bb05bd831c414e20a311fac4b54e3f8a3e529aa9c2a4c1165255386008214414a220d898a9c7f1411a5215394f887a6a7ca71e4304a1821fc137e170b04c187b8c425122538f248205c142e1e170f9d85aec3b761e7b055d877ec18e23e2d130049e4e2c6215d3063882a743cf60b7b0f9d826ec3c4e08170b8b85e9c109a34010bd985d74179a17e50f054aa4e2c921fff0f9285d2419920ce9149a4924e2c9208a504824a24e11c60ccc9849c59242d5232c89f89c978c5dc52f139631825ec69e20cbb0b0e8294476e1231384ab828942cad2d138b5a827d26a27175d0fae87a74542929138f4d830ec45c521138f9582aac1b160c4b0f4d830ec3fb63c129909c5b8c67792213864682c8a78273ce304594b04e2eba2ce10b7d4904e3e560aab06c58312c18761fdb06698d78c11a527e38ffc8776277c708730fb18d1343d4523e38ae98205c2e2e2ea29af1c338c4ef925e385bd89b8c13760c1d18784878e60ea1e9d10f44bb8e49022e2916d149b8e16f62ed104dd8207461e122e39244828f279c70cd3046985b8c15260a3c9c71c5d6c3bb60cd3046985d8c2de60cf3056187a8a76c715d30f638285c544609549eb1c5ecc3fca09549ab1c2f2c10560d8b0b2585d6c3bb6093b152482e8a6cc708d311f882e8a74c71e491258878a417ca2331167a4b18e40c60c009a31c2ea43be6374c9c31c7eac187639dc9831c30ec116520638638829c43fa23e189bd1ca5a4174527a3850182ef277470b7d05de4ae8e18e20a710600820c47c312da38600831c472ea1fd106a04a68e17ca0c3104aa8a3d418e12ea38f0585eca6d4716fb0efd87cec3b7609a70f0b8f28e55b215d29651c8b0c64462ccd0ffc8ebf472fa21230b5b8bc8e6b6a0a0505a7877643e5608ab06c585e2c3f560c3b0bd588b74116631238bd28ed5242471e490ae9859342f9e096d1866894f254471e650bd94c88e3ff238231d7e4f08e2eb61ddb0bd1821cc19a538238600879247dfa33fd06a085cec15761f3b0b5d8269c13f60a170f148d004773215d304b6836242f9e164d0b5b8367414620b5d14ac828743fca17b29161c30043c920bc919a18595468020a170b5d82aec72fa1ff90eec8abf47dfa33fd06a04cd0e4b061df913c18ebf45f06096d0be785934189a16b71ada89eb4140a0d8b05a785d2c3f560c3b0eec88b744f9208b3045585a8c2f4a178b0bd5832e25f0715d310ba829224f070c011d7e8fbf467fa0d411f1a825b44d0617ce92c1c840c169e0bf91d5e8dc0c12da17cf1d7e89a0e18023efd19fe859341a8216b70b9d82aec14a2161d0f9d85aec17f609a7050b8b9626e070c010ae98ebf47dfa33fd06a082aec7bfa21e90b5d8582c5207) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd705648207c113e23f7050083264401f1dd9118087964646a3db504e882c8c196a0c8c91fbc200417020b591c99877624bef09fd05d185d6c11b60d8b0425830ec2fb61e9305498334c113e32a90af74f3de68ee34010f0b876ec3bf63bb6947bc237418ce0be71fbbc2ef43da60b7d0b6949dde11ba16b5054e827d43bea175d0bbe8269c177a1f3b04334a5de136a0d4098bbc2374153a16b50bae8269c174e1f3b0b5d8219c3f8e0bbd0fea827d268ef0a9d1bdb491de111a0ab49c3bc5d14142a0d44983bc7cb418923fb7855387cec2ef537b796098eeda4f6f36a31ddbc7924153a21990b048a5f43c512db7854e8fa6a6b6f20270ee98dcaa736f0af304594a6de174e0a171de585eca7d6f1e490ae98975c194a0aa50f5282d5c19be09550b8585b1c19761e8704128fcdc19ba21369f9bc809c3ba6372b159b8d2ac4ccd2b3785618c3ac3f7a1ec30669876bc54160bb915b3859442f6d2137841288f2451563c2306c582f2c77ae0ac304398270c19a61daf0fed82ee4189616510bf585edc78b2366116258c42a77af17a3046d8212c2fb608d305fe8d2ac563125d784008592475ce16110f08834442c6e1e370b9b858041602170b142b833747aae17a30fad8236c2f16084b0b7582fac2fb6082514558234c19a60bfd0471888a27aaf29570b70882ec6576238b05584a55e192e082514558774c3f6608731e118334c1b1617db0f4d830ec109608db1a3088ccc18ad2857974b85e8c2eb608db06c58212c3dd60a1b0f4d82fac2fb60a3d04128d65e54d22027046987dd42de61ef30b4682ad25d2f3817124b828f43d360d8b066585d6c2d620ba30b8a8a39a492f087d0fde8f85c5a2e16b10b8a8334c3bb61fdb06c58312c3dd617eb055a87dd25a2f0ccb05658362c10961eeb05f58952c3ee93e17950582d4c19a6171505e285ac461960ccb0f1187bcc1b160a1b0b464e05e192e2be70f6187e5c2ca20a710f3d87cec102e25e695f3c28f43d360d8b0bad82e8c104a28e692f3c574c3d861f970b2882094404e0af30bd9828744b553ae79ea3834fc167e0cbf0b858b89c50ce216718738f6d251cf3c231c194c39e10020b8b05258b2342f16164b0b908e59a56cf366104b082e2c14962c8d0bc58592c72cf09eb0bcd8952c147921679333882ec61d6233b13b54999e614a17a317b485d6c1b160bcb0f4d8ea1c147a1ed5164d4a19e19ba25a716d38c294573617a317b48aa6c2eb62c9b06c582f2c750d2da7905d88cec437525a799538f6d4534f098b0fc58ba6c1b16084b04fe8308c3bb6163b16a54ca9e573617a31acd85d6c3eb608db043b8362c2f16084b05e5828ac1036091b054d87a6c18b60c3b059d82c6c1936085b069d82fac2fb63edb14b982f7a5c4f2a0b12138288c2e6a37ab05d182bd42eb63dfb06c58b9ea484f23c7133d8788c7f8e3db49013ce0ac74553fc784c587e2c57360d8b04258c5ac678f163b045948f1e718e1e231ce38871c598e2b9a9ce3cac6415ea30eb13654871e10021f35044682e04598e30a517b4827543d820ab1164d4b31e559620bb05e28e8aa718f08011bd58ba6c174616f5057a85d6c3e6a0d8b05c087a6c2baa0a3c9ea3ca3ec2c861e4304a18350c168608af05ff82b742bba17d306198268c2e16175b0fad8236c15b60d8b0bc58212c2c96098b05e587eac18d60d6b0f758276c2f561edb065582fac2fb616cb15438b54c6d0e16f51d43835dc135a38d89b43cd98452e60d769d43ca21c10012a8784008287c3c0a34070b7a82bd46c0e3f071443cf1646f1a1ec104d84fc1e10020d7716838cc1c194216a106bc4cc1e10020b810ee088c025a0f16ef1199829946ce60b6504f285a7c178a2111055a4d81e10021f3505c08275417c60b53066982f141b25340784008d9841aee25fb1efd85c8417021741046087eb415720c6f04328594441e13dfb840087dd41982394a92fdcd34c55f616ef1199858c418e21e7b0f9d85bec446622a8957dc200471f61f75066082e0412420b2106bc4e3ee6c560800947dc5c2c7fb637bb1dbd858ec6ef7084b0fc58f6d276f7397b1b3d4adee10723d7b11bdc21cc2b853d7b85a98334c2ffa0a1504bc4e5ee4cf609fd0611822cc10e6307a973dc206c2fe9367b9d3d899ee5d363db49d3dcd1ec64f52a7b9a6987d7264f70a3d0f4d8362c3bb6303a9a3dc5b0c3f7a08b30b798c1ee16a61ddb06c58262c7b6937bb9875882ec467621bb051e87a6c1b16175b0b6d8776c17462e6b04128f08a437732bb1bd582e8c15ea1f5b046d82ff470d532bb8afe827f418460af5045985fac10e60c4b0fed82d4a41770c3b0b1d8362c109615eb0bad8366c6677224b05d148cee5c760af50af585fac6f560d8b062587a6c3fb638db051e4b8ee10023c3b045a857f46f562e9b1c5285bd278770a3d0f4d8362c2eb61ddb05d18c0ee62d608251c194ff6e573617a30bad8236c1b16084b05e587a6c17d63db50b7a8c76c59362a9b1af84c76e78b2204b1bc64fb6e1002215b0fba827543daa17f505c0828f412420d2105908fd6c71b70c2304fe822cc11c60b529fadc59243ffe08031ca582a4c11663e730f8e8238c2e2a0a15048a879cc2f521ded0ee44856e100216490fff859d42e420b810fa08230477360a3d0afe85cd417fa094d04698233451260a150bf6822cc12923a109dcdc2b8c12f92b9b84c587e2c1b16084b0bad8866a6b3736610fb087e2c6f1a084b10cdcad542f453e9b9a6985d725d37098b193587e2a4d373db5057a4ea6e3f5a3ca2954dc200456322f69045a8e292593708010b2487ffc2e1617a3158c8bda42eb61f5b046d8362c2f16084b04c585d2c2b960bcb051587aac3f560a9b0f4d8276c13960c2b0bd58326c3db617db18f5828f43cfa0a7d0aea8a9a416a60b810b8a82854122a0c250fe282f14154216a10650877c464960d9305f68f5e43de60c391d254c7ae100208b505fe82e0411a631530f60857043b821715050a82454184a0bc50f5c820e4579530eb8b61821f43f7a) (ReplayFast.packedGroup 6 0x172f0557824043e0209dd165156a86180208dd0fff9a4043dfe15ff061b8263c16be0a3f0f3f87fe4ea42574139408307c3d7e6b210654879441a8209b50efa827d42faa080d0fea83534177a0c03050185e342f42172cb590c23742ba60b1d048e85ecc3bca0b0505c2826142dfa1712ba90c59242ba64bc1381085ecc3f6659011ab1833743b922027058e8200418021fff06548e38c19220d8b04c587aac14a20d510f28825dc10de0d411e2c87b0c3c4217a3185282e043eb616b104cc85e2c19a217ab061c82ae2e0431fff0579877942fca2027054f82bbc3d2608d91cda55f063ef21638b3e0cccec2f4547c18f4d830ec16763ac9051e52f062ba61fff0f7f857fc131e0b5f051f879fcbd820bf90bfc8201415de086f04bb85f9418a217b10bd9832a43ef21f7305dc57b062ba61fff24608776c2fb60d8b042587a6c11b617a305d19530419ba1ec31013821bc15e60d512660c5ecc163a0ca8aa60c574c3ffe59011bd087ecc5ea20aeea460c334c11a616e33100583063bb617db06c58212c179608eb1e2c83252ae8308dd0fff9a4043dfe15ff061b8263c16be0a3f0f3f9ca043d7e44413820965043f7e17d519ba82fd477466f80aca0c2004180208dd0f7187bc419a61ddb06c58262cf4820b8105de8788466ea083506a05e90610020c01046e87ffc3faa0bf50fbe82df4df021fbf0f7882e043c420d410f288588288831fff05fc8201415de31bd04bb5c1063ffe57810bb187b8c3f7e17d537c0c24743b994f8186a89de06123a0ca8abc0c30042c9208dd0fff8334c3bb60bdb0bed8362c2f16084b04c582f2c18d60d6b040d8286c3d36096b058d8326c2cb608eb0f0d87724950217bd05de8cdd42daa17d50fdf82b342bda0ca906109bc041b4a17eca540d0a04147972818fff859347fb20976a140d3204f9030da504d28570c51914c818b2487ffc150a3093048287d943d260c9505a28f1643d5209a90ffe877f459321e4cb780c200418021fff0f4282a141b321e99048282e0410de1f650f10832541a823c59153a825dada032d010459534062cca0a49051c85dec3e760886bc80c5ad43be9590194558d6dad20315d30bbd823ec5d821f3b0b5d8582c102e3102b700c32ec2d8d4e01840082e8c5d3608db05c08c8d410960b591678528062ba61ec7050b8f58ac40308dd0ae987ffc1926388f16178aefc157a1ebd0ed9878dc16fe09ff30008c9bc3d3d500184d388e02c0031fad12bf887fc152a1e490684831242ef608fb0f9d85aec2df6084705a382e9c158a26190682487fe3c922be704fe85ff41746175b06848362c18920bcb0fd585dec11f61f3b0b5d85bec3d8e095505b28579413ca1e290f77824a42ef22c2106688920416ed257f86ca87e5457ce09fd0bfe82e8c11b60d09042583124195617db0bbd87dec3e760cbb042382d1c3c8e0ac506828209419a61763042282c643bb12bbf8fff8bd7c1b2a1f95196f8a6fc3cfe34cd19004a6fe3c9215d31b978b2fc2dda1eed1b0f8c9bc193e0d09115fc31247f6e0b2c965fc300411ba1fff199f878641a320b2f1a008305c64de0cbb056785d1c1989333f94ef8b4fc7a7f39cf1a004b4fe3ffe326f054f8af9c180208dd0ae987bf4152608b3068487ecc1892177b0fbd87cec1976173b042382d1c1a4e0aa704338205c3c8e0ac50f6282ef42f660d050ff982cb43e5a0d4d063082c4c550929df95f3827f417fa37ab0fd687ffc186e086d134d87afa65bf08dd0ae987ffc16c61dff19378367c3f5a0d0906248ce6415892f5f846e8574c3ffe3a5f06b1826cc19fe1dff1b2f8c9bc1b3e0d09062485dec3e760aa7054e82cb26cbf096d13d782efa74bf1fff1d0f8d87c50be205f06cb82cbc12da3d470fe74a17e3ffe1fad0f3f4817e3ffe372f0fd6830dc3ffe2be704fe82ff415260ba31bd5822cc2eb61f5b046d821b41b5a1fb306c585e2c10963eaf0f5f87efc17960a2b0f5587eac1036091b054d87a6c18b60b3b058d8326c10b6165b069d85f6c12ee0af51f468fb6c3f8a09c315bd8307c10de0aef04328fdca6c3f1fff0fd6825fa743f1e490ae987ffc6fde0aed0b76825fc1aba0ba70b5d823ec1892326f06848327a6fdf0c01046e8e7bc3c320d1916f78c9bc159d2def868483124673216c49cf7c79242ba61fff1a3b830dc3cfe372f193782a7c1a120c490bbd823ec3e7616bb0b7d8281c108e0b47040b87b1c57ce09fd0bfe82a4c174608b3046d87ecc109617b3065587794158a09550682831946f5e1e2904bb82174146221609937c2f14659d226f86848312278df080114e78c8d42f8a09b105ec87ac42d822bd50f4882e626f5f082514e749ebe14ea3eb69dd7c574c3d8e0ba7050b8255458a20d5c9ad7c200419c216f50ee087f62635f1ed70b708a8427d5f1fff061b87afc6cc20af49d57c23742ef60afb0f9d876ec10ce1fe71fbb492be11ba173b0add87cec3b7615e705338fdda6e5f0a4b174d8592c13fa27a49997c574c104616f30f058a3841165252f857d8f8bc3b7617830ff387b4a7c5f08dd0bbd82bec3e761dbb043387f9c177a1f830f694b0be1876163b06c58212c2eb60d9b1a2682e8a7f9f08dd0b9d856ec3e761dbb0af38299c6aca1ed29ee7c2f9c51ee17830f694973e2eca17789ce7c9254102d29cf991a85f62639f164906d28b4042bc60a450fb282a142de21dc89967c20042c921fff0b4987a4c147a35b70f4d8266c2f360b6d0bb687db411da0ced05eb879fc16fe0cff0fa482b243fa61fad06c585e2c2c961ecb0f9582bac2bd60d1b052d85d6c2db61ddb0fa5827ac2c360d5b052585e8c17460cd31f4782e0447ee0be304f8823343baa358f1c6c859da6b1f096113a082bd43e6a0b2298c7c23443ea20b229f47c20041402228e9b47c20043d821dc10ae1826941171228f84008803c19321dc104e08aaa2711f08010b24827142c4a092512fb828f43d36099b0bcd8362c2f16164b0f958296c2eb61f4b04f58586c1ab60a4b0bd182e8c2de635b71e1187db419da)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8270bd99b124180208dd2568820d43faa0d4105de826d4ff121df4b624c7ffc66fa1eff0aff830dc131e0d2f05af828fc3cfe086f0f5f85fe4e5025f88bfc4c5e7445615f898fff85e7497120aef045188f8c3df20af905298594cc7114b898fff8d68414e20976b1c4c24c413b143899e7982372fb130b6f058f87edc3cb245111d5a55626f6224b51060087ffca22239cf2978824241a1232cd04aa82d9452fa15ff069782d7c147e1e7f35a8823743ffe0a490fbd823ec19f60cbb0b5d826ec17760d7b041387fe4a11272810f5f820d43ca2337505fa886342c4150898ae987ffc1492177b0fbd833ec3e760cbb04dd8331c1a4e0aa70bfd8229c1a2e0827248482bbc102a0af305058582cdfe20a752c8487ab4169a0d4d2004564262e3666610f8d524262ba61fff0bf285eccac121ebf0f28832b419520d1d0fdf558268c1243b12238518262ba61fff05b29ffc41492177b0fbd87cec19760cc7069382a9c2ff60d4d340482bbc2fca17b3058e921c2d01315d3043c820541416160b2004c5ad412597ff1bc68956c4f9616ff18ae9907c4196617e53c68829243ef608fb065d85aec2ff663110fff87bfc2bfe0c3704c7834bc16be0a3f0f3f87afc15de0cad05fc8e0243f7e09770bc89de0283e315d30fff85ecc14921f7b047d832ec2d7617fb05d3994443d7e4471065687efaa5e315d3062485dec3ef608fb067d87cec197616bb04dd85cec10f60cc7069382a9c2dce0bbb0bfd8229c1a2e0d7b0f6382e9c104e095505b29b5c4fae26b110ae9832cc2c163baf0596830741a997d718ae98282cd6216d718600823742ba61fff0f7f857fc186e098f069782d7c147e1e7f383887afc195a1fbf31388282c2f660d1d06549d0c4177a1e530681820543ca26ab106a0589c63ffe44710bf29e34415de0bf91c04825dc2f220a70a238c574c2f667cb1068e921c63ca20ca8b838d3ec480e278d13e58501c62d6a172d06a6828d413e94fb18ae98282cab621e510b5a823749762476105de52ec611ba16350b1087df42be943b1846e83474e8620a3505de856d4856155b186009ed441892177b067d87cec1376173b043d8331c2dce082706a0876d411ba6ab1040a8794c177a09f50bbe877d2d56308dd04f2824c412a60b03053050ac6140615f4be58c30042ba67b51062485dec3ef608fb067d87cec197616bb04dd85cec10f616fb042382d1c198e0aa70b338205c2ff61e4704538345c1af60ba706b3835042f661fb33a98994443ffe15ff051f994c2ea631fff328887bfaca631fff2c98994441a5d59318fff9c4c4ca220b5eb898c23743ffe44313288830dc131e1e7f0f5f832b43f7e0d1d3a18832a4177a0c7522209ca0414a20977140589cd4c8620aef04f282c12e8632b090f0987732c8630d1305c2510c63ffe0a750eda9c9443e5a0b4d068e85c743d5a0ca90b8d87c6c11360d8b04258592c187608db041d9cf4449e61e7eb9e8c7ffc11666dd130e882f14153a0a9eb6e8c7ffc13ca0a9d057782fe43ffe0aef049187a8c8f824f810f61821bac3a308dd0fff82054153a0a9f0b49824c42ea60a610bb185b643b9a0c3505de52b466eea0b0cb968c218c18c61752b168c20bc195a17cebe68c5efcb9a30cad055f5b34614fe0cad0edf5d3462cbe0cad062f59346137e0cad043f5e3462ba60a0b06008574cf6a20c490bbd823ec3e7616bb0b9d82a9c3d8e0d4104aa8582c4ed17b51860082424d6a3349506a052d46180208dd0ae991644a0a251112c089054417261ed30b6982df4177a32cd0b01825542c16349506a08242460ed4151846e9ff8498a21ed30b6982df4177a08dd3a8887b4c86221603124a9c9461802173b069382a9c1a820d4d048485cb298a308dd0fc99c144177964518f35825ac1b16178b04c5822acee2170518bf197842a0a30c01052485dec11f60afb0f9d85aec3b76173b05538205c3d8e1fe706a0825542ba609093ec882c742f657d91846e8574c1416160b1d5787b4c2c061f2ca2c8c23742ba60a490bbd87dec11f60afb0f9d832ec2d761dbb069382a9c10ce081705dd85fec3d8e1fe704aa879441952449105b985ecc1416160b1d5787b4c2c06092d0b6683532892308dd04e99d444177a1f7d14dc5c246100217a315cd8236c7b6a0b81042587c6445d1771184008c8d417020c990fec5ec46d0c2461135085ac46ca2217b2a588c5f8c56c20cf2a988c204c108963118b0e8eeba86231fe33ff05f44678b23c6f191a82d6444a97511978882372aa232ce10b9d594463c3a3124a288c77142f8a15eeac88c200415320c9918c05c44678b209b0a888c925410cd61118bee826fc629a0d76af08d604456c20cf3068b832ec3ef60a48a308ccb3412aa690105245a8463ffe1eff0aff830dc131e0d2f05af828fc3cfe1ff935f08ab32a8231f8b174d8212c3c4633c6ac08c30042bce1fe70f9d876ec2e760afb1b405ff86180215d30bd98205c142e1f3b0b5d85dec15763680adf0c26ec104d6be1846e8574c3ffe0a490bbd87dec11f60cfb057d87cec197616bb04dd876ec108e0d2705538219c102e17fb0f23835ec104e1fe73d709ca043d7e252f05059dd842f657ae18ae987ffc94c20c1f2ab085ecc3ffe17c538708279415de0b1d0654963843d7e28090528825dab1c308dd12979ed8440c970e18fff82a7c163a08dd065483244d6c2252f3bb0ded84177a0d0323b0c280c3be97b618bf187e0c13a56b618fff87afc1aa20a510437825dc2e3216e1146a8f1646baa09b0aab0c574c3ffe0af30ef285f9414160a9f0577894bc2b8a28a10f5f8f6d43cb217d90f95832acccc30d8b042587a6c187608db1a305298611ba15d33c308204c142616130bd982ef41a9a160b050587b4c2c06092cbc30c2e146c720b04b430c29242ef61f7b047d833ec3e760cbb0b5d826ec2e7616fb04238789c1a4e0aa704338205c177617fb0f438791c114e0ce7068b835ec3d8e082704aa82d94104a08010fff96a843fd20819060c82864132e08f70b67828bc1a5e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e7984008592412e20d710b648313c3c0217013fdc87a6c13360d9b15d28362c2f16084b0f9585d6c2e560b6b0b1d85f642f460ba33edc8270c15b22cc10b7998c62ff730a3d3edc87d6c11b6178b042585bac19560beb2ddcc5f643ffa0af539dcc23d4195a0bd4b1dccb30415e66e98bedcc5e8c174609c30efe8308c5a4955b9851e9cf642f460ba304e1972e2d3730801050087c64472a1fd905db85ddc3e560cab38488362c109609c30f4d8236cb9720ba2b55cc2e043bfa0b39256c877cc192942b98ff682a743cb95cb98b24828f418461dfd0bec87cac19560d8b0425830ec11d608b30b9287c94192940b98b2487ffc16da0ced0f9982f5c3fae0c8f0b47878bc1abe083f0f3f82dfc11fe0cff056487f4c146665d92fac828f419de73d90bd182e8c10461dfd0511857f42fb21f2b0455832ac2d560d8b0bc58212c2c96174b0f5585eac2dd6165b056587fac1872224b047a877a4f25237c104d38369c3e760cbb0b9d8221c170e0817068b828e480725cd105ea500e610020c01050082d046d1e1ec105e883504103e0ab10498859dc140a247cb9ecc20042eb608db06c58212c13160cab0bec87f643eb221a4b2ecc20043d36099b0bcd8362c2f16164b0f958296c2eb6161b06ad8292c2fb21fd90bd182e8c3bfa4ad905c087c642b854ad98400822842d420959110950b66195624991e04573663d8608991318533662f460ba30f618de82c9b308010f4d85e6c1b16164b0f95857ac149617d9206cc2bd46b5e28e4afaccde84147a0ba306ac9df22aeb31e490bae826741b3a64590f145ad663da64b59a1ac8274ae6b316bb05d38285c79454359846e8574c17261f9328145356611ba0c6705f387b4c13a61f931e60565662eb608db06c58212c3d360cab306450566acb209552f2cc79242ba6096504548b862acb315d305638571c3e761dbb040b87e9c2f661e1d0fae589663d36179b06c58592c19961f2b05259ae62a8b338d50fdb59166520615d2a22cc792413f61f870f1482f9418621ef8a82cc311c128e0b0506c25fe662fb24f9917795be663f260bbca7ccc20042fb22499291459e6610020b45040182a843fe16b999e2c9c72297330d9d176082922a733080114e78c8d4451a0ad8aeccc7fa410321dd8a6ccc574c69a622531b398c7443eb979998ae98281c2c0e1f3b065d82b1c134e0c1704aa8c7441ab96e998400859243d02098104b8835c419ee1e0f0b8090a6413e616f30f7995b228533409905d18c30418460a3d0f4d8266c1b16178b0f9585cac16d66319056c94ba42cc217d8a04cc5d6c3eb608db06c585e2c10960d6b0f4d87b6c195617db051e87bf4c6324319145558c6611ca0944a18cc5fdca0321df7370c859841a1264190f87978642d760c470fa3834142fb20d590b2c827dc13ca08c4af0cca6dc2ba56e19846e8574c1a1239cf2888831242f660bbd0bbd87dec11f61f3b065d85aec2df608a7068b82e9c88321f0f320cc7b8c2ea544198f24820741aba1e9d0f149b324e86150198b8295fa2c0335ce92c548284c3f06173b04e987cec2bcd57e98ba982f8c195a0b0f06849b6a42ba625011ce785aec2f6609fb0f248866469221e9d0f0e878a2cbd30a99237485b8c89d2168506c5825ac16560c3b0bc58b30417b67ac9045587d6c4fc630c1056c51ba671820da50fad8b6f4110a167d054254ba67a7e27b6b174c79249c5215d2be74c2094d1d15ce9846e962a42b763fcf0edd8214c6b2944e98f3585d6c594a1684b474d3ea43e1e5e690ef4961a42d760abb047d85c2cf2d25569051e87a6c1b360d8b04258776c2c7609250b12877dc2fee08d306698338c2d262cc0bab4c2ed41a8155698492877dc15323212bcb4df1a4161e71690b3082922e2d37e691adb8a9a461d62f68bf34dd6a414915e698ef485c2cb0d216bb055d823ecc4d26a690b1285fdad4d317590f498e1dc63e208d2b134d71a4161e7c69ac5489402b8d30a490b309d6a455fa17d90efe87ff480517869b8148274ab0d31e490ae9827ec174e0a171a4885d74103a0c1d3b145bea6b15262a8a7d4d52a43bd2170b3f5485984fb525da93ad49640455fa1dd30bec8fa347aa97da9a6d4976a6161e6da990f1962a29b5335b73ad4c30043c92164d065b82f8413c236a306a082aec436216bb1118878a2fd5334770492877dc3dc60cd30eed82f6c1b16178b0f4d825ac2cb60a3d3e4082a12c5532435052450aa617ea1df50ada876d4177a163506a0552a62f7a1de9345485c2cfa5158a9b19483002d1531e7d0f6a829f4161e77293a94859843fb20aab0b858b5d2ee531e490be387f1c3e7616bb0b7d82e9c692273298bae85874543163298ef087f841a817d298571918a419a56d29863382f9ce8517529846e85b5466ea0bbd3c94c79242ba60867063387cec2d7609a704fd8285c6922175d2714c58745a71762991c8878a2ac5308990f61825f28c5339f11a4c5e8a6138616b8ad14c5d642bb20a3d0ef187a12a4530b5905c0588a62bc242298bf083502f8530c99054c9b0a617021f59051e5d0a611ba70291ee78274c3bea0bf5068182bf4177970299ab282372a0530bbd0bf185eca805337ab057a5ff263c923f4d0f14892542df577c99e788236aaf93080105aa85d54173e17df0f1f8577c3eea37ab0af582fac2fd60d8b04258312c187608db0fed883f28b931e2b06758aa4ab39316fb34e4c7ceca00149c98fa082e02e393080114e78c8d416b22b94bf64c362c10961f2b0fc58366cae9156c985d18a5a48f8146c9866c8200af59316930ba956b265b7a08aab564c5d6470ed4ac99fa08348c6f460a1ab164c7924179209290b8592d22d9931e49045485ca414921f7b047d832ec2d7617fb05d38cdf4195150c99b308ec92c193080116e98f6d4147a17d90fec87d644ba55749bb888a73c646a1f590fec82a6414794b498f248574cab120a9504548599412ca17292680829242ef61f7b047d833ec3e760cbb0b5d826ec2e76170705c38219c102e17170513835ec174e) (ReplayFast.packedGroup 6 0x17b304f28299482b23a62b21ac7ffc17467db916b4828f43d36099b06cd82e6c1b16178b04258312c2c561f6b0b9582dac2c76166b056c822cc3c0a08e50b7983254c63208890674577563e560cab06c58212c3d3608db3edc828f2f3ab16512e6a9f1546aa20b190b0e87f643eba1f2b06d385e9c3f4e0d8b065d826ec3b761e9b0f4382dec2b8e5f5905dc821c412aa1f79062b57356180216650f328ee445da216bb392a51356180217a3185285d6c54220d8b064b87a6c17d25f59062b8281496aa34011e518269c78e61f3b0bf08578458c14b5586008285c616616bb0bf08578453515d558600973643f2e6f950bd18c29411b62a1104258325c6d6a0cab05f487f6416320a990b2b821942ca209253e2a8d004102e0a170f9d85aec3cf67255855d821c414e21ea121145f1566aa2161d0fae8269c1b4e17a70fd387cec197609bb0edd8221c3d0e0b7b0ae3826e410e257c104aa5be562d861fbd063e87f643e560cab05558362c10960c4b061d8236c3fb608b305d1976562de61752b6cac29d4962a0cdd2e6c87e5c9e2a08ad254a821f418fa1fd90f95832ac2d560d8b04258592c3dd61e9b061d8236c3fd60ba3047a8a7cc15694a958bd18c29411b631af04258325c6d6a0cab05f487f64153216510b2b82194124a20f11a008205c142e1f3b0b5d879ec15764df9053853c56f62a17a317b48236c3cfa32e8bd8ac21f418fa3a290b7a52c56e2ca1f972c8a822b4862b35b73e8ad34542bfa1dfd146853456174637ab046d82bd410961ffd167856456f1ca49e52ef282e8c6f56175b0fad8236c19b60adb06c585e2c10960c4b0b25831ac2ed61e9b061d8272c1a56096b0b75832ac19d616cb2fac85f643fb231af062b87ff42eb20b99064b8dad411ea0af512498255c17d209e50b1294f9415e608b3105487b946c220c950ba6832242be153e59db19366487cb16bb055d937e2bbcb1dfd0bec832ac109608db35b285e8a8bcb21e3054e834949bf237b6a4f2c28f43d360d8b066587cac2eb631af0fec85e8c192e36b5058c82b0c17d264e505ca92b962ca21fb90b4387a1c3e760cbb0b7d8205c1b4e74e58fae95396c5d2175cb272ce36489cb21e326fc5e39614aa16550f2a8d004142e16bb055d995942f460ba335b2828f43d360d8b06658e73c635e4df9064b5ad963bfa0c2304fe85f643e560aab06c58312c18761fdb04599559610e61752b2b2c2b6c2c9616cb18d78325c92cb4df911295c5963c7249a533d2836542caa3401060b8585c197609bb0bc382a1c147268650bad8236c15b60d8b04258592c3d360cab0b6597d642fb231af062b85964192e58658b18833e2d0cb17a305d19f6e41386082316b4828f418ae1e9b057c8362c2cb22c68b3d2dea94a74a7ba58bd182e8cfb7209c30af98a632a74b1fff0bad8236c1b16084b050d82a6c3d360cab051e85f643ffa1dfd054682272934b08ad235285d6c11b60d8b042587a6c19560beb051e85f643ffa0af4a352df6e46b6d7aa5a05c97c94c54a0b570f1b85cdcac4962a5ba82939e4a94a4f790bd182e8c138678a4aa52c7e8c3dbe17ff3b625e296ca8a72c53edc82c942eae09cf0bcf8237c2dbe5004af92c20043c9215d30fff82bb42dda09ed0beb82a3c12be097f057f93de42f460ba33edc82b0c13862d69051e8b5543d36099b06c585e2c3e5615eb0b9585f6489f20ad90b50823d42daa1e5d120885832ac4b08010b2487ffced8a0c8104e482cdc2c020b0105a482324b38a17a305d19f6e413862d69051e87a6c13360d9b05cd8362c2f16084b06258332c2c561f2b0fb5857ac2e560b6b04f5858ec2cd631af0bec87f6411660ad90b8c82ce43c4616f30ef987814192a0945067482224156a0af4ace2c5d6c3eb608db06c585e2c10961e9b0b75832ac17d65bb9051e5db163ffe7505273c94b142bfe0b5f27bc9f6e4e58b4cc5051e54b16b98a1f370f57822fca0095cc5bc628315491f14cc5840087a6c2f367979326c5131617aa08f4bc62c20049ef217a305d182b0c1386082332a29291412d20be92e5c9a6e43d36099b06cd85e6c1b16178b04258592c3e561f6b0b0d8356c18360a4b0bec87f642fea6ab8b2a2c20043ffe0b5f3edc8b5a45aaa0a3d0f4d8266cc9b20d8b0bc587cac15d615eb0b9585f643fb244f90f8c9b9e415b14a458400830043c925385058885c443e2208910bab9f6e45ad22d55051e8295c3d36099b06c585e2c3e5615eb0b9585f6489f2165906ab82b6413ca16a10afc823d4170e16d50f9d8309c12195385840087924c50a500504e79f6e45ad22d55051e85d3c3d36099b06cd8362c2f16084b066587cac2e56163b0bec87f6489f208b30b9c82b3c15b20af304f282284156236a3298287adac50b08010f2485e7cfb722d6916aa828f42ede1e9b04cd8366c1b16178b04258332c3e56172b0b1d85f643fb244f9045985ce42e3e0ad905798279411420ab11b51821dca60b1631050290564153a0d090f149e6643cd175058600879242ce217710fb88303c2c9e4f790bd182e8cfb7209c316b48b554147a15f70f4d8366c1b16084b0f9587dac2c7617d90fec913e4116616590b8c82ce43fee1df305fb8289413ca0c950462825a4168e1f3b0bbd82122a00b1de9273c923e410c60c63069987774106642f90bec87f643e3263f90b128267c89f236c90ba958fe6abf269f90bbb977e643c6347726fcc300413c26cf8aafcc5d6c1b16098b227c975e4133d69f9840085e8c17461739337c82e0413161f8b06c58212c19961fcb388859be6100208a105588332c1b16081b050d8256c2fea4ad8a17cc2aac18961fdb39685b3e617c20d40a67cc5c64134a1fd92d648321289f308010bec87f6416b221a4a47cd3de42f460ba32bbc99364147a224b0efe8c3429ef3175b39ec8afc2aef3164905d19d5e4fb721dfd04fe87c94114a25150f228247c2c4a5d79854e834245d820848babcc2004147a1e9b0bcd9e5e61b16164b0f9582bac2bd60a4b0bec87f643e320b81373cc5a84e771))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x396504e95c07618021e490b20879042ee21fc904278793c1a4a2435042459fb619760926a3f6c2004beda40ed2d36826c43d624ced056882344d8da2fa524f68288c53e60a3d16aa8236c1702084b06558926293db080105d18ba6c11b60b81042585b0445d16eed85c385e1c3e760cbb04d387bec182e74e4ad76c2e8c2f460c231fd25cbb62c920ba30bd1834e43e7217391a318325299db0c3b051d858ec1b16178b0425824ac3e56172b0fc58366c5f4a622ca076c332ccaea6cb4afb6d8db46a720c3b0b1d824ec1b16084b0b258332c3f16082b04d8959b43d61636db65a826c43d62756d17d297364ab71756d86cd85e6c1096164b0fe58292cacd9696db8e485f642eb22d54a8b6c30ec2c760d8b042587cac3f160d9b17d295d22acdb08010b2487a442d222dd4ad36c7ac4d4db16491ae087d44d8da2fa51b329f1b653d239c10ee45b1b61002164906cd85e6c1096164b0fe58292c3b9239c105c05c1b613621eb10f4885a4457a97fad8b5d97eb63c9209fb05d39cca43eb957ad8fe39b4a2cf5b203905d351eb6f252692d38d685aec3f8e74acb9d6c5cec157615bb125787cec2d761dbb0af38285c14ce4b58b2d6c574c19161f0b0bd9566b62d763dceb4d6c7d7448220b0cb8d6c2aec43d216bb04fd8285cc5d23490b756df2b41a9a4aad046e55ab6134a1f050ae187f64577a165ab556c589414914aad8b5a82a743dea092d0fea9be62f95b17d50b5a87bd2d95b09250524532b62faa2d12ba56c300411ba0bf50efa87f54106a756905de522b613621eb10bd1820949e5a632cbf96d62a4157616bb349653cb62c9225890568958b43b921fa504398270c1a527fcd2a9685f62c65b16490bec87f642cf2173905e8825241721552d864a87f6415b20c45054282e62d25b09fb05d38285ca9ca3490b096c205c3c2e1f3b0edd8269c3bf63a18bb16c79641689562d85c1893542bd637ab06c58788c60c54a2db11483002e45b16bb3ce6548b613f669ccb116de0b43fb1422d8bbc879e46f420899041c530b610020b2124e4968a2c85b0c992914510b610223476bc16c2004136271c92ba494e642d820cdd05cc500b6bb320800bfe6c77142f8a0ad935e653f369bf277cd8b9d82aec3e7616bb04d3827ecaeb16bcd85cc82f62979b099323645cf361002098b0f4d93b32879b162b0fb58aa4abb9b2b9906bd5b7362cda4dcd84ae9d73657320ba6aae6c300418e217a10bc45e7362cda2500ace6cc8643cf569cd85d395d62939b08651e3c5c736153a0d2ca8e6c79242ba60ca5055282552bd9b081d0ff1877329d9b0a3d045a82e02ad9b0ca105c059b36b99a3c5905e587f2c1b16084b0af585d6c1b3667c0a166c5c2c9e2a4314ae66d99343d616ccdaa0885b0c573574cd8af582fac6f560d8b042587a6c187608db14f95c336100216f5057a8575444717f4da78a9f454c9b20a3ca7a6d8b24ff91774d8b9a828f2ae9b08010b2487ffc19020a810b40828442c221e110488834441392169706cb82d5c19ae17d7061b878dc2e6e1601058082d2411921ff92a26585362ca25c4ca0a6c35ac16d60d8b0bc585d6c13360a3b1c055993619960acb0b658c2941b16084b0b2587a6c17d60adb199d5f1363cf65c4d8b18821c2d89b0cdd0fde976541645544da7da85984a7ea1de923c6822b42e1608252c8094e346b6e6b8d0fd98315caf1a2333064b55e362dc2096d0f6b51e362e1665f53cc68d1dad71b0d590b1189c341745538dbcda96404f41a3c230fcb8362c180a1fab0f4d8315c6f420d78bcc6c7ffc138a08552306828f43d36099b06cd8362c2f16084b0f258332c3ed6171b0bad8776c10d609eb0b0d85a6c1ab615db0b1d85e8c174635b73786822cc2de6608d28468325c15c209250b2b990643d59508d99d997832c11b16e106568325c5b5615d6b786c774cf41a1673043987e5c2ea6530d0b70832b4192e346b0aeb54c363ffe590d0f70858942d6209570b0a832d4193a0c8d0591879643cf1590d857082ab415120c9711598364c192a1765062b578362ba608b316b482bcc18ae34730bd9518363dfa4a0cbd06c5e94f45209c31dbe528362ba61f090b128249412ae16570bac87a4cbfea16e1064b8ceccdfea0d8b0ae5835ac18b60c3b35fa87ecc2f66099d1f4d57fd662ee1ed6b7fac7cac14b6175b0eed89f8c2f4617530b8c88dead7eb08b304728308ccf3153f5866e85ef4ddea0c970b7087b5c3bd2096d22fa997d614aa3d3ea2fac2374f2520bbd06008878cee520a9d19788bb041a8209090fc45bbd62e620be927ba822b42e16082510138892418ae0a05217a8c2cc680225e6a17ac5e8c2eb61f5b046d8362c2f16084b0f758286c2f560beb0bed94dd4104a202706698d65c57120ae311598315a9eeb647531ba85e8c3eb6178b0bd594dd46d6a797539bac894c68015375844c82ae2c6eb090b058a8d4e4f2ea0c3b1b5a8362c175616b8b2bac362c18763538bcbac2374750216bb0fe38319c177a170b0bd187d6c11b6178b04258216c129617db1c6c82714f8ea09250b2b8a15c153216e305ba825f2f8eb1ed70f708cdd42faa15d705568f822c8eb1ec30fcb8dad42ca20a710f3d82dec3e7609bb040b85e9c680223190fae53ed6104a170b36ca87b5cd96a2a11064b82fa4eb6a63b5045697552c76b6f950bd18236c10960cab0bed886a2eb6b453524da8abf42fb279b59adb877f42ffa3662a4dac22b489aa0ac3245a87e54680208170b0b92d543e7609bb062b85a1c150e5f5915d2858e43d361f9706c5856e43e560b190fec5b2d619960acb0b658362c1096164b0f4d832ac15b626d4a45ac5cc48a6a493505ca98cd43f2e773506c587cace66977358f4d97d6418ae4b550b188594479463c3904385ccd63fb20b19257258cd613865dd50bec87f642e320b391189990d42eb23172a29acdad4140a0c57349acae94beb149358ae99e7543f2e09c32eea85f643fb21719059c8595cc86a175b06c587a6c187639d3051e822cc18ae1759057992d5412ae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6142ade1c79242ba608710528878a44ee62958a1e1c20043daa0ae306698776c3fb60d8b062587a6c155617eb28c185f6451ca0cf4a8e1d0b64109608db0b1d88a2419a61ddb0fed8362c18961e9b1e325eb0e10021ddb0fed9730c1b160c4b34c182e0285872a09152c83592b9871ddb0fed8362c18961e9b05559c10c147978c386af9dd0ab1870a3d1bd0835643d4627c9049c89f8a81870b5d06ce878a414a24842a7a1d6d0c8e857743b3a196d0c7b6967439eda91d0e149623c91bd256d0e13160a4b06c58592c2eb61ddb0bcd8234c19a63be30fde8a522ea8708010f8c8226463014543853294c42f2871e490ae9829749e0549438f24828c4fa066143a421878a2828708010b2485c2ce5a231c90eed820ec62d20d8b0b258262c17961dcb14c485a24135a4a03053f5f10e18e20a71042882944e8870c0112b987922c8870b850f0f5110e110e0b8731015610e56121dc305865210e2c3a2e58b821c7d642fb150438b2a8d004b39a0870bfc1c5ad41a595f83a2de822eadf0708430efa53e0e2d6a0b8cbbc1dc0a4e9595783bfd682aeacf070a511ba851e0e10861ef4bdc1d28b444a55b83860082374182e4b55065d87864123217872c325760e3fda0a6d0bea8273473523490b2c1c7f1c995945838fc682e3410ea0ca2b4c1c7a6c155617eb28c1c200449321fd90bec828f43b821ffd067a5da0e2ca21fc2ab41c2d942eca3629058482b3ab5071631067c821c4152a0a511d3158a0e3c921f5d1b5190272b9071f2d04268202c12060ca2aa41c79243eba346904d385e9c3e7609bb0b7d82dec18e20a710be88ee22be070c012281823729e07161d050e878a42f660be51b048d8a2b60708010b5c85b04197173038b2882194137163038538831c4fa07083112a95740e2f5a37c0b681c79242ba617ad1a895540e1a822b01053d5140e2c321e19048c85d3c1a9e165120819480c2df541038f24985343cf6097b0f9d832ec170e1e8704dc82a542cca227d067c5280e15e20cf111645480e3e767c4cb101c28e419f1420384d285c64abfa230113f1930b4120954038bb29d8b2c80724132201cc8d4faf9780384c58292c1b16164b0f9585e6c3fb217d9054c8bbcabffb1dfb1b51876ec3c2e3400abfed7ef4e17967fd8f248574c13f60ba711e082bb42dda1e5ca9fec300417ea1df5041a8a5dabbfb2f1314998b18ccb7a3372aafec7b8c134a171906425e7f610021e590eec8973c11823980a8fec3004855208dca0fec7cec134e37c0af7ec79dce35a6d9d26ce932b42d760b270f5396bf61a9a2777257ec300411ba33750b018280c106a347d0b965b3f62c9217250f928229412be4cad0b2f9f9f4176e34770b1282494123e1def0f7195df43d261759157a87912aefb697d36be9f5f43e5608ab06c585e2c3d36096b051e82a6419097d7d8bec82d64ee216d7d84c58292c1b16164b0f9585d6c2f362a550fec5a5f6646a1e6104c5964441b161e6b06425f9f62e62727d21e6917242b5e0d8b062587a6c19b64cd904b782814b8f9727d8f24859442c0a0a712e6a931f2b8fb34d325aa8f28a98fb34f105e48eca2a8fb09f50fea911f6177a0a032cde561f6582a3c593e8894e62e0fb3c5931b6541f618020c491078824247c315fbd98048fd849d3a6a6d1e4655ef618021e490bbd823ec3e7616bb0b7d835eca77b0a7106388294410a23a00aedec31c43f420d40a6dec334c11c60ae32c80596f62c3a1f5ca2dec32ec2d4e59bd854e90022d37b1e9b061d8a7cae37b44bd191a9ca7413160b8b0fc58292c1b16178b04258592c14b6175b0eed8356c2c76179b1a9c8be94174617a314f994874997b082536268dcbcaaca15c2a25ec360ce17a08af066f82ffca27970bd8b858209481da643d1e2c826c43d6247ed259e85d6c11b60d8b04258262c1956793ca59ec2e8c2f466b6516aa9e4f43e560aab06c58312c3d36095b0fed9b1341479793d840088c046f5e493d8b60822841701513dafee823742ba616430fa18330c3dde170b06c18209481da643d1e2c87ac48fda5f6d05a896d7414de1e9f06028589413ca1ef9124a82e1ac87b0bcb0fe5820ac1b16084b0b2587cac2eb61f8b06cd824ecbbb95fddb2ee82f2c3f96082b06c58212c2c961f2b0bad87e2c1b36093b04128360cbbba1e4319ca577766a720ba30bd18a35479aa29ceb2eecf164f2ba1e490ae985c2c1b06082523f6903b413621eb1064882d44b6ba6cdd057685bb413da0c9f04ae858941b4e0ba7065d85aec144e3281041a87832d9bb0c0136ce9c6b42d760c7b0fe38319c79ee0855052a85a542c4a6eed0f3793d741a8232f113bb53d763c4209b524f6827d4104635bd118456d76d2da62590f95832ac15560d8b04258312c12b608db0fed82e8c2f466c4d35b2828f2f2bb15dd0b858360c104a3ea50bad8236c15b60d8b04258592c13160b2b065585b2cd7325398bd2edbe742c8609370fc7822bc19be0d3f0bbf82ffc2e163ea538d685d6c15b658a906c58592ce53a4d9d05e585b2c11063c590f5887d44104a2254b7cedaa74cd3a3c59274e9ae72cf3b16bb23cec2e9c142e34011e515ae762c921eb11ae087d443b926c6d1ce08aacc53d16d9d850b9ba729b3b47ad38d68d004102e0a170f9d85aec2f8e0c673a565c67613ea17c70fe387cec2d760817374ecd004d2594e9d991a8292c686a30e0b34ec332c60120d8b0f4d8aacad53b1fcb324e8fd82e53b170b1f52912742eb5429d8bad82b6c1b16164b05e585b2c78b2706cb24ece2245565449d86c58262c6469589d8b9d82aec3e7616bb04d3827ec4f81409d95e085d72fe3b1e27049387cec197609a7060b8f28ace3b30090f58859246b821f5136368be947ec27c6cb18ec7924646a176104c587e2c14960d8b04258592c1a960ccb0bad87f2c2c76179b1e2c8d4e45f4a30e115cd8ba6c2e9e08231b519887416a20d310b58878a412520b91290ed6bb46831621d8b7c87a542bf17c1d8ee285f141aae1e5739ac8237418ce0be71ee79c0a410a6) (ReplayFast.packedGroup 6 0x8910614828a43d2e17570feb834dc116e50433805877e4140a1605052b8215cfca664531a9c82a8c9e8651c327bc9eb0c19a61fad054e9fc742eba0b8d0fc68269c2f6a08230f9d87a8c3ece08731cdb8328ae01708710f3d82dec3e7609bb040b85e9c75354ff38ffc9cfcaefe7098b05258362c2c961ddb0bcd8334c756632a8b9f9c79242ba678f3057685bb413da092f061f87dfc156616b3367982d74b3e709a706d387cec1976173b0f1387d9c144e17673b79937e4f36576f3846e82a8c140a16053979878341a1a0cfd0fe15cbce18020aa30428876c48b060d40ae79ccbcc1a816cf38b2a953ccf36664f2aa79d13ccc9e71fad04ae513cec42609a6bc79d0dcc164a09cf0bcf8237c2dbe60f3abb991dca81e708dd0b4e82e4c125a1ed30b018a3daaee74df90fd69c6b28ee773730b2a85e5410aa1fad3fc95cdcea32640b31a008ea6a86e753530485836543f2a0a550b2a85a2c11160a8b333985984bce6080f3c615c5ce102e3d190f9d879ec2ef655ccaf39d02cc640277430bc78293c680166738ae999d4cc8e60cf704078783c2f1e0a4f0bd98205c142e5c738f9d85aec3cf60abb26fc98c0ac8e71e490ae995ccc9c667eb30b528573c9e8661b30f2f96c8c11a60cd3354985d8c11c60bef0fd69cecc12f60cbb0f2382e12e7670c7115d1858c42e760d6f0f9d9914c2ef608b3062485a4c1a120d1ebcd9c269c2f4e1f3b04dd85cec16f62ba2b0d9c7fb4153a6dccbf59c23748d6615bd3181835ec2d7608fb146651ace11ba15d320598d0043d7a17430fa18230c3c7a63030f3d825ec1af61f3b065d85aec2df61e2705e38289cf39a7ed30b068b7d4166940b3840b8785c3e761dbb0f3d877ec9cc5573386008792411ba15d30faa8235419aa085f059f832fc1a7a17b3040b8305c3c2e1f3b065d876ec184e0b670493877ecfc66161d0b2e878a414620b8cbf19c2a8c3c1a76830b06538ce9e8654d306008792411ba15d305f099f4c9bf21619068c832bc135e0b3d1df485ecc102e1e170f9d876ec17f608e70efd87eb4ffa61fed157083674dcc61e28bfe9c5c4c185e0d852d918233cafa76a93066959f4e11ba15d30b9d822ec15761f3b065d85aec2c8e1dc7061387c9c134e092704fd8285cb5a617b30ba187d0c11861e3d3f6985834ada6166d059a5fb4e3c92161d0b2e878a414621f8cab69c792412ba0d0d06ce8ee22b5a708dd0ae98798c1ac60b630fd69734c3fda15ccae69c59fcb6460cd335499910aa9a71e490ae985a942b9e4df90b9d87cec2c8e09a70fd68e0843cbe5b2306699aa4c2ec60b8505f759d4e3c5e0d5f041f8c804142e16bb055d92592a6a765530f178357c107e0b7f067f87eb4e35a6e5326315954ef3261fad34a98203cfca56953860082374d4a64152a8a9c592c144627a4a0a9dd94cfca73db52f29c5c2c9e856e538bca82154ff257653867b9ba4aaca70d2318708e31ce19a318d1a9c5a94e11aa0cd5059f832fcbb2562538bec87f6464c20d593aa1964441a9e730304675914e1876163b06c58212c3e5615eb06cd9460c78116053850296a0a80a7589d0f245fe4e3c9271ad2ffe883c49bf20a5125cc878a28f2717d90fec8c9841ab27542a5c9c2bd4e19a774ca9c9cad8475e22890a1c9c29c446325482aec9d9e0c3c925ffd3f8e878a414620d9d05c65e64e2e164f433a495a64e161a08fd1d785c64e126a1dcca8c9c269c2f4e1f3b04dd82decf8856e938400859243ce2097106b882dc42f1e0a4f34745aa4eb2b216e306718e0cc75a621130f518362c3fb20a5b1c995d24e9826080f0ae78217c3f5a4d130ff687d74134e0ba70bd387e9c3e7616bb04dd876ec2e7608fb05bd8571c9bf26d1328e6829c4124a16250b2882fbc1a3e47630ed75b44e10aa0a48a689c797c84264a130502858141ade1daf2d9182a744a7208d3066985d7411c609a705d3822cc3e7616bb0b4985cec11f60d1f26fc889ba942751cd360982b1cc4272b0126fc5084e124a0bef2d918f7d2d82732cd28e65304e11ba75e30b5e87af43f5a6013042a97eb4902716bb055d823eca1456013abc19318a80271fed0fae8269c1b4e0ba70bd387cec197616bb04dd85cec144e0b7b26fc858341a1a79cd049a8294410aa744306385d78e180208dd2e31859b43fda1f5d04d38369c174e17a70f9d832ec2d7609bb0b9d85bec170e0b470bfd8791c144e08a70bb3823ec16f646633b31858643c320919068c833dc135e7b630f4a85e5410aa0a050b0285d3c1a9e51c33d618234c19a60c930bb1833141b0a0acf046791d8e482644f8bdb1d398cc2c65a830ba79470cf5860cd30bb182a7492c60a5106548fb842f0a5e5906a78233c15e6253919545258e3c9271638f149458e2c120848b0b1c5a54172a09891b149b98e14a20ca8a731c8ea43c917663a6fc9e73410aa34d2a331c300411ba1f55066a82b541a7a160d0f0687b342ca23af0ae31dc68c3f5a4862a631d37e4e8c71e49153d98c0c7d36161d0f3d8367478614863afd685aec157609470f5393e8c19ee1e0f2ad153e8e8f460bdf2c5196c8c713147a3860082374cb467ac3066985d8ceb461ee32ad1858641a3208cf049285e12eb470c2f2ad1d37e45b6d65a3a1e19470c185e167f0477937e4bbf971a38bca82154140a1fad2fd685aec157608fb04a387a9cc14647233d618234c19a60c930bb19628c99461ee30617859fc9bf2507ca651c300411ba50a30b0c834641b0a08ceac51c300411ba08d5056a88492a1474df905245828e100216490f38825c41ae20b71067b8783c149e7ce8a391d0f0ca38608eead91d0f0cf5856b238f249a08cc60634d31129879ec12f60b7b0f9d832ec137616fb04438789c10ce171705dd85fec3d0e08c704e39250c81861e49046e8574c14ba0a1d0b0e9e50c2f661e290b1c87f946c52288914fa82e24177a0851216182552984708010f4d85e6c1b16164b0f958292c481168238f24937e41b12173b055d87cec2d761e7b05fd8269c13f60a172de1828c42b62))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc01046e85cc493364edb04a0878641a320cf704e7878bc115e1eaf0fc082cf4197a1fcf041287fe4102272bb1d4085aec3f8e096705518e3641a4a6edab95dc20043d2a1795042a828142c0a174f06a79476ca076633b0f0a8d4e418760a3b0b1d878ec4a720d8b0bc58212c18961f2b0f35821ac3f160a6b06cd836ac87b61e5913f187c646b56422cb19dd60ec2e32723b266c914ec159e483b05248a05452e9453b8bb2879644fc61f2b06558362c10961fab059d8786c94760d230f518973c12f21ec3110c87c34147a099305f9528ee3ffe1e4cb91dc7a6c1736179b06c58312c2c961f2b0f35859ac149627e30fec8796487b5583b84679c0ec5869483b85049276ae07720f536ce540ee2eb61f5b046d8362c2f16084b04c5831ac3d36096b06558b19487b617650f2c89f8c3e321719174a50f6e10020acf12499276c141269db0b8c826944fc6088504ac92722d3b726e504675276e1892339904625476e1546522d0b5d87f1c12ce6edb84219e4029db71649396d85b243d921e0f05c78313c104a1ff937495cb6e180208dd392d9a36c3eaa08d5366dc777c102209f5141c8209c10aa78db84dd833ec149168dbaefc8271410aa535b332d8ea042d760abb0fe3830048726465b2a4159d6e3eba175d040e8bf62b6b717d90fec82d642eb25910a9adc317c137e0abf0b858b6dc2cc21ff9040093d0c2c4a09250f8f9daac3fdd695b8fc58d784efe5715b8fc99ceb2a2b71f6f050296c6a82b7175b046d8362c10961e9b06558b192acb75cd927bc5996eef9a4a2ca32dc5874141a08511a78976f413e9725b84318318c14c608bf0edf910b4138a08550ffc94e6c2cc233b31d4085aec11f61625165a85c2c16a609ef05ed8f1cc2f16175d0fae82c6c2bda5b9b39c5829fab7371f4d0b6a87e24145a2838a9cdc20042e160b530eed87f6c1b160c4b04c582aac124a16250b0f9c86c133d699b90f1928b293371fff053a92c6c3f460863063182cdc3e6e0c4f0b2787abc3dbe08bf057f85ffc2bfe0be9378d877e42c0a22150b379c26c1002170b041282d4c3bb61fdb06c58312c13160aab14d25c26e7b6a098b06c58776c2e160b52af8dd3f3471b16f1ba4c58295468020a170b5d82aec9bf27172ad8ddc6b4bbf96b1b8b2890e4a96371fff3ef58590c3c860b430b1b824dc171e1f8f04578337c1a7e177f05ff82b742bba1eff05f487fe4a4362c150b779262c68020a170b5d82aec9bf230b2a30dc2004124a1625050f85a7ce43766ab0fec5486e10f2170b3e0d5086eeb16498abe0dc8a642eb61f5b046d8362c2f16084b04c585eac195617db1eda9afac18de160504128334c2ec63c090fec82c6419320a1f0492821942ca22310b5f5d4fac78120a15120a54fae3e325b03048a87f62fbd71fff25c5827fc3bfe0c37051b8263c1b1e0b2f05af85d7c2c7e1e7f04bf87fe4fcd60a050b0282bbc10de5aeb0f8a8d4e42c76377b322956bae104a6b6b1eda82d8413160b8b0fc58292c51420d8b0bc58212c2c960c4d06ba87cac17561f9b0bad87d2c10d6163b0bcd9630c3d8608992b1487a8c4fc60923063c822cc14e60cb8b5b5c94e49e8651c33d618334c11a66a2b0bec87f6464c217fd3aa1555ae100216491c318f5e411661ea90ae8829e419421ea325e68fe92fcd75cab0b85926ac2bd2586b054a87ffce4d60c1f0fe29a9ae9e864a6b9eda996aae4d71fff05328219418ca086f223582a7c178a73ab27a18f6d489f1446b8f2491aac2ba5586b8fff820949e863db53181835ec2d7665ab060f956ac3ffe0a9f39d588c049f320b193d61941642ec60cd2b9d5c7cac15560d8b062587f6c19a608d30f4985a4c522555ab86848f1f2cb576f0b22d5c2aac42260c4b06718d5d2935708010fff827149e8609250b128307c153e3db53b55c904c460266abb21685f628d5763032059879ec2f661f3b0b7d8281c3c520a3105049c92ab9571fff0b309492c15de7d8b04129b0ac3ffe64531a9c857a49bf2173b0f9d8591c158e712b2d95824942c4a0c1f054f8904c3cb217d8ad95d8cac12a96b2b8fce858243cd1732b8b28859944e21632b8fff93d0ca3867ac306698234cd5266a2b060f8b1943fb20865261187c6410dd712b8fff87e5414aa4f4328e19eb0c19a608d30bb19aa4c183e6a2b0fec82c6410896a2b8f95832ac1b16084b0f4d8236c77c63553051e5b0ae16ca0a950b4a826541b2a64531a9c9ad2c3ffe4df90b9d82aec3d7615bb0f9d85aec13761dbb0f3d82fec2c8e0c2704738245c142e271105238299c10e2092905a89672c9e8651c33d618334cd5260c1f3590832a2b39708dd0ae99bd2c177a1efd2660820042c921fff05798779411660a9f0f2c85f643e5608ab06558362c2f16084b05e587aac3f561e9b1d9a82d2c2f56085b047587724845a0a3d04e185e944202309304c887b046c2a09e304be5bd2e11ba15d30b1e96d2c2f660a0b0636892bab6970b1d2c215ad2e10021e490fff8594414a2086f26fc82aec2d7609fb0f1482aa42bca4a01054f87ecc3cb208b30bec8248c3e560cab06c58212c2e960c5b1ebc8236c2ba21ea30500832843d864bcd120a5c92e18ba1e68a925c58c42bd21e4926fc827842e7608bb055d87cec197616bb0f3d8581c3e0e178704fd8321c10e216510528828e43c52445905f287c8c19f209d905049ae2ab71765ad04aa5ae2e3f3a1e68a5c5c2fa4a715738b97698574aa717082528c558e2e2d760ba72e815f62e189a74cd2b2985cd415e9758b8bca9fe4aab170c01046e8235419aa5d92acc5c30042f4234b0a4c5dac8ce35a4c62a8c5dea2c1422169706cb82d5c19ae17d70f1b85cdcc1e5668b8b2a902cc68017a8b860087924da164ff30b3885dc43f920829060785a3c109e1e4f0b8587eb43ff24f431eda91e742d7608fb0424824942c4a0bf70ffb8904cde172dd33d6195f4aee17088f23ce87fb4153a16bb065387a9c18ce09cd1104878d41779430b869282122fa17084933ce823eada170c010f2482c442e22) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2b0f4d834ac11b616ab0bd19965c19ba0c7d05ec8228415b16597966a8f1ba8b2f164924cb85b243d926e92a4cbdb25c832e0abf30cbddf34b15141978b8596c5afd2f080105e585f2c3f960d8b0bc58212c2bd6175b04f58366c15ea4b9305d1857f419420ab4be4bc5bd4b00e0af4b64bc5c2cce2d4c978400859242e920c5f326c9ab9cedce0d8b04c59a7ec99ce0cab0b558212c2c960acb0ff5826c43d8216f4b38bd5ff4b62e7f2d062f56c5ec9b25d7b278a9eb0c87cd5317859985ccce6ce7f2d04df5745e68ee09c5042a85894124a52170f218250c1666173305c782b741aee169f04d185d6c3eb608db056d8362c2f16084b0b258262c17960d2b065585b2cfa215217ac0b82edc196e16770adb85c2c9e864a6b36ce831dc2d761fc72f7e5605e2e1608010b249779c9fce1e7104b8835c416e216c9347453f9edb3a16bb0fe396d9cd9fa1def062f85b84c9b25d7b278a92a9c87cf0a3d263d8234abbcf1f3306478227c103e48c10eed87f6c1b160c4b04c582aac880571e78fb5823ac1b16084b04c587a6c1956323516325db9e1a960ccb0f95857ac136235af05c85ab9e472a4ce704c58362c3e5615eb0fec82bd411327c7aa673c2004d3f60b81065585aac1096164b056587fac7c1970e7a0738c8d4c87a707ca073c262c3f160a4b15cd8362c1096164b0bad858ec2f36521cadb3c5c2cc6f657fca5b3de974e37973678f218250c171e0d7704d185d6c11b60adb1bc68362c1096164b0fb082f2c17d616cb1d4385bd2a2cf35a10b70990f478b27f4d207697db499da3538ab33c5c2c5b156667a91685aec157617bb047d82c1c188e09470fe382c9c194e1ea706338259c3ff2752705db832dc10ee1eb70b3b835dcf94e0c7731418369c19761767335385984104a76a70adb82494cb4e0a7706008212413420d410be085c2c9e865b23066985d8c2f0a0d0905825969e18021fed0424826841a82719305e085f043f820b1334d68342475e2086512005da9e2e16695b32d559a9ed55a6cad0edb856dc2b8a42a6a553c7f6cf5860c4b05558b74a854f170b35355f29eb152170b041293d0cf14d74a786a6966f4a3fa0a0313bb5e29e180208dd23d6932b414ee0d4d257e82ef43faa1f7d04fa876d41a8247273656856da8e4f45ab0f718334c3bb60bdb06c585e2c18d61e9b04b59080c136e09510b105d49e2c9a66272c93833dc3c5e6a26ac93df89cc24e6a27041f9449eb1520abeb093c783cb1520b0ebf13daeec104a7627261382afaec4f6a2705c79ba4acc4f09cf0bcf8317cb1524c26b513dd09c2cc26bbb3e13822bc104a6c26be13c2094b98e6c27af298c8d2984f774729fe5d09e9d8e08950b0a834542e2a3c59306082f2c3f960d8b042587cac2eb60d9b114c87f642fb20cd30469859f42ffa0a3cade3c300411ba15d334e38235419aa17ef0bb79fc74c50609a70f9d8205c8a8617b304ce8228c1b1969c7b7d487c7cbffa628335568369c197617fb0bb393a1a9d8f6d4704e282e541a4a162504929e31cf98e08af046782b3cf006170b2ea35f31ed98e5cc7b7a3826fad98f170b2ffe98a0c1b4e0cbb0bfd9fd1af18f0c01046e82a8c3eaa08d5069e822f48f061ddebfa3d5d1c3fde6f47ac5491eb4ee8f4cad2d7e55d1eb68e58a924439751c3e3d5b478600879243f1216090f148587419521e511a3e5751ee7567d7cb6a3c300411ba0aa333c387d5411aa0cd50ede834fc2f020d3d045e8777c3dea7f1d2ffe98a0c1b4e0843065d85fecd08e7a478f2482124c48e1e2906ce87ea417196247849485874eb0e0baf042c8b0e43f6645430bf7945b46a725b8704595a11e3c921dc50be285c7c2fde08490504878a42c3a7587042c9150c58716787bf43822bc104a5586adc3c5924134a17190fec8a35419561dc9042585b9453796d878504857941189758786a89a41aab0f170b27a182124930e0d0905675a61e18ca3c78a4c3dceacfafa61070467927341a9d7e87b243826fcb1523476a743c30043c92528705e087f04ea0e084929c982824678269aca943db41c18016287861d858ec1b16084b0f9587e2cff75748784d285c64820d6487b84387e2c1096163b1a9c9221e104a4f42b843cd1dcb15236a3314185c2c104a0da7065d85fece20e17af3e8382c143e3e73ab3ebe87f643fde0b19043282612fa0f0c013a839b41e1a821e0904245d41e18021e4905e08212414121e293483c58742cca0ca8b883d841c40421f1eb083dceac89f14107864a8ed5469a95e0784318318c12660d33062787abc117e1777040282094a80d4a078eed82f6c2fb60d8b0bc58212c2cb60acb046d9c1b4e1f55407bc0387d4c893a1ddabc03dbdeca7f558078400826c4d0f61eb0b803c200411960acb0fe58796c16b608db04d887ac47542566d0ae18268c631e0b2305c094324bf7553fbaa7d957eca45a164d0b5d876fc11f67f2d0524557eeedf608950b0a83454c1821f52b4fdc20043fb217d92f7d82b2c10960beb206c57bee100209b1249e87ac2edf77afb05558312c3fb61f52bd7dc20043fb217d9217d82e0411426cfb0f5850bee100216c104d89b3ee1596084b0bed87d4aa9f7098b06c58776c3ea578fb8bc58212c2cb608db387dc570c2f4550fb86008350465021e0906d082312def7162504928267c2c3e1f530eed87f6c1b160c4b04c582aacfaf9537bb8149bab2c6f74f43191a50dee8f5a79293814575ee13160a4b06c58592c2bd6175b0bcd99f02f2f70a4b174d9b334a2a5497bb8ad8ff3ae2f73c5905e587f2c10560d8b04258592c2eb60d9b049d8e02accf769bd05d1519ee2d12647b0f44569ee3e761f26b53dc319c17ce7868b93dc5aeca4f709fb05d38285cda057c7b851e9cf343ffa3968a63dc27f42ffa77c905d1591ee100209b10f5882b044831687b8f6095b3290f70bcb0fe58362c10961f2b3fddc366cff315fbb8b2487724152239c106588293417a147bb852685b4460121eb0b5ddc300411ba1f55046a827d43bbd43bb845182be2fb77) (ReplayFast.packedGroup 6 0x626f27a683014e4df1faf2e6c9ea92c4df08010b1282494113e081f2dad9e00c3e5608ab065585aacb2b20d8b0bc58212c2c9617a305d187bac12b60b4b04b58596c15961feb32578288c153216e32e6c90e3c3d620ab1068a82e4415821e84b6d7d6f3c2cee16e11a3b85894124a089f040f96d6cf0061f2b045582aac2d56595906c585e2c1896164b0bd182e8c3d561fab0f758256c2cb61fdb0ff5992bc19ba5cd9362690e3c10721e590bb2879e2c95f15c30f1c9ea92f15f41cf065694f3cb79e0a7737978292411f616bb05d388e02de5f16250492876dc2b6e672fb4179b8bc2eea1e7504ba98a1cb6b61f2b045582aac1b16178b06258316c10b61fdb28979e63c153216e304be85d4c2d86277ca897c7a4c2eb2175304018338c60956e2fb5178f6d413160b8b18708ae6c5d3640e730275a8bec50e78032cac85e8c17466b653dc787cac1556798f06c58312c3d36095b0fed8b584d899682f86269d334f2f63db52cac85e8c1746667b3ee79ad941b166bcf047a59f3e2f2a0855283e5ef3e879e7462ade7d0f3c5b6d6bcf8f9587cd4b2221fd8a9e7c5b842c9a57fca1e7c215468ed7dcf840085e8c1746667b043e8288c1b16798f057598e3c3fb169cf8f1c9596cb9b27ba53d525873e574a4cd8a0e7c595468020cad33678894cdd1e16e12bfe59b3e2c9a225337475eb3e157e09bf32fa92b3e68ee08550b4a85894124a1f1f0ff79a93c5b6e0c7728b698a0c134e1f3b040b85c5cd69e780321479f5f4192616930f49832ac1166798f042582a742d8608db2da7cccbc3d456b4f8fff8c8d41162098b0fc58362c10961e6b0fb585c6c3bb61fcb0f5699064639e277caca7c79642eca71e72b278c8d43e6208b105c58b4042f1608b304358a402ac9f7803243d90a3c78b2169336805a93e989e4e0f3cbd831dca2b60d2305d185d6ced1e08daa627d513c5b6e0c76aa27d7ef4affa70e70bb08c8d49c02098b05c58ae6cc09f0d8b0bc58296c3bb60d5b265e53e3e2ba633b328c99520c8f1f36f30bae5ee3e3fb217d905ac96442971f6beb063785814d635638f8ee082f52871f798f18c7821f448ee08f4a6c7c262c5d362d5506c5877f458d1798f8f95832ac1b16084b0f4d8236c45320a3ca0c7c7f649d1e17d8af47c5aecaf596e8fb947829da9d1f7c2904005da3e1b16084b0fd587a6c195679fd3fcc5aa3e2caa7374a547c3374cbd1728f852a8d004e45a0a16a147de00cfafa487b0f95832ac15563c5906c58212c18961e9b04758236c3fb61753067185b8c11665cb9047287a8cad5a0c94ab87c2374153a175d04d382e9c3e7616bb069382a9c10ce1fc73a535f43ef21e650f1a008205c3e7617c726565943eb0d2450f8b5d9960af21f08dd0b5a9c674db3a4d9d0bbe85aec164e1ea706338353488f94e0f85269e5ec646a57fcb307d34dc12160d950fca829542caa34010b4582a2c77d20817060b8285c3c2e1f3b065d85aec3b76177b05fd85f1c3cce08e70ba382aec3bf676772c7b820142c9a39cf0600823742cc278c730fb858643c320d19067b8273c3c5e08af0f5782cf4104a4f433cfb82b3c1a1208c4bcfbdceac89f27d7d06a78233c8d6e39f4b0fbd849c9dee6ef72c54876faddef51273b7b53bdeb15209bebb7bd62a418be082527a1830043c92084904d0835042f820bc1327b858743c520a09120087c7cba8e1feeb27bc792455c20ca91810563def96e60f7067b832dc8f6e2252b07bc7fe4feed40f7b95b82372feef57770f5b9266c3f9e08111c6c55dde739e7d7729bb9addc2cee7576b5bbd266c945a0abf26bb54dde2eee499b2516876fafaef0d7724cd928b4137d4d77a6fc9d5de18020bb72c54831dc104a4f432535856dcdcee0d410be082f0448022829162c5b9de180209a104245d9de90ee08630631878cc12660d33062787abc117e16dd05e982d4c3bb60d8b04c582f2cf0ee177724cd95adc3b7d787784028f164646a4a06a43bc5924d76e16c90f64833dc3c1e0b8f2974859848f6e08052f9b9849a8f6f0cb724cd928b4161d6bb7bcdb878bc107e0d7f36db859dc93367b83055f5b6de100a5eb7055f8e73c2cc2082520cb5e6decd6e17330457834fcdd6e173104029cd9c137e5eb7ac548e73add6f0d7724cd826fcad6f4a2d1c6c59ade3ff252b6a35bc79243fda2ae106ce93e043c5172b785be85c4aa56f7b37279b9b2dcf96f087724cd9e31ad96f50b70f5b9266c3f9e5b830ba78cfd41022082526de8a5cc185d50b79ce785984b1526f372f9bc209485996f37a6fc831da9e6f09cf0bcf82edc93367b83062f5ecdefa6e09cf0bcf8e73c2cc258a9062f82094b62d7d37b69b82094aff96d378b308e73a9a6f0c01046e9f6ec3e125e0733339b0dca2ae1e19048c833dc139e1e2f045787adc100a5637377698c72ac6f6eed3e1b8e024caae664d3366975ec2e9e0b513f4b9375cc4397c378fe79e974e1796c378600823743eaa08d5066a8783c2f3e083f069f821dc100a7f1d1b519b674c50616bb04d38369c3f8e1f3b065d8205c144e65d739eb9075c3bbd73d7b2ab99934cd9a5d7b05a89fa5c2f1a4dd79e2c8208c6f567c96b2ebc5984d77636611acd8ba6c158608230b0698ba41b1941d7b8ce9e9742cc270bcb76bd435cc8ae717b040091eec3d6208d105689b1b4b1ae0d8b0bad82e8c53e60a23051d824ec147a178b0b259b3343e96082b21ab5635e1002098b0ba582f2c86ad50d7840082c2c112a35392a0891eec18760a3b049d8362c2f16164b066587d2c10561eb1046882b4486af5fbb05c05f55e2e2a1dc5282b5b55e3e2a0895264b9955aaaaf29a718735955e112a3539061d858ec1b16084b0fc59215aa2af1ff92e8b85984a62e545705db832dc2cee6197063b9d15c3e2a3539326c830ec1b161f2b0af587f646b5e16f5057a879f4f8f5745784129fd32a8af082522cb5915e199616cb06c58592c15b6667aa42bc332c2bd67c96a82bc2004ce3a66cd33269f25c2bd61deb05f587fac6f560d8b0bc58212c2c96))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x170b6d006f60618021e49046eb54043e76173b05038221c102ee9810faa82b54139a08a70653832ec2d760da70ffda2403d3031e495340bfa041aba0da705d3832ec2d7617fb3ac3878a42c124e9eff40c30043c921e9d0f149d61c3f121ffb048487f342d760d4106538cbcbcd0352df0fbb69a06b1524df90ffcac404138a08550b4a82e54124a162504c48360dbe02ac810fd185cdc149e16af0b6f87cfc19fe0bff05df94f3c3eedac818600879242ba6ef01604087a742d3a1e290bd983544eb0e17c30ffd8201c180e16bb04dd876ec160e0ca706c382c5c3f7274310be08316381031e49323f8fb847a1a1e28ef80c7cbc127edd00f780df6251e021f2f6e8063c0618021e490b1cb2c041aba0da7065d85fec3d0e75870f14879a43d420d4105e08874396031e490ae987a742d3a1e290bd983544eb0e17c305dc8201c13760d86ee80c590c3c6e178f046f82dfc2ffe0b7729e7856fbaa031e4905fd8269d1201a5018f2485dec3ef608fb0f9d832ec2d7616fb0bfd82e9d12037587150c8357362030c010f24ad8043d3a1e293ac382fec2ff61ffb0f9d832ec2d76173b0fbd8329caafe0848db00c79241aba0da705d3832ec2d7617fb047d9d61ce2c5da0184008592481da437f0f38825c41ae21e010b8083524196e0cad0f8787fb598024bff0492858943bee7f1f0bfb7300613ee3fe14a0087bdcb9b26934ca00c30042ba61e3905c882ac416a27f1d054e8a2644702692d04d38369c2d761f3b065d8329c3d4e08870fb3933fc3d0e163936df83504178209350be08fb842f721dcd06b98978297ff36a3054e823741aba09a706d382e9c3f4e1f3b065d85aec3b76088705c38219c2ff61e47047d8571ce5fe1795060287bdcb9b25dd5388f87f643dfa0b190b8c82ef43bee0b1304225cbfe3c9250ff3a7f933fc12aa0be53ac3878a299ff1665243f5d3fe3dee5cd9388f977542fb216590bac9110c13ca17f6a87fc792416a21eb1055885854192208490684858242fee1e29199a9d61c19521659051c82a5487765e58a1bfdc77ca79e09b706569bcbc8afe0a76aabfc24243f9a5cf2a2bfc30042e1a23811b519fc74153a289904d38369c174e2ec10f9d832ec2d76084705a382a9c3ece17fb045385d9ccb4e15b706829b8bc3b6e750706a0943ec3d4209e536df591fe18021e4906a882544561a1e28a43fc79944bc1707f8b989266cbbbe166104129defc139e08df27e65defe11ba4bbf0f5e937e4195a173b34e4831fa977f53bf067b93f32a77f43bf0f1793f32877f170b06569e6fc9f996dbf8600823742ba60aa304d082e84b90579bf8600823742c321e19048c83464167a0c2f35ef940fc189a58690b5d87fb4ddda36a3054e8834c11f609470fa38329c15ce09a706d385e9c3e760cbb04dd85c5c2ff61e87051385d9c16f660530ba79e0fc119e5d3f0bca8581417620d4f129c91e4c134a1f2b06558362c1096174b0f4d8316c11d608db0654988faba7f0aa331299a0fc3e560cab06a78362c1096253904d285d2c3d360c5b04758236cc47e0a510654825946be60871042482a54bcb21fc30ae683434185a098d0f05588fe3c921e2936c3828c4ad060acf12f0832543cb21fb32ab55e0fe3c92698738b15a0fe3c9216511f708cc42a07f71df26c78353c2c0a20d306d3832ec3d0e5f030b289056c3b720ac30bd15af7e3fda238104d38369c3e760cbb0bfd9858abbbf51df0657832b4185e49df042a88e046d4617a7187a9398a93bf1fed14ba5c77e81ce7b5ea8efd6f3c11ba15d30ba18230c195a4013063f5db7e1876163b31438362c10961e6f0f9587e2c1b362c64a96fc23742ba6096306b19bd7ce9be475f16db5d37e18020a550b2a83124457e5dcd0bbd87a7418e20a710f9d82a9c7eb21fa10b965bd7ecebe4b5f16db95d7e14aa0a48b3afc59548ebf085532af5ed7e7b6a69ceadafc5aec3d4e59bca5afc79242ef608fb0f9d85aec1af60c7105389662c3f523f58aaafc210ca7f9655f95cc97eb28abf1fff26cf9d17c3d7e53cf22cf825dc195a1fbf2ee6829242ef61f7b0f9d832ec2df60a070bfd9c97c3f625e9f3e2f5c97e3c921db105189de043c517c5f8f2487ec414a26b8b0f145d17ea22216b53fcf8242490be173b0f9d9267a90bf0c0106a0820d413ea78db04135fe7e1892779f067d85f54d33d779f846e831242ef60cfb0f9d826ec2e760d2705538209ca3fa0d4d04fa85cb42efa27a2a6cfc7ffc115a459f043687afa8b3f1fff29e79266c12ed699fadf0827d2933f17c7060085ad4121209f5041a9ad42bd3f160904848fd629d3f08fb0fc45da7e10021649290f879c412e20d710b6487b24171e0c4f0f0085c041a920b0f32fa9527c2dc2649eaa4fd127cc93f5bcf065b5127e2c9a40ed32fa89edc2c4a09250bfb877dc195a7f1fa54792c7cae3e1759128a9247aae3f0a3d1ab087a6c1b160aeb0af591312963f74cd20a69247c147a798f0f4d87f641b16171906a585d6c17467dcf05c8823d4111a0ab0a48fd31ecd591711f851e9e63c3d360d9b0fec8362c1096092b0f3585d6c2c7617a331dc821cc2ce609c3196982e62a43f16490f84977bc2e4a1f25045287d7c15be0c5f32fa89edc2c4a0925048f877bcbfde3db50b708262c1b1643ccaff7de00cb6b659590f9582aac1b160c4b06b5917242c9a0ba321f79e63c2dc6577ca1f7d31ec3bfa1e44aef7dabbc10c60c630edf997d493de3db504c58362c3bb672d0a4f7c20044f6e162504928267c2c3e17530eed87f6c1b160c4b04c582aace4357aef8fe58f164e00d6aefbd67975bc3c860b43059982b742bba22993cc785d6c3eb608db056d8362c2f16084b0b258262c17960b2b069585eac2d963db5230d85f643fb2636f25b7835dccbea736f2c3e8e36296df3c592f7d5cdbe75424b8f06bb58dbe2c9a0d7735479086abadf16493c5787db419da1f490fe9828cce2de164d0b3b9aa3cf79d716fbe689ca3cdb5e666f0b3b961a443c64f8f0b5d823eccf9d666f8b7092b2419de) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9e104d387cec2cf60b3114d985e5410aa1f8514ba8233c2cc2628721476a786b1527d0ee4f0cab84fe3a084cf8f0c2a741a9a7f82e8f0c30043c9217710fe485a5c15ee1e4f05d6877a4fa161625049287fdc17ee4e0f28b69513d6b42479d0b3085aec9d3d86e1840087ffc1aaa0b550baa8235c15ae160f048782f3c3f3e1fdf051f824fc3e7e0d01044087b7417ba1de970708577ca8b216e1047a857ac3bd60beb0ff58deac1b16178b04258592c2e960bcb059582d2c1a56096b0565823ac11b616ab1e2c922b3c1c3c0e10456b2a8381c3cf610bf48365c2dee0bcf6ab09983c12da1fcee7b0f9d842d2e0cd75bc085935ad421ed6f3b0ead85d6c20d550487b5a8536c1bb61850b8b8a4b1519b61aa2c95f23d6c393615eb06ad8610021fe9040c8306414320af77cb064d869e86de610b12824943fee640305fb6f58618021e495ab085dc415eed5610b87825b4fa15b561cab0b7983aac3164d2b336558610021fe9040c830641432f9618ee7824043e0209dd54b07a586104aa961965185894124a402d06678904c3e9d916184128abf48059a161a4cd821db82c3b7810b2694e2c192dbe61a4cd832dbbcc31fad3307679861306660f06569c1fc14ed8e618f4d85e6c1b16164b0f958292c89f1a661dc608300411ba15d30551949ec2d7608fb059387a9c18ce0967057382f9c1a9a40f343a0a2184bcb2b86104d38369c3e760cbb040b85fec1a2e6b590bd98787496220c430fc98580ce4a20bc106546e1863eba175d0f0e82125af82162d21c4621863c9215d357d0878a42f6616fb0f9d8269c2ba61f5d0bae82dcc2da6162d21856be86c25a1e48e7d0c5c2d8f42d7a168d0aee83af430b0f0b26a7484195a1f0ee3d0c26fcc9a2fba18b26a748377430c0164d08317c104a4e0f2bfe97ff4db3a16bb047d880843e3e62875ad087fbc109209a15ca0830043c9217c112008212418ca273cdad0d6d6cb29e428f0f95832ac2d261e9306c58212c1166798f04ad8236c66a9c9a18b26a7484e9a2b1a19404b7483a3431fff05b682f5c3fae168f0f178357c2fbe083f0f3f835fc16fe08ff067fbca8535420abeeb50c25b5954196a1840088c042fb208990f8c9b0a3f5430be934cd6ea86100a08e9233d66a86175aaaa0f550c77a4cc1daaa18ef4b2a86db527d0ec550c77a4fa1df2a1853a877a5794216770402859343f5a9d213e68a6503794317314650ad285d9433401050b90f94cbe98ca184568260c9335b4a1a2f28260c3ff2707ef250c228c3c15a4a18f24827edf14184a1b3fe9b673f1430ba733fe89f03b143ff21734085934177e0d534450c29241546177b067d87cec1376173b04138359caabdff218ffcb9a0496ceab2105df7bc86180208dd0faa82354187e0b3f38ce8777b2e431e49057487ba43c51c721b76b9e5ec6469fb21a8b3975ecfaaddb21b26885c2c13066110d590c7ffc3f460bff0eff85c2c1306cf816490859fc195a3fdb1bdd9555c6cc1dd218b709c2f33a430b4d669082e0d6f01cd21ff1082c94101e1ecf06af8337c3dbe170b04c1bc485924209c504928589417deffc1068f724863fda0a9d26e67c4862cc29121662085edb22434df90b9da84863e7609a71c1060486d05e6a2eff10fa505c042728f751082e0dc44209c5042aa58842dc22db70b5b658872442660ef310c20043fd20819060c85b3c145e16b704128bc8bd443ac2145106a88613167aeee510c2094a43d8a2185c19983dc44209c54910c5c2ced3de2218524823ec2d765868c110c2e0ce0fe660f06998313c104ab380d610c20043fd20819060c85b3c145e172f0557a60842e62098304128bc8c5b6dd8218ff6afe0330430b831180822ac3fda8b810bc5beb04129e17ab1891780862cc2bfc16010c7fb500430a9d15707ff06d05e6e2edfe0d139410020b830ff6a2e057782d1c104e2824955b81d7c18600823ec109209a10684ae5042f822400dde0c7fb57f028b81040082e0d3d820d5d04d38369c174e1f3b065d85aec2e7608a70bb3823eda38265a70412ab7071d82e5c1050cbeb04129e1f4f0671933e3cb83660f7b60859243ffe1f6d7ec0833242c661def0ad7832742e320a9b18d488c03a3831fdd0f218250c1666173305c7835dc18de429d04d167b06d25a16bb047d8329d0d818ec18431a3303ed83ccc17c60bf6043bde15af0b8585b8ca00986c1cc6083003f58308010ff4823dc2d9e0a2f055785adc4602170b041287cac1956d38106c58212c17960acb04758236c78b21eb13976826c39983d4c13307633062cc6161f267c859bba98316497c60bf604114a1def267c856bbf183170b39376e3062d160d2544606630610921fcd04d08cbcd728188c1846e8574df6825e190b5d823ec194e4d59054eabd042f661fe3144885df4bd99af418f248205c3c2e1f3b0edd8269c3bf60d5d060e878a50e83160921857ed062ba60cb305c985a7489ca727b06008792411ba1ea705f39356481e628f70b698300c2c0616cd0f96835742c1209a104d38369d72821f3b065d82f042df623e30bfd878a4152a0ca8dca0c3004aa060c10cca0c260ccc1de941846e8574c2c861743046185e3c3e5e08df05bf85ffc1306ae40c0a0c30042cca0c651af98296414421dccd720c7fb5548286410b9882a7412ba0ba70b5d9e734138add00c320eee0416ee0a550b2aa6906692a57bd05246a9063c921661662082ddc9bf2173b055d87cec2d760c2704d3827ec1a1a095d05288a863d8834b8b05bb6b106971617b6e620cd684e1798c4196e287bd3e88308dd1ad08295c47027f1d1a488269c1b4e16bb0f9d832ec18ce0b870513834343c1a0cfd05de87c8c2f1a1703310e68106161e1f1f0b859383ca89dbf81b6cea1e042d765483042a894039f03797b1b309bb5bef034b8b0fbb6de062c9215c90b1b82cdcae99a78184aa9b8042ff58781a6fc954443eb9bb81846e8574c2d7a174304619004c16ed8b81d280967257b01b3818b85977bba703172f04ee900b411560cab0b859e3ebfb03) (ReplayFast.packedGroup 6 0x42ccc7d8c5cc4971608ad4d5875ec62c9a0cb75f30822b5316287b1f650b6083f7630d97066b878dd6f02c1610b26822b4e35a0c9726fcbb284b79d93b1e6d882cfd5b62087750b0822b4195a0bdf0ff6a0084ab15adb18b26ac6839b63a2b16958822b4195ab1a10600823759562eab14d58858643c320919065782094e0fe0d950fca8595468023be9040b8305c3c2e1f3b065d876ec2ef616870bc3877ecf07e0a490467859849b1e595905d185e8c10460ac3057c856e42e9e61cf06a766ac73a4298b0f558c29dc3d6ecd20e558c2954e0fec1314e90829dba5634b8b6f30ac68416eda2b18b2687eb599620caf0f5b9983c195a707f6010830bb996398b1425882dddd882bb810bba829542caad0b14d20612c6cc1e1775685882094f15d98b1f8589983d3cc20cad7650829dbe1630c7f0656bb103a1630b4d5058a448416eda0b1b307879d412ea21e326fc87fb4db3a8021054e8209412ba16bb45c08bb04de5e0da70653826dc40420cbb0edb85d9cc50e8e6132d3856dcb6b61f2b045582aac1b16178b06258316c10b61fdb2897828f42dc65628f698c2374137a15bd0b9b8293c2dbed9310b2687dddef0208ad0656b9a052242167eec98c7eb52262e1310fbbbde049bf20cad0b9da84842cfd9131f340b84c64f42dd20d098c2955b141c131b83f82094a79e1eb6df18c2c3c3dae15bf0b8787f3c3bbe0bbf052f8275c18be1de9521885cc4100a8c31451882155946208ad1a3b859857741ca318412b03831463082575b0822b5d86216250492ab0c4d5de1f1f0ff7829342cc29c31b143ad683d863e43127a66b0c6138a16255020630c614aa082575b0822b4cbeae4318b30b3e8348630c770ffcaa0c42caa08256f30822b489ca4aced418e40c468020a170b5d82aec9bf26a8ec818f00c5bcc208ad2f8d700c6138ade61045693f34ed3ddfd1845698b44195acd20d7e8f2f4416a61ddb0bed891341b16084b0fb0aa8834fa308ad6bd071f462fba1fdd04dfb6c841306736705a6822b59a41cbd18456a7484d9a1f3d184fd87b1c142e97212dc578f469bf25dcd66e870f462df65c7304fd7f7462ca2271139959de033ba34813050b7b7463fda0a9d6ac87374618021e490638829c4146208311dac7974611bac6d13a2f85ad52e4216fb0f7d827ec3e760cbb0b5d85f1c2d4e0abb05938319c13ea1df50bea87f541a9ae310df68c30043c9208dd0b8482c241a821e290f289be04123a1621065485bf50281c6d1842a8315414aa16950ffcbc3442e7608bb055d87cec197616bb0f3d85dec3e2e09fb050b8360c3ffe9cd104928307b39a31fff0b1282a7da9a2097750a88f16589a1d4d18f24829c414a226f30f14713462ba61fff2707945b4a89e594f7ea882bbc192616936f287c3463ffe1f090b1282494153e0c1f06c1a6d4412ee4e0f28b6a8544a89eb5a11e2c8c8d43cc2fd5104c593d0cc8a2169306c5822cc3ed6171b18e787ab336a308dd7f2885aec3f8e0b270f538319ce95a815106a692bf4177a1fd516897f5469c1e516d2a2790a3c646a594f04c587e2c14960d8b04258592c17561f6b052d85d6c3bb609ab0bcd85d4c187216e306719d21c147a08b30ae18308c3d45e15186a882c3342a30bcb3f6487f2b02a3450f7f28c35ec13f6ce50ef28c22cc3f6617b30bceb92839ca30c0129de87923eca39651712887e7db4a196518f67858bda8a2168b4a28a128418aa5e8eed28f89443c9216290ef4b49442d160d2531c595eb3a4a3170b06c1b7a43c4a388515a2883154cffa16bb055d87f1c18ce0be73a149d2b41106f4518b85a2e4368a394516a28c5c2d60a194518f248574c86f60aed0fae8269c174e1f3b0b5d85cec10ce1fc73bc1621461216168b5828c360d1721d051846e8574c3ffe1f430461876cc17661e3d0b9e827fd2f2223c10f7d832ec124e16b5191c75e46149ac720cbc8c2a8dd7220a550692a1e47494240530b5d87f1c12ce555ef5c8e22842d162b99525062e463c9215d352c882bb42dda1eed0f47824bc187ed59104d382e9dcb221f3b0b5d85cec154e08670fe3a1043ab23095d0f2a87973cb23bf1104d36964743220d55061e8243c179e0b9f0fcf85f7c3c7e173f59089f43c17d21ff90fdb820950dc1a191ef4885fa415ee1ecf0ee7aaa83bd23d1a17b4882c94181e09cf0bcfaaa83ed23b291066b8783c1a1e085f069f822fdd522ef2135dd87954407267fcf548c77a410221ff9043b82095b021b2918412b0a442c9e1eaf0f6faaa83852315d351888283c2b9e1eb30ef4a024561220a9d0b5abe2442f8e08270f9d826ec2e760cfb2baf95c3bf1231df5644887cec1a4e0aa70433b1843912309a70bae829547129b0918ff685f54153a16b504ae99eb413e98091cf8885f1d7e231f3b0b9d962a33e2308dd2c5485cec11761ebb0f9d832ec137609a7049385a9c3dce17271c1083534153a16b504969c73412ba0d0904a98280c5de21ff50f7a78c4695fa0bbcd188c7fe411ba851106cb833dc2dee08af059e832f43bd26d9d0b5d87f1c12cec5110408b60443d6dc51185519bb6b0a230c010f24a1845022216710bb887e3d24220be90fc485dec11f61f3b0b5d8205c6802d410c088df43c3caa23c133fe85bec2d761f3b055d87f1c164e1ea706338269c857274ad6308c3535f0218611e50887e3d95421e5533fe85aec15764ef6e508eaa842ce2081149086c8463bd271ad2c5464847a3c20ab6f108c7cec184da211860087925882217110448b70463bd2ac113f8ead04358233401060b832ec124eb411854e93e0ba82315d305d38285c8f1e3490e208c77a5b0218411a9febe04611ba16b52a3e760471022479d0b5daa0463f8e09673c6362046180208dd38d69b6742d7609470fe382c9c3d4e096705738279d53c216190f0c824641a321f81059e832f4bffabbe178f085f542d6a0aa323c16ef861546cbe10bea9760c105a4782e5f0c79242ba60d4d054e85ad41a1216092cde82b3c3c520c9304a9858741966088b0405825742e26)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8fd0bd982435c4220816ff14c574c1816ae28ef14c23743d6a09030bc66b8a610161f8ce714c574c3ffec6290b458322c3e16175f5db085ecb8c53da292c54877a483fa173aed14c7ffd2b120d2f0baf828fd38523539061d858ec1b16084b0f9587e2c1b36c149054f8be94ff319c29e614962a41106497ae614c7ffd2b120a7572e8962a410221fe10b9d822ec15761ebb0add825dc3e760cbb0b5d826ec3b76d7910bbd82fec120e16470be38309c11ce16a704fd8285c148e17270533a5c852f9265ad38148349492f597c98f24823752b1257fd4d64a07241a9a16b54ae4878a5ab921fd505dea4f241a121e530b9664f262ba61fff4ac482a7c160a62875ad08307c18ca098505c2821642e260d5105b9832a3ab93a5c90f7a657263f3a160906966972611ba15d30fffa562440420a9f058298a1d6b420c1f063282614170a1f7d207b835cc10b20b7370a8607262faadec90b5aacb23bd931e490fffa5624b15208110b9d82aec12ee1f3b0b5d95ff5af22177b04fd878a52e4251634d64c7ffd2b121625049282a7d38620c1ed964c79243ffe95890be4824750e92f3497fa482a7d3f120a7572e898a1c3dd21fff4ac4962a410221fe1792485cec3d7609770f9d826ecaffad7915ad082fec120e164705238307c160a0c65058982494130a4f81042c7fd2613d26d9d0b5d8319dce92f7494ac487c2515e1f7498b45afe041a4aa661128079d2614ea8c413814ae1230e930c01046e87ffc15aa163f04f49b6742d760ca704e67cd261802964954a48354d3f1209e936ce9c6b42d7617bb05838329c3d4e0ae7401082a7441a65ffd0f968369c2e120cbb06a085fec144e17670f289d61d0712bed0d4a4c29d5c29209e95c249b6742d161e252cd6785272b12ae4972e870526b152e789055d836543f2a16550b5dbcf435c931ee92c54858942e761f3b0bbd880832c930c930629b612414eab8494ac4b97443dd2aa496224bc923549392490ba985d8de49358a90b9d969ec3b9992498fff8776c3fb60d8b06258262c3d360aab16329063d2d420aef060f821bc13ca0c650512830154f024f80e224c574c12e617f357c46e1272b12c290ec24e7e2413d26d9d0b5d8329c18ce08dd0ae98594c3ca60bbd1c748784c2f66f389157085f3413999f898fffb96243d7daf898ae982a8c3d1617b3190c8225baf130bad4bc4ec845eca1e7898ae9962a4b9d2173b055d8ff3c3e7616bb0bc98579c142e7b610bd97ce26102eafa10f9d830744c65e3898fe58e2246cc9c3898f84af8c307130c01046e87f04d32635a8cec4c20042d02e5890f6b736261002098172c482c3b6b13e5896a2887f3b2b130a2f68d07962614ea08010fff8354c2e160983454485fa43fd20819060c82864132e0b97047b82bdc2d9e1ecf0ee7828bc2c5e0d2f0b9787cbc155e16af048087c0413ba1de9434485adc100a164d6fe8a45830d1317310ffca6a24115ae960cd44dc6b49bf2668b73109d18b15131fff68d0b5c243f4608630631878cc1a660b370f9b8313c2c9e1eaf0f6f822fc15fe17ff0b6e8777417a608330affbc2243bd2c8890bbb9266c115aeca1227287fe50441c8898402859355fa1f089861285ab4639272d120a18776c2fb6083b33078362c1096164b05f48262c15961dcb0bbb859357541d7098fffb74242c8617330b1b824dc171e1f8f04578337c1a7e177f05ff87bfc3bd283090b989266c115a44e50ffcb288306130d770402859358fa1dd098f2487ffc3e12eaf15d78b542410528af106c7754263c9215d30fffbf82415da16ed04f685f5c106e092f061f825fc3efe0ab30b59877a5c212b2f10f3b784262e62499b6084c22b4b3e6095cff04c79243ffe8af104ff877fc186e0a37059785d7c2c7eb2f104bb9266c2bd208ad065687efc3ff208254e04bd0243d2a179522af937e42e7608bb055d87cec197616bb05fd8581c13f6c6f14378670263ffe1625049282a7cce5e0c1efa04c20043c921fff4ee8aa7c42eeac3d171e885cec11760abb0f9d832ec2d761e7b0bbd82fec2c0e1f177ee8821bd97e20b65054a836558de21e29055482f94940215e505779db7c3f660a9f23c9822cc3cb21f2b0b49894541b160b450ae58f5e43e421ff0e5f8c79242ba61fff7d78878a4123a0a5153788212410e20ca9060f82fc41a1216310fca82594153e0aef3b6f85eccf006415b0f2c82bcc2f3a251504599500c13860c932da76a7c73482166126fc85cec11760abb0f9d832ec2d760bfb0bc38321c3ffefdd10437828e4d39e565b06ca9873c17460aef0411858c43df1a6f1848e8eda38de3091d373161bc63c52faf185189acab75e31fff04afa2bc416bdeaf18fff82a3c131e8af1df18877a5a5e1b2f18402ab6c3a5e3ef71059282d5c3eae080f05078573c10be09df0fd6a63c43bf21655042aae3c4195a1e5f4e90859342f6e20d30ff6a1e04eb99b8f1d62082095aac198f1d8788797c195aac410402859355f61b0f1f07885edc100afba0f078efdc49bf2173b0f9d8269ddba1bf71cfb88295592419f71bcd98834bdee31ff906008792411bad9715238859043c8216710bb8823c42d2e0c0f04278793d66e2164d055b92e2c115a0cad3b856cdc63f5ac57106568223c104acd71042487e242c4a09250b3087fdd02420bf6e6b8c574c2ef608fb176087cec2d76169d040b8ebcb8ae34b8b055bb5584138a7d0aecb8c30043c920c41052082844162217110f88822443d2e1757069b822dd14e21fad7738832b59ce21dd6f738d2e2d5f620a96e738f59c4152e1fed4010bd103ace350435338be9c410e1a6718b028215c104a71defd38c574c3cf60b7b0f9d826ec102e17a733ad629c611ba164d054b92e2ca08608ad06569fc748f3a1dd70b5d82a743fda20d3063382e341b4e17b5065d82ef4144e1e350f06691c7da62fbb16c388783c2f3e93b0ec38f01c4139e08df483885934176e4b8b0456a1ec4e9a190718fd69983d3a4274d0e038e4ec419ee178f6bd8a3ec4196ea7d157d8c20942dc2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa4f72c4b9ba500d2cfa8cb74c354d8dd1e6e986a9b36258dd31fff697483554121e1f9f0fef828fc127e1f3f597482fa4c1e5b2e9f6b487edba5d3e5897e7487ffc2c7e0b3f7eb48777bf9d3dce90fbfbcda3b9d31fff4ac4a53a41b1e084f0b87a484569d3096d0408b3ea329d31fff4ac4a13a587121ebec274c23742ba6a0e9587487d0c11861e3d0b9e82eb54ed2df68d874c23742ba61fad6bb4b3ea341d31fff04ff877fc2ebe086d65b477da6154616b5054e836343c4e1f3b0be38799cdf05d769ecb48258c1ac6ad68d3b4c23742ba61f430461962a42d6a0a9d045d99fb41b19cb69e7d4859859851f3698b7fa8da42d7dd369ebc485f3b26d30bad7d50b3ea346d317d705478257d6ad1fd6986aa85b5c1a1e0cbf7ab47b5a72b1286e0d6b4d7e0cb151cd6985e7b4ca31ad3096d71547d5a612dacca8dab4c7ffc3d1effa904bf795a62d161e6d7ed4715a63bd2701cc2b4d62a4157616bb5250765a799528ea8ccb4c7ffc3d7e1ddf0adf85afc2e1e0bbf4734745a61a6ee268c8b4fd9a43bbe15bf052f85afc3f9e1ed747348201418ee0be965349983b1cd3ca694b547d9a69716866956208325dd8821e776534baa830cd308050b26ade052b1216e136abbec8354d3e589062f729a7cb1209bf0f84a56241ada170b4578789a618021e490fff8310414820a11058885c4411220c290f4b85d5c146e09370f9b822dd08d2e58905d68275b08d31ff972c48275dcb52b0690b45bc1a5955209c53e0e7c1a618aac528d834c5c2c104ac0694ac485cc54421c069840882a5b00d3faa1065b7fea612da8ea8dfd4c7ffc13fe1dff04bfaf6a43d7dcfa9846e8574c3ffebda90fd18258c1ac615b30b9b822dc149e1e4f0b5785b7c3e7e093d0f9e877fd27521e552daf99ff32753958941d4a84c415468790c1d4c5a2dfb535b5f52506f6a63ffecda90bab8303deca20b5ee6d4c7ffdcb521f370b2787b7d154215fef2d4c7ffd735209370fc7bd9443dfdb9a98600879243ffeb1a90b88822441852dc11051b6c6a63ffe81a945548263c1b1e0d2f6f54606a63ffe16977b28830dbbd53175f051f820942e16958972e863aa72d5216bf6d28b9645965196a9f9548297db4a2d2510b45b2aa4138a1dc50be28347cc0320beee554c34953a518aa986a9b5143e553170b0f84877a53952e2a9b6ce85aec3f8e0b270f538319ca6f6d450ce54e56241aa60d834578732a6180208dd0fff87d5411aa0cd5042f830fc2c7e1781069e8777c3bd295895594bbc84e35a6d9d0b3085aec11f60b0704a387f1c17cea8110f7a85a2c1a4a08832ffe98a0cfe3a0da7065d85fecd08e7a471e2c87f2dc71228d550a88212c16325bc70fc5921eb56536cdb043b72ca63c9215d3057685bb5ab21d3298fff85e5c165e0caf04d7b74a5cb120bad0fe7774a61aa6b588ce94c598418021e490fffb38a4162217110448830a4146e168b6294c77a48f3a7f1d0b5d8319c7b9e6a7b046e8574dbc52fe2905de85f8c3faa) (ReplayFast.packedGroup 4 0xc71906c085cbc155eed18e38ceac64107a1edf045fbac65cb121dbef58cc29d5af11ab198400acc642d021637768c6cc677a3217dd066f834fc3bd2e58946b4826fbfa330b83668c6f4661002ad1904c0bb4661b06cd18d68cc360d3431cd198f2487ffd3fd2dfe9548c820a41b1e084f0f27ae465cb12170edc8cc29d412daf4510b45b15a352331fff608c87b3c3b9e162f069787cbc2d5ee58969b47046611ba15d30fffa18642d7a1db305d9878dc2f1e09ff6b0cb96242b7dd61984b6b41442e1698190b45a15a30c331fff750c830dc131e9a198412affa3d433c2190beb82a3c187e16ff510c822b522d20a7579b468867cb128ea8e10ce562518321e0f05278354c2e16e58966c4825b565218c19c80cba065cb1208dd0ae985c2db2d2996904b18358c2b66e5694c0cc20958dd1e81985ab8335c2e6eb781064b859352f121ed6c80cc22b50032173704b6a45a30033e58904b6a65a37fd3170b4b7477fa62e62f7e8cff4c30043c920841051482e5da2d1f7e98b85830043c921fff4df48790410520d8f0427b962569d2170ecdf4c574d17d21db346f472fa61022d050c5f4c79242ba61fff46f482bb42dda09ed0b17830fc12fe0ab30b5982fa5e6d20a75608492e2b1bd308250fffbe7a593d21dcf069787cbdcb12b4e90be77e7a63ffe0cd7061b878ddcb12b4e94ec4727a7e3d21e0f4b747c7a63ffedee904569266dcdd296e904078263c2f1e0a4f49b477ba63ffe96e904078263c2f1e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe698c2ccf126412dae58904df82efc1b069168d4ccc590c127e17ff734c7c66611baae990b5e87af42c860d370427824fc2ffe9c9905bbac26597d215bed74ce3a64125ed098c74cf35a54d32090f0fc78593dcd331ff9768c69a663ffeb2990f7f857fc147e163f4e4c825dd61321fff5fd4820443d7db299e64cbb26505321f3f0fdb820157e318299f84c87e8c17fe1f774e4cc2015da31ec99856bab2661b06e268e64cc300549320a41056bb89a41706b4e904eb692670932c4998f9fbc263093308dd784c826f43f460bff0ffcb34641706b4e905df7c2663ff2bf18d84cc7fe5fa31d0998fbf87fe43ffe08370f47825fc2dfebf19db8c858bc3fbe0c3f0bbf82bfd9a320b8379b46dc661002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16490fffa7e642ce216c90f4b833dc131e178f0527bc2633f331fff7dcc82c942eae0c0f04e782e7c2f3e095f05af8237c2dbe9aa155347ee67e33208ad66b4830043c92d3990420828a415ae0d37564c74e663ffecd9904878363c3f1e164f04b685c3c1706cd1925c582014156dcd998fffaa6652b321fa3784c857fb2b331fff42cc87bfc147e) (ReplayFast.packedGroup 0 0xfffac1642fd20b97057b85b3c1a5e1f2f0b57bc26360b3))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 104 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 104 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 104 ||| neg 107)) (b20 : f 20 = true) (b32 : f 32 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b74 : f 74 = false) (b76 : f 76 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 76, 86, 99, 113, 121, 123, 148, 153, 168, 193, 205, 207, 208, 215] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 104 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 86 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 148 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 215).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h148 : (2 ^ 148 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h65, h76, h86, h99, h113, h121, h123, h148, h153, h168, h193, h205, h207, h208, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 148/2=74 by decide, show 148%2=0 by decide] at ek; simp [b74] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R3.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b74 : CertH5.Sinz.extAssign p w 74 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (74 : Nat) = CertH5.slot 9 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (9, false, false) (by decide)).mp ⟨i, (coord (q i) 9 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b38 b43 b49 b56 b60 b61 b74 b76 b84 b96 b102 b103 b104 b107


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 61 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 61) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 61)) (b61 : f 61 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [122] := by
    by_contra hno
    have : (pos 61).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 122).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 122/2=61 by decide, show 122%2=0 by decide] at ek; simp [b61] at ek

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
  have result := Packed33Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L2Data.link m sz extraU0 extraU1)
  have b61 : CertH5.Sinz.extAssign p w 61 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (60, true, false) (by decide)).mp ⟨i, (coord (q i) 60 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b61


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 49 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 49) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 49)) (b49 : f 49 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [98] := by
    by_contra hno
    have : (pos 49).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 98).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 98/2=49 by decide, show 98%2=0 by decide] at ek; simp [b49] at ek

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R1.H2 := by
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
  have result := Packed33Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L3Data.link m sz extraU0 extraU1)
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b49


namespace Packed33Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 32 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 32) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 32)) (b32 : f 32 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [64] := by
    by_contra hno
    have : (pos 32).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 64).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 64/2=32 by decide, show 64%2=0 by decide] at ek; simp [b32] at ek

end Packed33Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L4Proof : Packed33Bank.R0.H2 := by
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
  have result := Packed33Bank.L4Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L4Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main (Packed33Bank.R3.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof) Packed33Bank.L3Proof) Packed33Bank.L4Proof)
