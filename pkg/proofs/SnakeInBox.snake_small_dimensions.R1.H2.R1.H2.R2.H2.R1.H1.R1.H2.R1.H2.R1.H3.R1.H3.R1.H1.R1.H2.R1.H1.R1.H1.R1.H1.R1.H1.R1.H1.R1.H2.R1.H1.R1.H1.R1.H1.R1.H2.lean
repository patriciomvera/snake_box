import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(9,false,true),(53,true,false),(31,true,true),(31,false,true),(59,true,true),(39,false,false),(55,true,true),(11,false,true),(41,false,true),(19,true,true),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(9,false,false),(53,true,false),(31,true,true),(31,false,true),(59,true,true),(39,false,false),(55,true,true),(11,false,true),(41,false,true),(19,true,true),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 81922811273347) (.fork (leaf 81923079708803) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432583)) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42334217805837) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 25840603750407)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 44531361898505)))) (.fork (.fork (leaf 44532435656713) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 97316511015053) (leaf 97316511015049)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))))) (.fork (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 48930482233365)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 101715094462613) (leaf 119307280507029))) (.fork (leaf 119307280507017) (.fork (leaf 101715094446217) (leaf 119307280490633)))))) (.fork (.fork (.fork (.fork (leaf 119309428007061) (leaf 119309428007049)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623585573977877397636) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 100617059360903)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291368085293949090))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 90671650296583557193433100))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 61026049810447)) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 130572843752768134553338000))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 64325524299797))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 134702859460757) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 65424633258023) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 55531042086981) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 98531217785703672605851654))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 1646665)))) (.fork (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132727140421))) (.fork (leaf 44535388872717) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197523471))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929432590) (leaf 131405532717255))) (.fork (leaf 113813078204559) (.fork (leaf 131406606491847) (leaf 122609439662223)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 62127843434573))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843434513)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 101553310987325458780586000) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 51133264076869) (leaf 48933972254741))))) (.fork (.fork (.fork (leaf 51132995510293) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974708232082422267924) (leaf 121510330671253)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 1761367))) (.fork (leaf 52232775721031) (.fork (leaf 52232775720983) (leaf 65426915254343)))))) (.fork (.fork (.fork (.fork (leaf 47834326425623) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804250415303) (leaf 122609976631495))) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 119311307448473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418591)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 122609976598687) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 141302345490653)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))))) (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881)))))) (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835899593))) (.fork (leaf 147498100659037338362216616) (.fork (leaf 1925227) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 139104127590605)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 151125025727869210456785076) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 65427854778423) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8523833459) (leaf 8255332459)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 16980599003))))) (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816747)) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084829) (leaf 68727732084797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))))) (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4227337) (leaf 4276489))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4243741))) (.fork (leaf 4260127) (.fork (leaf 4227361) (leaf 4325665)))))) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))))) (.fork (.fork (.fork (.fork (leaf 4227409) (leaf 4260177)) (.fork (leaf 4292945) (.fork (leaf 4342097) (leaf 4211027)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4555181)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4506033) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4489661) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424137) (leaf 4456905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4506059)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911))))) (.fork (.fork (.fork (leaf 4489679) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4456927) (leaf 4424161)))))) (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 9664421904) (leaf 14698020880)))))) (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 11543470124)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))))) (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 112162266251316) (.fork (leaf 12080341044) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (.fork (leaf 97) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 20341569134595) (leaf 77524764762243)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 117273036364967636236304517))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 42334217674757) (leaf 112710479093893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 85222285795459)) (.fork (leaf 116008879808643) (.fork (leaf 30238650327047) (leaf 101715094462601)))) (.fork (.fork (leaf 119309428007063) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 103914386186381)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 55528357404677) (leaf 55528894275589))) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 30239724199943)))))) (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 127005875364007)) (.fork (leaf 103915460059277) (.fork (leaf 131177380490088539141456018) (leaf 134702859460787)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 34638307581975) (.fork (leaf 12953575585) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 48933703852103)) (.fork (leaf 48933703852101) (.fork (leaf 44535120437257) (leaf 48933703852041)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 122609439694991) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804653068499) (leaf 122609976533143)) (.fork (leaf 123709622509781) (.fork (leaf 136903762026649) (leaf 138003407855771)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 123710025212121))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 147497805479605312215908520) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 69826975162455) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 17114833147))) (.fork (leaf 141304224768245) (.fork (leaf 141304358985975) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 154751987681179281534091488) (leaf 4309257)) (.fork (leaf 4227429) (.fork (leaf 4211047) (leaf 4440453)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4407703))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4456897))) (.fork (leaf 4407751) (.fork (leaf 4407775) (leaf 4506083)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4456953) (leaf 4424189))) (.fork (leaf 4424193) (.fork (leaf 12080799796) (leaf 12215017526))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x9dc01dd0f6e83b701b7435bb056e016e8737419b809bb8237003743eba0f5c075d86d702d7406ba1d5c0d5de055c095d00ae8797039740cbb0d2e052e8097438b818bb81170217400ba1f9c0f9d81e706e74173a039c1d9df06ce02ce8267403383d3a0e9d81a706a74153a029c1c9dc1938093a089d004e0f8ec1e380e3a1b1d058e018ef0e8e068e814741238023b0f0e070e818743438143b808707074183a041c081d800707fb41fda07ec1bedf82fb00fb43bda0dec05ed0cf6c13d803da1eed07760376e1aec0aed0176873b033b604ec08ed007687db03db781db06db416da036c1d6d835b015b412da016c1e6dc1cd80cda1a6d05360136c38d818da046d04360036f87eb03eb40f5a1bac0bad01d6c3b581b5a05ad04d600d6e1eac0ead035686ab02ab602ac1cad0656812b022b7802b07cb41e5a072c1b2d82cb00cb43a5a0d2c052dc1258025a1e2d07160316c3458145a022d0e160616fe042c082d001687f303f340f9b0de605e680f343b981b9b817302734039a1ecc0ecd81b306b34159a02cc1ccde0ccc04cd0466803307d341e9b03a60da682d3406983a9b835301534129a014c1e4d839301934349a0a4c024df0e260626811341098009a1f8d83e301e34371a0b8c038dc3b181b1a058d04c600c6c3d181d1a068d0d460546f01460e46832340918111b00460f8683c340e18361b82c300c343a1a0d0c050d8243004343c1a0e0c060df868302834041a1c0c0c0d0206c1018001a1ff507fa03fae1bf40bf501fa877d037d605f419f504fa807d07bd783bd01bd435ea0af402f5873d033d409ea08f400f5c3ee81eea07750dba05bac06e83aea0d7502ba04baf805d079d41cea06741a75053ac04e838ea0c75023a043ae00741fb507da81ed06ed60bb403b50eda836d016d7826d006d43d6a0eb406b586ad02ad4056a1cb40cb5c0968116a00b50f9a079ac0e68366a0b35019a0e9aff069a029a824d402683c6a0e35818d068d4146a02341c35c1868086a0835001a0feac1fa80faa1bd505ea01eaf0eea06ea8175413a803aa1ed583b501b5435aa0ad402d5c39a819aa04d5046a006ac3ea81eaa07550daa05aaf80d5075541aaa0554095500aac3ca81caa06550d2a052ae02541c55062a81150215600541f9507ca81e506e5782e500e543b2a0d9405958265006543d2a0e940695c3528152a02950e4a064ac0928112a00950f8a078afc0e28362a0b15018a0e8a8345605140915008a878503857030a0d0a828540428382b060a020a8205400283fcbc1fc80fca1be505f201f2c3bc81bca05e50cf204f2e01e41ee5077281b906b960ae402e50e72833901397c11c801ca1f6507b203b286d960b6403650eb283590159704b200b2879941cc80ccb0d3205328099438c818cbc08c810ca00650fd207d2c0f48374a0ba501d20ed2e0da405a504d2806907a960ea406a50d5282a900a97f0e520652812941148014a1f2583c901c94364a0b240325c3a481a4a052504920092c3c481c4a06250d120512f01120e12830940848104b00120fe283f140f88378b82f100f143b8a0dc405c58271007143d8a0ec406c5f0d62056280b143988198a04c58231003143e8a0f440745c3688168a03450ea206a2c0a88128a01450f220722f03220d22829140488388b062202228211400883f0b83e101e14370a0b8403858761036140b0a09840185f87a103a140d0a1a840a850142c3908190a048504420042e1f040f05038286c102c1603041d0506828141024178041078141c0a06041a05828100814380a0c040405c1008000a1ff907fc03fcc37f017f203f90efc06fcf817e067e413f201f81ef9077cc0df035f20af9017c0e7ce0cf804f9047c803e07de60f7807790dbc82de00de7875e035e40af209780179879e039e40cf21a780a79c04f038f20c79023c043cc00f03f720fb903dc0ddcff82ee00ee43b720db805b904dcc03703d720eb9035c0d5ce0ab802b90e5c832e012e608b800b90f9c83ce01ce786ce02ce406721d380d39029cc127002721e39071c031ce1a380a39011c870e030e604380839001c87f603f67c0fb037b20bd901ec0eec8376605d809d900ec87b603b67036c0d6c82b6405b039b3066c026c8236401b03eb3c1eb00eb21b5905ac01acc3ab01ab2055904ac00ace1e580e59032c86960296602581c59062c811602167e00581f9907cc81e606e64173301cc0ecc836640b301333806607a641d3206981a9982a600a6439320c980499e089800990f8c83c601c661b180b19018c874603467028c048c804643c301c33030c0d0c8286404303833e0c180419040c800607fa41fd303f40df482fa407d03bd3837a017a433d209e801e987ba03ba40dd21ae80ae9e02e81ce90674813a023a600e81f6907b481da06da705b401b4875a41ad00ad304b400b4879a41cd00cd3f869a029a404d21c680c690234c10d000d21fa907d403d4e1ba80ba901d4876a036a605a809a900d487aa03aa781aa06aa4155202a81ca90654c0950115200a90f940794e07281b29059480ca074a60d2805290494804a078a7c1c500c521a2905140114870a60c2804290414800a07f2707e403e486f24179007930ee406e48172413900393c3d901d9206c90d640564c059039920cc902640464e00c81f4907a481d206d260b4803490ea4835201527e094801490f2483920192434930524012487124189008938212001243f120f88078986e202e2407121d880d89e0588098900c487a203a2606881a89054480a207227064402448222401103e130784038486c2416100613e1d080d0902848242004243c1307040304868241410041387020302408120808000987fc03fc40fe21bf00bf1e03f01df106f8817c067c609f001f10f7883bc01bc70d78057880bc439e019e302780478803c43ee01ee3fc0ee036e20b7101b80eb8835c60570097100b8879c039c703380d38829c404e038e306380238821c400e03f63c1f600f621bb105d801d8876c60db005b104d8806c07ac70758035886ac4156005630e580658812c411600163e1f300f31039886cc02cc406630e980698814c412600263878c038c40c621a300a31808c070c4186204300831e00301fd107e881f406f460bd003d10ee883740174704e800e887b441da00da30d68056880b4439a019a3f02680468803443ea01ea2075186d402d4406a21d500d51c0aa012a201510f280728c0ca034a20a5101280e28f062802288214400a03f2307c803c886e44172007238764036440b220990019187a403a440d221a900a91f01480e488324409201122009187c403c440e221b100b11c06203a220d1102880488c02203c220e1103080d08f0508010887044182008230408000887f841fc00fc386f802f8407c21de00de181780678413c201e01ee1fc1dc00dc21ae105700170873860ce004e10470803807d8707b003b086d8416c006c30eb006b08158412c002c3c3cc01cc206610d300530c04c038c20c6102300430e00601fa107d081e806e860ba003a10ed0836801687c134003421ea10750035086a860aa002a10e508328012870450005087c841e400e430d90059080c843a401a43c0a40124201210f100710c0c4034420a2101100e10e0c2004210410800807f060fc007c10de082f000f07e1dc00dc102e08270007043d830760036086b0415800583873003304098208c000c187d003d040e821b400b41e03401d4106a081500250601401e4107208190069070520012087104188008830420002087e041f000f03e1b800b8101c08760036040b0304c000c087a041d000d0386a002a0405021c800c8181200220401021f000f01e07001b01058080c0074060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175b046d85b2c3e1617531024894241692174919a487ca415d2088905aa87a042d660c450bf88204a7f9334090b694bf262bc637c98ef1820224f9316d30b7188f24186533c986a882ea24793091504518b7263f460bf90b2d8e7262c1616aa94e4c2f243fba2049128482d242e9231490b0587a6c13b609bd1324885242da534c98fee85b4c199616cb0f658582c1616088b0b2d8236c1b3617db16f84cd26100209f10ef887a043b6a172104064e526501217231c244c5261512258890a4c2d4c2ea616e30f89830ca4c930cdb056d8242c1616083b0fb589e2468930a890f944912619260b529c24c5d2c1616095b0fd148126179209190b0c87ca26f13165b0fd149e26179216d30434831a416aa0915061985b8c136525898fee8352c16d60ceb0f758236c16a61753164482c2c1b3609bd057e87eb410192c89840082f242da616cb0eed87ca4123217490434827c43be20b550f40824542e420c33040685b8c3b69250984008258419c21e809884c7f742da60a0b068587c2c2c160b0b04458596c11b61ddb0bcd8b7c2681316e31204c7e8c701308a306194a0263fba16d306a585d2c1196160b05858222c3d3609db04ad87b6c5be309bd0fd185d4c114629f18b71830ca63e30b0b06cd487c6107a2ea10b5189ec26de3160b05858276c12b625209978c20f410063b709e78c200418c20b610f40493c61802083d0fda85ed43c8208fd04fa87e841306090c9db8c280c18e52b7184008342c3c563d71951087a025ae3082d17384d5c62c5a16ac92b8c20f43f6a0d0d0f068c1c43d0608fc9738ceb045b823fc11d38c7e2c2c96160b04458276c16b625209a38c26f42c161e9a9c38cb14415b528718649826f260e3083d0686878342bfa174d042649ec63f0616f29dd8cfac414552bb18b768278416a63db19ad887ae25b6309531ad8c24ac2e1616da9cd8c2c2c189529b197588336a6363160b046d486c611b63eb18b05829aa5d63090b058d4dac63da60ba310d04eac62c460c729558c2c2c65631e2b0b5c48ac618f62a91045d82e7449630aa70bee4e2c6180239310bce8cb842fba173b055382cec1af608bb063d830243c821de10b3887a843b913931860085f2464621de10ff087904167632d10b9d833ec175132318be489f4472820bdd0ee487c9c154e1e3b045d87dec18f62fd185d4857a42ce127d18be487b4c43a20ba90fbd85bec3c760abb0f938779c53a317dd18e8c2e74772121d18be487fa417d216710ee4821ec55a3173b06bd4cb463da6163b059d878ec2e761f2704f388f8465c130d18f6987dec2df61e3b055d8591c3e4e1de7041a85f7417ba0b9d14084d5462f9208191808820d4173a0d470bee82aec2d4d365186068256c161615ea9528c5d74183132518f5c889462cc61e2b1628c2c2c12b534518f93891465f020ba89c28c2ea43ef616fb0f1d82aec3e4e1de705ee8ee4616ba08b295c8c5f243da60cfb0f238329c13ce32e105d482f7410321f5d041a8ba4610e608b29b48c5de42fba3a9199108781a552317c90f6985eec18f61e3b045d87dec2dce0aa705d4822cc3eba0bdc9788c30346e2316b905f58222c1a552b118600820f41a6a17350aef85e744a2317dd17d087e32522309c10f204c4462f921ed319f085f7417ba0b9d180882ea43ef616fb0f1d82aec2c8e1de7041a8a04615e608b29808c5f243da61f5d040c822cc106a16e70f1d8591a67c335e10be448f8617ba0b9d16f0c7d74116535e18f9382a9c2d4e1e3b045d82aec3ef60c7b06a382ea412e217e9041a4cb86194e09e71e70cd8042fb92ce1841e8269c11ce08fd046985a0c15a520e18b038fd863c760b0697b0c200417921e810f94834843c3217b091b0c5b4c3c8a1fe305598d1824ac31fdd13308f9843fea21618f7e87ae27cc30bad04d685dca6cc30ab50b46499863fba1fff04de8320c3fea1f6d0b4e8d1863d1a1db49230c200417921e110488836c240c324c10b694fe8678820c3297d0cc884138d37a184ed8582c14560ab895d0c2e443e5133a1848587aac2bf13da186cd8b68616161dda9ad0c7f546c0209dd14d0c5b9c63431e3b0f93486861b6609229f50c34ec3c4d2ea185ae85a8c139926a18b6987b4c1a4608a304e6830cc16ba34a18659822ca4943160b051585ae251431fdd0b698282c56422dc09790c7f742da60ccb1d608ac862c1615c31a4048c86107a15fd0ffe82b4a6a4309150afc4948678823c209c90c200468020bc89890c20042cc230409f10c2b043d712e21860a82c942d892621869d8781a74430bd71e104a8862fb216b89910c34ec114d22218b1d8790278431fdd0b698218c2b8638c09c10c57cc186528218fee85b4c2b8628c09fe0c200417923ec10f40827442cc217b11ea0834643e512dc18b698282c1a16160b05858596c3bb624c09f60c2f243ec235411ea087ca2758316d3066587b2c2c16088b0b2d85f6c49833c411c60c8904186528c18b91826f26183175d05d4483063f6208c10f5c4bd0617ba17dd13a0c5d742f3a0ba895a0c5f2411320a9905d44f5063c321dd10bd84d5061a3216910fd84e5063cf60d7b0f1d85cec2dce0ca71b20cd80417b9264185e485b4c12520d290619489062be616629e20c27cc11460a629a20c77241892384184848790250831e9d0bee4c1063ec21e809020c582c2e353f8184858796a5f031e3b0fbd4de06137a1e810bcd8222c3e15338186b485f72470309e71b008c6025b030c01059d835ec3c8208490ee44c60610f60cfb06538ba0616e20d710be482f742fba1fe905b482ea279031f1505d44b2063c76163a9a40c596c10c5248184528230c3d7128818fb28249416a92081860082cec1af61dc904248a8027603170504fc4ac06122a08a30bfc48c0619ca1e789e80c33ec1ae23501869882ea24a030ba905188790252031f05043c4c406143a0a5f05bf833fc6c0330010f694980618023a01859d8a8063c121e409900c2004179216ef0ef78d0063d021f29068582c2c2d9530018bf98202c1165) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x174b0fa582c2c2e161f6b04ad824ac64b20b549d1ac2f242da639d50f7185acc13c627d5040485d241a96174b0b0582c2c19961f6b1aea49f5617921e4b04a58582c12160ccb0bb58d7563e521e1505aa4e756179216d3116a830cc13b617db0b058222c1a961ecb196acd124169122d5848a8228c51aa160b046d8e3563e260b52946ac2f2419960b2b0b5587ca45bb21fa31bb48256c19d20b0b05fc878ac13721fb90f5c4e556179216d30ba98236c19b60adb19dc8582c12160b0b06658276c12960b1b041d87dac12b623950f948785416aa279512044de5611461fa293cac5b4c3d661f650f9682022472b0bc90b69821a418d20b55048a8a65613660c3298cac352c2eb63e958ba4877c42be20812934ac598c12b62a95858585d2c3de217489e4ac596c2cc52c9584008a2843d0124958fee830f4147a163d0f1e824f47372386514048c42416921749137285a2410020bc90f408b2145d4a1e1104888344416221fc9055888f24702a1de30af189f24101209db0b058792a702b16d30fff85d4c11b60cdb056d8582c12160b0b04ed8252c10361e1b04ad8f084186628c50fd18328c185a098d1772c327411b208089372c200417921fdd0b6987ffc15fa2cb90ba98236c19b60adb0b058242c161609db04a58326c10760c4b0fb58786c12b627890fd18328c11460c33163287a043c22091104d88c994185a1eb51a3c4c996136a088d143c8202258cb08010480822247609386585e487f742da6161d048e85d5c18522ab912d24ee962c760b3b0f1d85cec3e4e09e71b204d69613723b0092d2cbce46c4a3439121c87f72434b1e41057a878325d4b0bc90b6987ffc7b0a2ec5050e85874123a0d1d046b8283c14be17df0f3f82dfc19fe0c29065f826dc5e720b190af68d8946a4a252505df4d496132229249292c2ed43d3a24249492c7f34151a1fb1040d8242c10953625840087a041416160b0f258352c11b617491be485d4a484b35c5057187ab4778a2b41197085cec184e09271ab84ef163ef60cfb0f1d85cec2c4e0c271ab84d71610021753146287b6c1582088b1b024fb165f022b409762c20045e8a1f3714048d3246212204905a485d243d0209f105448ec12518b175304fe8336c12161f9a97a2c2004179216d3058c8d9142f4a1fa505aa82dac3ed6160b05858282c2e961e2b0f408f8842e913645840082f245012310905a485d243d021f4104f88ec1419d209b10fc58312c2c96160b05858222c13b60adb05ad8ff242ea53d85840082f243c220911068882ca42e520817058c826c43f160c4b0b0582c2c13b60adb13e485d4a590b0bc919828c214165217291efc4c2163de223049042c5f2419f61fc705d4834c42d993b0585e48d3243e5133058be68a2e2460b08011a828f8143d01350585058582c1a961eeb046d892a41a913e058fee8c01478093605846585d224c0b17cd050682a3413d6220584858206a780b0b530ba985bf4500a2e3906a44a0163f5a3c589802c5b6c3db6170b0445824ac3bd608cb04068df6419b22bb09efcc2004179216d30fff8c4246992280914e4824441a220a010fe488f246af2174906a4821545af227c9061985d4c19b616db048585c2c16360c9b041d877ac1366080d054e85eb411592d799e548276a6af321790b058792c11b62fc90ba9485e62da609db13e4830cc2ea60cdb04858252c1936083b0f168d1e63ffe0809054e8a1e63eca09b2983cc5b4c1146282117dccf684186537b98b5587a6c50420bf895dcc582c2cb533b9846d87b6c2c16088b06658232c797139b9840082f2419021f710478824a41a520d0f04478ec6255730afd0f7e8f6c42ea53cb9902485d2259731fdd057e85d4c717338710b314a2e6141a30b98af582c2c7e73095b0b314bce62bc6175314d887cb276730c01197085cec16761e410f2882dc42f760c7b0f1d822ec2dce0aa71e704b8e63e96170b049587ae274730d7105b8834c467912239857c85ae278731e310f204b0e616761e409a1cc5a24169124398fa58232c2e16088b049587b6c67b12fd9866c87ae26fb308010fd68f8841a912bd9851587ae267b317530b7e87ae27bb309210afc4b766122a08a30fd18596c1ab6160b0b858332c11d6204905aa49b6613c60c329d6cc5b4c3f9615db0619833943eca1ed89a6cc5b4c19961ecb0b058222c2cb608db0bed87e8c2ea63b59845185acc18653359864487ca246b30c010be48a9643c7617bb05b8835c43ca20d310f188b96617521e41067d8e9662e760b3a952cc81642f9132598fd187be42d713c59840682fac11160d2b0f5c4e1663b6a17f4942cc582c14560cb8902cc7dec3df60ba91bccc5d741a620c189dccc2e542c32204905658242c17161eab04188ec027333098b04e5832ac2cd20c7904284ba6617921e1504ca87ca418d209b2994cc5c8c713208db0b0585aac3fb21df89c4cc7f7416a608830efc8dc642d552f1985058dc662c162518938cc582c14153b199ca4835225633204905a44cc66186617130bb94f46615d20b54968cc7a0411121f28928cc7f742cb608db0fd18340c16a53e1985a9830cc11b6160b04ed4e8662da6165b04ad8582c161609db056d830cc2e260b52940cc33a417f130198f4082a2413e21f2897f4c20043fba16d30b7182bf42dfa22e912848dda460d21e810b90820343dd615eb0ef58582c1616170b04ed8256c2db620e89174c5b4c14160d0b0b0582c2c2cb608db0eed883a63f460b5317b4c59cc186537698b698d9a42c160ccb04ed8812418660b491ab4c5d2c11960b0b04458256c3db61fa30b3982d4a6cd316d306a58596c11b60b490fd182d4c409216730f65830cc111617da9834cc6a4455216d3048c827c42e920d4b0ba58582c161609db0fb58256c18660b5506b987e8a63530bc9042a88aa410d20a690ba487b041696090b064548aa651523ca98b0587bac11b624a9840687eb416a528a985e48332c689120a9840082f243fba16d304de87a6c1b36179b0b0582c2c11160d4b05b5833ac3dd6) (ReplayFast.packedGroup 6 0x1e809f91c7f742da615c3063149c8e724635c29d91c20d42c8e09470f1d822ec77060c7b05b84948e1aea09bc9c91c7f7416861e4304de4848e3da21f289f11c7e2c2c96160b04458276c16b635c29911c584c18e5222385e885ec278471e2b1cd887ec268471f8b0fd84908e3fba17910fd887e2c2c96160b044587a6c13b60b5b12618318c2cc6090316e1c5d0c137935c392618598a4b8709e704598329c7a3931c385c9822ca438716ab04ed8ac04186536c38fce8ee424d8717c90f6982ea43fd21f5d0b38822cc173a0ad09261c5b4c13e638209461c276c3bb6160b0585828ac56e20b590f5c4ed0e2c160c3a95a1c78ec178e0acc91a1c22243d013d438be48e1443da535438f4e85e324a8723811ca1c78345287173b0fa34c50e5e323fb490a1c2cc41ae13e4384ae822ca5c870a0910414d90e3e4e1de71d21ca74417b92a438f69857942e8a08b305c98234a68871ed305698334c176608f304594810e106a0b450fe24be0e15b60b529bc1c2aec1b4d27839f018790277070c010be4858ec3ef63d838f2082944175135838ae0879024b070d390afa87e82530717c9067d857ec7d072a5105d44ba0e180217c905b885eec3c76163b0fbd87bec3c820c0905d487c542f1237989841c7e74116520838bc482ea27e07179d19704bc0e4e060bc89b81c5cec74012703868c878643e512b038be4882042e760cfb06538279c175236011481c5d7417b931038f3d878ec170d3e038be4858ec16761e3b0b9d85eec7a0132039ca087722440708010fee85b4c2d561e9b04de8a0843b863dd905fc4fff63fba16d30ae187e8a4ffb2fd90f404eff616161e2a95fec7b6c111608ca91fec5f2416763ba50b9d85d7419f632e106ce82ea243fb1de30b6c8a3125dfb36510b314dbf62bda0c750f064ebf6408208da957ec7bb411ea0b6d069382c9c3c760d3b0f9387b9c6c8130fd845d82a9a41fb179d11584fdf6180216e704f3878ec2e7617bb059d82dc47afb1e510f204b5f610020bc90fff887b414320b1905ca821541232161915f68f57411021e1104888344416220b970fab82b5c3dae09d70beb828041202394911e48baf46f72160b0be5828ac1156165b046d859e43f461753183c8278c6e692ebd8fee85b4c3da61fff061e8b72419462cdd0b0585aac2dd60d1b0b8d82a6c13b609f90b2e830cc4f921dd9065985d4c5f1a0cdb056d85b6c113a090b058585c2c12960c9b041d8786c12b6092b0b318bb743e123edd14628b2143cae0c2d0fba83274145a15ed197085cec3f0e0bd9046c87a5c152e086d055282c4c2c4a0cd5044a8c7762fba29a104594fb7642c21fdc976ec352455ba088d05968d1e255bb1fff14628b2145dca0c2c966ec7f743ffe1feb050d8226c2cb608db0b3185d4c2dc615e3057e85a74131a2c8506164f5763fba2049066582b2c2d961ecb0b058242c1616088b0f258352c14561eeb050d8596c11b60b8b0f558366c2fb60b530ba982c4c6f3a0a3d1fe44de7610021fdd0b6987ffc5bb21fa30b318570c1a460ca31410830cc186a0a350b1a8295c13ee0b4f04cf82f7c2c7e0b3f0f0082c04196e0cb30f718278c101a083104048c804185a16df06a487c343e122239168e4f47616ba0bdc968ec300413f21dd905628587c154a170905848e0742c4a17870fc3834ec2e76093b0563879042e1a0af510424e0762f921ed30f8a82254175208b30b7d82aec3bcd3bed8f1d85b9a57db08010fee85e643f321e1706808ee6440920ca319d082b2a43db08010fee8cbb42c020d01049e87cf4579932ed8fee85b4c5cda2d6d1e368570c3b860a3d069e87e8c455a165b04ad8582c1616174b05a485d2413e2232c96b6c20041792091106888280412022495194c8af325cdb08010fee828d43c020b010f1e85cf466e93c6d9ca482d242e9237ad04f888ab42e461fa304ad82c2c56e137ad840085b4c795a32ad1a7a8b7641866312d0b718bdd43e820ac11b9682cac3d3609b91410879e43f462aad9fc0832aa655b34ad05e448ab6585a3fb49e56c2f24495a34ad9a6c8d122495b16d31a7a8b7641866312d0b7188cb46e5b160b05b58946416aa1e151d8248cb617920ccb0b5587a6c3e5228210f0a8a062625b1753046d8336c15b6160b048582c2c1996083b0fb58ba6416a92c2d840087f742da60d0105808ef342b861fa304ad82c2c2e9634389de6ce52468712bcd840087f745b1a0a351f668fed42f321f9905e78e234551a234c9f66c200417921fdd0b6987c0412220d110f6b87f24137a394911e487a6c1b3617490b0582c2c3c9608db0eed85d4c1866172d183a48d3610021fdd1fda82e642f321f9905e78e2344d1a0915192885b4c3de233b90ba485d4c1a960b4b0b058242c13b60aeb061987b8c1566218d0ada4be362da61753046d8336c2c16090b04ed820ec53292d8d840087f7466ea0b990f788b8e42e91218d841685f3473312e8d8585878ac3d71268d85aa8aa543ed52a8d85e485b4c132a0869057285d24401a0d4a9c46c2f246a1a1753046d87b6c2c16088b066585aac11961f2905a48785419d209f89a86c2f242da6340d0ba48352c2e96160b05858332c2d5609db0fb587ca43c2a15f91dac82d52681b16d317ba8dbd4132a27f51006c582c2d5609db1c04857e24feb0bc90b698352c2cb60b491bca830cc2bb617db04858222c3d561ecb04fc833a43e5136f58b698d3d418660915045182d542bf239c905b54d3d6179209db0bed8582c11160b6b0f658d7525eeb16d30f7185acc13c627d504044cdd610020bc90fee85b4c40ea08810488834443dae1fc904de8e52447921e9b06cd85d242c160b0b0f258236c3bb61753061987b8c60eb09e30404481d67b6a3fb5840087f742da61e8105058c4242c1615c31bc44f6d610020bc90fee85b4c126a0a3f1caa8e8d45a6a31950b058276c18660915139a82d5410d21765047285d2416961f4b048585c2c3f96092b1b9ac7b643d7127358bb587dac12160b0b0fad85d2c7d292d35857287bc42e92))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b910b9d82cec1af61f470ee48e104180217c905c482e8417521f7b0476878ec2e9e1f270f06832b42fb92d5b8656878326ab709e3104d8f96c2ea5295b85ae85bca62b7175304a28f96e19b6090b04354d96e18020da10f508241254b71f6b05aa4c96e180217c906b882dc42c6209311ec14e16e1b1e336b1acd8816e6c021de7055d85bec4735279b8600835c416e21ea11ac148e6e2c1217c916cdcbcac1751359b8be487b4c66361f690f0a8dc6c2c120ba90fbd85bec3c760abb0bdd87c9c3bce17dd05ee8c26c3f9a31d104674c26e74d61636904dc7c9413c61f650b224dc6e2f92081d0ba7820b462d5331b85f682f242da629eb15f587ca42f522b910b9d835ec3b921f090f788e06c1866356b0b55826ac2c160b0b0fd5879ac6fd5381b84ed8576c2c16090b0fd5859ac6fd72e210427882044ad52beb8b6982b2c3d96090b044587aac2fb639eb9ab5830ca53d736eb068485e3a43d716370bce87f34119d36eb85e487c9413c61f650b2287eac2c160ccb053587ca42f522b910b9d835ec3b921f091db5830542d893b6b84278adae12122d8099b5c598c12b60b0b0f158c1aa6ad708a31a90495ae2f1e1f250bb28291262d716371e3582ea43ef61e3b0bdd8e9ae1ae216d104fc8d1ac2d553c6b8b1b881ac68d7160b1235c28ac60d5386b863d8c3f42fb9306b8452832e240d716d30f6985aac13b63b010afc85b441a4608a30619832cc1ae217bb063d878ec11760cc705e385b9c154e08b305ae87b343bba179d0b864f2ae18020d7105b8878c414a21e409455cb52c199530ab8b6982d54496615f89795c30046c0216e704f3878ec2e761e7b059d82fb46a571dc91295c2e247081392b86008772417122a009095c35943dca3dcb0f474d8ae3e12262b8bc48e8ae109e384b0b49886c42b893c2b8be487b4c3bd216950ee4879ec1af61e3b0b9d85b9c194e08b304ce857725797384b0b498984c11b53dcb85e48596c3cb6160b04858332c19561f2906c88a4025d970b0b0f898be0a4d970d0304de4eb2e100208db056d85b6c2c160b0b0b858b92a499708010b2d8256c16b6160b05858222c14160ccb0af58592c5495334b849085ec246972f030bd84f52e14162d4b8b058f2526a97165b1ce4877e27297083d0bc4830943f8a084304294b92e14160ccb0625877ac54971e8118908bc0c78970c0d069085ec2689708db1b7882b6a70970b250b4982d4a60970d710f028fe2e7ec217ba97c5ce42c2ca21fbb131085de25717166b11098242c3c163a3296c5c23b42d6d358b8be48ae442e760d7b0ee482fa43bd22e8b85ee820d44d1716a7055d8351a55170947045d831ea4517083d06868922c2bfa08fc9245c20f43c1a1e8306864c22e17920ccb1659877443e51370b8b6d85d4a4e1717c90b1d82cec3c76173b0f93833ec6c2617dc9285c300c3c45390b8b2882dc252171e7b06bd8e5043c76173b0b738cc4a4c171ed30fbd823ec3c760d3b0b2387c9c148e083505ee82bcc3d29300b8be4858ec16761e3b0b9d85eec19f60b7104a882ea247e736f30b694f7ce2f921ed3059d8ee942e76095d067d8279c65c2308305d44dbce2d720a2b0f15824ac66e6160b058585c2c122a1e9b04ed8256c2db60c330ba985b8c6ee728210fd149dce15c20d6118a18c9ca66e70a2b0f15824ac2c160b0b0b8582cac2d561e9b04ed8256c2db609b90afc85d4c7f9228209939c200415c227929e39c58dc3d0a1e8e9a39c205c3d0a17169c39c20043fba0a350b1a85b7c3dc220529bd9c7f742da6096306b182a7c3be608c304528305417b2095310d888c4a63670c1505ec8a4cc2d623a330f058342c12160b0b0f5585cac6b492cb3859585aac6b4924b3845182b94186528b3861b87a1412ed20b385e485b4c2f4a1df305aa49cce2f920b3b0b9d833ec13ce3b1305d44b4ce3d12169305a48aff416a52933910985ae41456160b06d5836142d261ec49d19c200414c217610f40488ce7ec637929e19cca8c75452c338f3d835ec2ef61e3b0b9d82aec3d4e16e7065382b9c74c527d3840082f2414160ccb11e9c848c3d013dd39d518f88a5ba7161506194d74e168e1f470463878ec2e7608bb0f5385b9c194e0ce71d314eb4e19861ff49569c20b42dbd32d3866585b2c2c160b0b05158366c75461eb89469c20043d02392117318282a5ea724a105054dd4e15461fa293a9c5c0c14c53b5385058342c2c160b0b0b2d8b54e3bb635c29aa9c20043fba16d3045e8570c10c6165b04ad82d6c2c160b0b04458282c3c56164b1629c83043d0134538ae18218a48a70b590f488f08c3d71305386d3823f240a70cc304168dc443fe937939dc98a24a4f270d610f404ee4e180217c9041e87b4c18b21e59060e8282417521f7b047d85bec3c760d3b055d879ec3d0e1f27053d8779c3b921f4505ee859242c263e429449c30043c1225129049c200414163013061087a024e270ccb0f944ec4e3da63ba51989cdb0c65c123138fee85b4c1ac617630f624944e3c820c1d1489c5f241676173b067d8cb846c270d6905d44984e7d621ec49d09c8f8c19861df69909c78ec168d22138535859ac2c16090b05158266c754616b89809c36ac14d60d850b624bf8e75c608009bf1c7edc2d0a1f6e9df1c2edc2d0a0b6e99f1cae8c100123e3840082f2411e20cf10bbb830dc2d0a0d7705ec830542d723bb10b6249b8e73920a2a9d71c266c1736179b048585c2c1116166b0bd587c2c1b0a1e8106c485b127ec70c010be48282417521f7b047d833ec2df61e3b069d85cec15761e870bc382cec3bce386315004b98e2c160d911a114998e3e421e809d31c20f43fda17dd05ee8d10c58c70ac30b61823f248c70913047e4e18e1802083d0f698316414b21e590fa2820942c2631c295d1c282c44061e8091d1c332c2d96160b0585828ac1a1631a294d1c24ac634716b910d1c20043fba1fd9151089ff413793aa38fee8250c5b8532a3844585e6a45471e9b06cd8582c1616165b0eed8818251472a210f5c8828e16b2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fdc99a7c7f7454ae3d4f86a18590c1379354f8b738279c3bce1e3b0b9d82aec2f760b3b0b7d8c96a4c9f0c01041e87b4c16620d710bdd831ec3c7608bb05838331c178e16e70bf38251c154e36011d474ee3e100233b905a48ca5c17e2234296c7c7c9c154e1e3b045d87dec18f6325a90c7c2ed46a853e8f8f9385f725d1f175305a98778c50e13a8f845988a3c2e6a2d0e9147c5f243da608b305ae82a5413462d0f0eee8b35c106a090510f88943c7b6e170d0be285da446b13d0f9f58827125a1f0b5d04d187b324a1f0c01041e829642cb20b8f0598835c47f1616049307c7f742da6300f06198276c3bb6160b05858236c1b3626cb05a94c03e3fba16d30591859cc137a247705a94efde64e608d90f5c4cfde3eb21e8091fbc5b4c2d5609db06198228c122a0bf894fbcd80463ef17dd05ee8fbde133a3b90977bc5b4c3d3609db11eb4ebde154e2cf7045d878c479ef0c7b06b84b3de3e4e0aa70f1d822ec18f60d7105b8834c477052f7786b48e1ac16e127778be48edde2c120ba90fbd878ec7a861f2716cb4d5de10021fdd0bcc821646175317785b88ba0c2f7608490f18878ec2d762582953bc7a9c3c760ba6913bc30043ca20d5113c14d1de438616d2923bcc6c43d3538778be485b9c13ce1de70f1d85cec157617bb059d85bec676f0d711e558d4027b6f0b310f69892dc1ae21e5d0bdd831ec3c7608bb05e385b9c2fce0aa704e68d80411660bdd0f3682a542de524b78f6982cc41ae217bb0f1d8359c2dce17e706298d80411660a9514ad48cde179216d30fff87e9410521e290b8c882ca626f0bc90b698219417092e3785e4823a47a3126378fee8232c7092088b068187b6c16a52c379ab485b4a686f1fdd0b6987a6c13b62556981bc5b4c1456092b0b0585c2c3d3609db0b6d88f5a67af1de318ad48f5e54ae0c329eebc2f745baf31a10fbd4d75e110a0cb892ebc5b4c1456092b0b0585c2c13b616db0ba98e35c16a53ad78fee85b8c4d961fa2916bc587c154a16ee966bc7b4c2dce17e7178b4e35e13c62806946bcf7cc1aba3ba4906bc31ec552208bb04ce892c24eaf1fdd0b6985b2c3d960b0b04458366c2fb6255794f8826f272af1fdd046d8336c2c16090b0f4d821ac137a1de30b224a95e3fba175305a98778c2e2609bc9a2bc7b4c3c8e09e7142bcbb9c10693057845985a5410693f9785e48c65465a937978b69879cc1ae62b9785a98e1c414c523978539822ca7b2f08b316cbc26742fb935978be48c34417520c951aa88ba2a432f16d30b558276c73d5369784ed89a5e57720a629d4bc598c555a0c78994bc2f2411b633b90b05857c44e252497858a82d52712f1e311ebe4a25e192a0931041a8aa2c1ae12f178b79822ca6e2f1f7b0b7d878ec15761f270ef38f45e74861ed2968bc5b4c442e3c72928bc5b4c4cce3ae71d1d822144c8e30bb1bf3858dc78e6168506c78885e19720a2b0b158582c121616ab04ed832ac6ad60c330672831e26fcf17c90f69820b43f9a174f04678207443ce0ba90fbd85bec3c760abb1b214879e6c56175d19014bb9e17ca08b29b73ce16c17da30069d73c22144c8e32e7860085f246a8e2ac70f20858ec16761e3b0b9d87c9c19f609e705d48d80452061ed3040e82b242e9e082d0be6858dc119e175d06988777453060b9d0b4a822ca4ccf0c010be4822a4574e36010b738279c3c76173b0f3d82cec774e0885065c889446a8e2ac70f204ee9e17da39ba95d3ccc9c160a3f27132385b4c514e081d0ba7820b42c6e3c73123585a142c160d8f0b558276c1972356b0619858ac19ca090b0655831e2514f1ed314898a42c73753f2786008991c6a8e2ac70f2087b244e6533279e138363c2e0a385b0f64830043da626471aa38ab1c3c820b3b11638ee942e760af31913c279c610632e09e13cf31c504e0bed19dd82214650d2827860082214438e081d0ba78991c6a8e2ac7041685f343c8216370467858ec16620d510f1d85eec12e121c79323830046a8e2ac70f2089eec458d2ac78ef085f84728d22c793a385f22798f0c010be487c2459763a470564822144c8e31471aa3879044e8f163b059d878ec2e76164719708b51e2ed208349aa3c30443fc239478ba7820b42c6d3147840a85c54109e16c5142c829aa4c8f2251065c4e91e17da378719dd8e11c3e0a1e8f0ef289eec106938478be4828242f1e355b1ec3825a4106937878b238791c3c76173b0b1d835ec73753d878b69820542e2a084f160385b142c16166b0b2d8236c12160a6305a98576c5ed132878f69877243cf60d7b0f1d85cec190e0b870b738791c194e330704f2820d4740e0a951a504cc1e2f921ed30bc785e146ab63a070baa85da42fca15dd0459823cc65f60c2504274e81e106a08150b8a8213c5a962c078b69829ac13b61ec51403c224c186530078be48229456f6178f1aad8c3ec3b921e7b0f1d87dec190e0b8706b382ea42f0a0c950b6987ab465f6084f06128e52c16260a731f0c4cbee2da616931c258236c2c160a6b04ed8b74c3d8930fb860085f243e122cbb131582ea46db60cfa95bdc30042f92297b0f848b2ec4c560ba91b81833ea52f717c90f69877243cf60d7b0f1d85cec3ef61efb0b738791c17521f69064a820d42bca08b30fae830641262163710958598a4f7708150b8a8af2c109d33bb9edd8e8ec63753dbb8be4822a4522634bb1cddc300441761dc898ddc30045722173b059d835ec3b922cbb0f20878242f1e1f251c9d4b2ee10922dda9a5dc35ec2e7632e111c0887aa61771609129d482ee18120a090f2085e3c3e4a25da9d9dc300413da3df30604879027a7715f5049c87cc43f41253b9d1d8b0ea72770c0115c885cec16760d7b0ee4824244bb61e409d1dc5f246c021de7055d85bec5b352c3b9d6d8a76c4fb6178f0f9282fb45722173b06bd8976c3b9127db85f68ae442e760d7b1040877245bb7084f05928976e3e1208491d154a76e17da3eda98edc20d42bca08b29f6dc3004572236db8b9d89b6e167638409d6dc30042eda) (ReplayFast.packedGroup 6 0xb0b05158342c1b3678c0b5e0c5cdc3f9a0d1eb9e0c298c57725580b1e0c30042f92090917b78790417520ba10fbd878343c760cad1f4756706179216d30fd282194183e1df30b498298c138a3eb10b2d53b06179216d30bd2831943e6e1f9f0697877cca5814ac1ad8082674d10152c18bc891e02c5830d590f5c50b0662422222be60c20043fba3bf71939826f42d721eb9051c8cfdaf1831fdd30a08c7fc74660a390f5c82364137940c185ae85772fe83080105e4823c41a1e080105e482bc416ee1f251d5f56d06e4820aaf05df85e44136d534185e48b2543fa21f28bea0c5b4c186630791b4b5350613c609b2baa0c5c543e721604b2a0c79ec3b914541914582932f2831fdd0b698258c1ac60952b8a0c2b2c12160b8ab0a0c200474661e810fac87ae2dc8308550f0c82f242da61f29043285a7c12be0cef242082912e4830bc90b69858741a3a5b8105df571061826232106395310643fe1e40ba20cbc0cac023a33041c8d54af08331a10b1d561061a4a172504775210610021fdd046c87d646f0140418b698342c4cbe0b0b0f918fb7aef030c130b6182b4acf030cab0f3c51e062cc62aad0b3c56e062cc675810f4652e06107a1ed305d185de412f21fb31285576063ff20bb8b6c0c598c2d1a758191028796aab031fdd0b6987a6c13b60c3b198c826f2930338b930c05c60613c61de32240586062ea60b530ef193802bd0308db056d8582c16160ccb0fb58bc0c16a97a819440830cab5031ed30fbd85bec3c760abb0f938779c17ba17dd05ae8ba4299031ed306538279c5bc215dca240cba7c5efd788184b485f22b10326db06005a2062f924f010b9d835ec3b921de905f4820d44d1615dca780c5f243c8e0ca7041a820642bb97b019da98e8cab6034b010b9d8bdba96031ed30f238279c60ad63018be485d7417ba1f270653878ec2e760bc706bd87b342bd21dc8ac80c298c2ee63b430b2d5c4063d3a2deea880c7c9c50816101af00877228203392b3f00c282417515e018be48fffc5b014e0186498c97aec03173b15b555806100231ff1d1985c943f620ab90bd8823044fa60d910f6c50806114a31febe00c5cec1676279ab600c200415c20a0d0b6087ae2c8031e570f7089182f003160905d456006107a163b065d878ec15761f6706d38f5fa7fff178914ff4bffe107a163b065d878ec15761f6706d38b18c19a52dff84738adfc15860cd29cffc30542ff129ff860482ea263ff3a330b5c487fe6dfe17c89f7fc574413a20aa29b7fc58ec16761e3b0b9d879ec19f61dc90b0487e24175124ff840087d84181a0a0d0f26833041b612f7f9edf85b4a6eff0c930f898877a76ff177505364adfe107a09a704738f5fe11fa0cd30efe8234a4aff083d047a879743c1a090d05ee82ff43e4e08fd0f1d87a9a54ff0af50f204c9fe3cba3fbe913fc3004176a09090f06891fe17421e409c3fc597418d9287f85e2836542b89207f8f1d879ea7f7f3dd70be48797464060c490fc48ecec175123bf86ba829b27b7f21df04e98ecfa6b7f1fdd0b318596c12b6160b058587a6c15b609bd045289122757f2f3f10ef8e3542da608db056d8582c1616171b04ad8298c12e6167306364bcfe633e16629b9fcacfc16be3b9e9d9fcea7c3fb92b3f840082f243fba2ddf0f0882c443dae0a010ef989f7c187a16630f2d8256c12160b0b05758206c2bd60adb045287f742da62e9f05a985d4c15661f030f7187a3470b127df8b318256c16160adb04528e35443bd2ddf976f878fc473e0d090f9287bba63bf3d4b19394877e7bde2c9e9f6fc776c18652edf8fee85b4c773e09c30ae187f3c17fe08630b2d8256c16b6160b05858222c14160ccb0af58592c64e60a0d11af8ce7c176d235f84008bc0c49960cc10fd84957e7096089e9cafcebdc2fb9295f989087d841a1624cb05858b54a6cbf3af705ee4997e14162c5f06854a97e4a460c0c992fc7f7444bf09bd1e2fcb52c3d352c5f8b0582c2c2cb61ddb13cf4a17e3dd615eb0b0582c2c13b6095b13cfc930c14c53b9f845288e7a573f08210f404ce7e17da252e91cfc7f743be6369f14cf8340c71720b5294cfc298c633f095b058582b6c48912e9f9d0c8b73a6d3f3def114f8b27a753f09bd130789a5c3d35229f8b318bb2c12b52c9f8b69830cc792a160b1a1b85d4c70e222409f8fcc60455a21dc89b8fccfbc3ec23c950b058332c5e061fdd0b6987a6c783e0a0d0af5877ac1616170b04ad85b6c14c60b530ba9859cc1a0634369e0fc20043fba2cb90660826f43f620c4b0b2582c2c111615eb05ad8303416060a6299f7c932c2cc523ef9af78298a7bdf2d4b04ed4b7be2eba15dc9af7c5b4c3e4638c09cf7c30e4137929ef8be48bdbc17521f7b0b7d878ec15761f270ef385f7469de0bdc9e77c2f7456861f269a77c8cbc3da524ef85d085b3271df083d1db787b4a61df17c90fb38cdbc48a12f6f860082cec1af6352a9db7c7d8c11c608d299b7c5f2411ce0ae70b9d82aec194e177b05ee82fa43b91216f8f698264c3ee6366f8f9c824124cdf0c010be4826ec3cf616070f9387d9c3b9217dd05ee82fa44e160ba9047d833ec1a76173b05b38a6bc16f20bc10f208b604155a0c4905298234a535f0c010ae087a7419a13eaf860085f242c761f7b0f2082ea417121dc906bd85cec3c8e0ca7041a8206417b930af8be487794565e17790f03834ec114e33809597c79a42f91332f8b8682b32465f099d0556822cc11e608d29297c8e042e760b3b06bd877242c1220d713cd4d8be2bd20ba89317c57d43d4616cc9517c5f243cd22f769117c30041ae2390b1e1c4d0be3c7617bb13cd4e0be2f921dc904b489e6c3da60c7b1548822ec10e624b095e7c58ec3ef6250091e7c28d42c6a17f496e7c983c14c535cf944b820d4764609470b18822ec79ed3ecf8f938b2045b1d36cf8b738779c3c760abb0bdd87c9c2df62e809667c7b4c152a1f7304798281417ba31a105834fd3e2bda15be97a7c57b4197d374f8af685b7a4e9f1fdd17478ad3e7a9e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1662a9f8c596c12b6160b058587a6c3c567cc0a6f8d67c4106a55f18be487b4c2fca176918ee567c63da6164706a3878ec157616e70b53822cc3f3a17dcb778c2f242da61ee10ffa87bac13d615eb05f58a17c2c16090b05858222c2ce60ccb0535825ac18961f6b069587ca45e0617b105aa87ae419d216e50422926c2c1e31ed306ce85f743e4e08a70f1d834ec2dce0be7045985f9414265c41167052dc655a60cb6b9b8cc89c3da55371865d8de0c11f943718b5c8e7bcbae308010b5c8bf64d4a175718bc89b602aae30caf0542859ba8ae32f0324105e5c6175e0d1f0542824bcf6022422a8b8c7a8449dd61718be487b4cf4e20ba90fbd85bec3c760abb0f938779c7b2d7a718bae834c464060b89060082f74774a0aa70f20822ec2b820c7b0b385d1c6175e0a850497591c611d6170b06ad8598ab0e30bd90ee25a1c66c0209e70ef385cec157616fb2fd85fec6820217c8afd8c5f245ede7800a7d8daac41af577b19e208aee447ed67b185048ac0a8f6316390b05820aab763080118ff8e8cc66961638a9d8da7442e7608e73ce85f6c617321799065c5b6c610021fdd0bcc87e64432d65b18f698ebdc70ee35cf174885f729363161504e25c6c611da1df6a8d8c8ff49aa161b1b4e888ff42e765eb186bd87d1caba14eb1b39893544122616c30b1d82b4c3c761f66b558c5cecd3a14ab1844295cc43fba1ef31b008d6fc2dce09e70ef3830f4114a1e3b0b9d82aec43be377f0f3d85bec6f2e0b5330808236c7a1e1776b798c5f249ca21ed2bb98c5824a4415731845298cc2ce63083d26a8832ec5ffe0abb0fc98c14ae6630ba905c487902c66357d10f4c9a7442e760b3b06bd87d1c3be61fdd3918968c4137a1e9b06cd8582c161608db0eed826942d4a0b770bbb82d4c2ea609e3044989902f46309f50f20568c6134a0b772518c236467ad7231aae8877dcb06208610f70830dc1a12252f05bb8a2ccac420d5905b28e55ab063703117bf8b2e4517170318efa820b42f9a7cd1061b85fdc4a5e371730808e84aafa31e993b689a7442e760b3b06bd87d1c9ba243d10b5285dda87a30c3905498a1fc43620b52a6e8d03443bee55d1a6a8877242c1263c0bce8c582453dd59d1a22882b4ad3a317c90f69833ec194e09e7197082f74133a0d9d2b2853b469aa24f50bb68c7f743ffe09f312618576c12161f1b0b4d983448ca21f031c3f50b464ea616b8be68c30042f92082d0be6830dc2fee1fe10ef08dc5c3c820b3b196885cec7e060ba8b068c324c14d940d186499bd4475fa0b52b7a8c324c477d4f518be48b0cc6ba665510ee485cec19f60ca7197082f741ad20be905d450d462dea1ef5047e829d43c814d51860085f8418221e40b2a8c269c11ce4250bca8c5f243da61ea704d3878ec2e761f27067d8279c65c20bdd2728c5e74173a565196f082ea2cca3175904fe5194619263b7ebd28c23f414ea2a7eb528c20e43d014a5185f09c94610221e40a928c7a04147209bca128c20f488a22dff0569824341a1a1f830501823f288a32c63041e5e14610021e61047087a0290a308fd0609822caa0a30b191e7882d2280a317c920109fa445722173b059d835ec3b92539117b782ea43ef61e3b0b239a042a72317c90baa877a4ab220ba9041687f3461a208beaac8c5f242eaa1de905d487dec61a21e3b0bdd89e6cc32316b70be687adafd231df30f169a244cd220a4f384882e7acd2308010fee95244173217990fcc821643c2e0c7705e7830bc2e9e08ed128b829546dcd5491a3b096244a1220c8524085624611da16deb448c2b3c197e7091847691d82a1230c010be49404417521f7b047d833ec15f61e3b069d85cec117609bb0bdd879ec2c0e16470f938219c2f8e0b3b0b63877241a1209092bb09dd845b021e410fe087a8417422841040085c3411da1df70f2b822fc13de68110baa9d044115e0ad105b2829c42cc63b530b5b8796c3d021791048582b64cf017411929785b342fba260b06688201497016811ad40820d29023252f16c55c0465562095aa808c7da45ede173b04238329ce2024ac106b285d54aec2776134f08d15c3dca0be5053993204113a08ed04f78598c2da6165b0f2d8582c121609db041d93504186569e184768200417921fdd0efb8795c117e08af0b318596c3cb6160b04858332c165609db065582bac10361f290fc8859e43cf215b93c7097c84113a0d8d0b6087bf42b6978e18b6987f9413de0cb304ce85b64186615dd183c824543e260c5d2c805dd8611da15beabb0c23b43d7d67619a20830028ec34f2104528221490c25fa105e485f242da654610f0e824742eae080f06bf832fc94c2766105d492b043dca1def30c08236c2db6160b0b858282c3d36092b3e605d9863ef60cfb0f1d85cec3cf61dc906849728294c30aaf3a3094884136e1ee10684877bc1ab23db130c05d1864a5e5b40aa30de1841a1e2b3f0f5f5e1861a1240a124c0827ba90c308010fee828d42c6a16df185c85fd2bf437ea12bd087a7491426aa0abd0c30042f9241a105d487dec11f60cfb057d878ec1a76173b045d879ec2f8e0b3b0b63877242e1a09090f84879045b021ea105d0967041a4616cca0d0dfc845edd7ea1bd5093b041562166306ad85c2c179608eb119b5ea863d3a62a13550c5f2417521f7b0f1d94402c5432f6f0b9d8329c5bdd5ca18ef7824243e12618116c08236c163e160b0b8d85a4c18d948a197b79a2042e760be5264050286fe82373ebf90c5cec57215f21a64085794d1014f218fee85b4c157a096306b18774c17a617d305eb8223c167a15d30adf8794c11b60adb0b6d8582c1616170b05058332c10b60c4b04ad877ac8242252f0fdb50486190a3fc11d658298c49fe0aa2bb10c2d043d0156218b6985d4c16a6274f04f187c4c5f714a218610828843b89522195c88fc7c45627c00be10c5f2447023f1f0b9d82cec1af6279b1c1785eec6b162450b410cddfc16a5482184008c7fc746608391629500865722173b059d835ec3e8e63c10ee455f062c16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c399da98c9cad8731df336ec8c2e4141a0c0d0b5a8b52cb07308010fee8282c3d3674d8a81cc20043fba0a0d060685ad416ea0c8317a987a02afb308010fee85b4c18663b5304ed8776c2c160b0b0f758366c141a4cd906065b766156a3304a6ecc2fb4956175d98bdd821ec3c76173b0fbd97ec2b3b3313705225a766545e20d706b8834c44eed61d98b28823e283b31e3b0b9d858ecedb16ed985f697ec29db33bed0bdd5db661af66760ab6cc329cb41166d98be487b4c14ca1665041a5ab6616921749040082f242be20bf1168c5f36610020bc90b448c06299b316b53a6cc26f416ea1e80b26cc2004190a3b53189097d64617263590506830342d6a7f59869087a02beb30d5512618276c2fb6160b044587e2c3dd61ecb0fd8830341722099117b058d66dab2435994558bc0afab31df33994954a2dab33e230bd853566e6521fdd329496424137945598b0490142f2b3080105e487ffc2e021f010440858443c220911068882c4416520a17048b82e5c18ae1f57056b8275c2fae0a010fe4858a4110a5c58be2cc5824fd215c59a97482184ee321e9939cc85db4183a1df30452912048b322f7f3acc832cc3c06089727cc95e64102d4f998f70820743cad57998f698d53c1166264f0b52827b4134624b6b9ccc77ccf0327a9926cc87b84102e6e99129753666c3621e56baccc7f642e46354b0531516668ed24481254c8f2542e2e160b054285aac3d3608971410877e2dd330ab10b428d1cc112e4a993bd89f502f5331fdd0f129ca6444bd4a99867291e02e53316a504d287a5c152e0c3905498b52c2da60a6b04ed9426413a609e304a982b6c1616095b1d10542662da60c33174f85854164673c106d687712ee331fdd061e833f4d03208170f708795c3d32081d1f1182ec41aaa0b95042a859542cc662e90b2d8796c12b617170b058242c161616ab04ed821ac10761e2b056d9e064a43216a504d287a5c152e08d90ef1859146bae0cc504a954866b0320a85044b88fdc4f9209f904d982f64113a1e973b008cb82f0331dd53438560662c124020b40cc2ac4133240190bb6877cc4fbd4019adf48598c3cb6090b06559efa468e65de923f4ce1dc6c017be98bac829e2b7d31ef3062a8930cbbd209db1a398582c11561678aef4c20f44702173b0fa38269c11fa1df30b318796c1216081b0fcd95ba4cdd209a5054b89f7c11b21de305fa827f2add34ae93374c795c491608b50b4682ed41aad4ae99b309dcc41aad52e984529e3a2c5d317591d4b50ba63fba165b04ad8582c16161e9b0af58a97ac9d3173b059d9ae22f1d31df335548795ceed260e90bb6931a2c1d31fdd0b318256c16161e2b056d8cf62eed34b69112885ae48ed31fdd17bf85c0c11062b96a5b4c5db4fad173698fc58582c3d363dd2a1b4d37c46b2d7d6986008598c7c46165b0f2d891842c16090b040b87a6c15d6081b04cc9d824112e168529348d804d4d20d571e8b87c9c7d9e1e3b040882f8444416a698f469b604125a15b4a934c300413ce354f0b9d8204417c22c38a634c30043fba79090b8b8598c7c461e5b04ad8918412160b0b040b8d1cc10361e2b04cc87ae412b21efd046c85a34152e0d570f7282d44134a79a91b0085b9c13ce1e3b0b9d85eec1676097105b882284e4a179a9988885e742fba1f27045382a9c2d4e1e3b069d822ec15760c070f03831ec1a8e097904b89760410696aa98efa974a4f2121717399485db42cc63e230f2d8256cc802090b05858205c68e6081b0f15826646cc21eb906ab8236416a20a9704d28e2c46c0216e704f3878ec2e7617bb059d9ae2416e173298fee8598c5172095b0f7e8ba32ba5360c90b8b978a42eda552997bf994a63fba6929058185c0c5e2169298fee8298c50be095b060682c2c190632b0af14c7f742da65cc9192f96b2414c6285f0b2d8796c12b60d5b05ad8582c12160b0b0b858222c1b560d6b0f4d8276c12961fcb043582bac10361e2b04758592cec1216b90f5c99004112e1dd90641830e43db208171a3987fd4181a31370f4b87e1413321715059885a9493920a7306198eb64162a236105aa834b412921ff0a4e4cd15c2e7623fd054387e1c2f0a0c0126f8996c43f8a20d70650825c4f59316510f2056b263fba1703112885ae2e59317dd2964dbcc417b962c9866382f1c2e1a1eccae64c5f543faa360104f385cec1676166305ad8222c2c966401040b94326d7123876b064c5ee4fe9140c9859883012fe9351490b3187f742da61fff0b2d8796c12b6160b048582c2c18360a9b0f4d830ec15d6081b064d878ac2bd609bd0b5c8320c2e060c0d04a68597413a60b7312b054526ee12080105e4941243c220b1105eb828043f9216630fee87ffc2cb61e5b04ad8582c12160b0b0f4d82bac19361e2b0af5826f42d720c830ffa92c24b7020cb52804833942d3950498fee85b4cbd12518906b182d8cab1216b90f5c82d64e711478985058582c11b67940b5c4c30043bc27988b9c4c20042cc6165b0b058282c2e361e81059087c842cd95589849585c2c2db67940bcc4c7f843c815989840085ae43d7208391051546262cc661898fee8596ce6123470af44c2004179208f105788223c78be1fdd04de8598c2cb6095b0b0582c2c2e361e2b0b5c8220c1906166ca644d6c243fb9748985e487f742da609bd059185c0c2d720a2b0f158582c161609db0fb5830cc2f4a1fa505aa5dc263fba17570407823fc78be5b0984de9cc242cc54b098f16876d2e61308010b2d8256c2c160b0b0505878ac2d721eb9051c8828aca131e2b17ec8adc2f213175919285642610021e9b0bcd8582c11160a2b0f7587c2c2d726e09860693826d8022662bb04c7f74504209bd053187f64e0215a098be482f7416ba175d2904dcdc417516209a60482b4a8413440905695f0262e760ca704f38f45a9813083d0f698364c2f264850a204c20f43da61e1305099202611fa099304595402610020bc90440878441a221ed705eb85c5c2cf208ab06558582c12161e9b0f2d9cfc67246) (ReplayFast.packedGroup 6 0x17c9041e94f94166a173506cf824fc3e7e15df06d297694e6d260a50f9787ec42f620c6f054885b44150a2b111acb96a041752175d1e7754f96107a1ed330f285df41666167f26f2c369471de1f670473878ec2e76163b0653935442fba179d187758796b5ca094f0baf83694f3f266d9337297694165d66e5854287ebce6d260a4ad72c36941802083d23b28316414b2165904178333cbb4a736930528263c3f6217b105c782a442da20a853fb2830142eaa0a9527d25fd96160e17070f1d834ec3e4e08fb0f739cb228ecb083d0f699dbe4178617c30fe18208c10fa1e33063f985949aa217e1049d834ecbb4a7369305287fec2e0e09af0bd8989942edd616586009719413021fb53b3297694135d76658ba8821343d8e73693052878ec2f62176f0bfd82c1cc4cb16d105429d5043c095c65b9b485ec42da25da504d7982942ede0a851857899bc3c760b071f5785d543c094065860087f043c826301138553e96d54a3596bbd2c3694edf157a584ed8576c3bb6160b048582c2c2f960a2b06158342c1b363aa33afc57696c34a24c304ed8776c2fb6160b05858222c3f160d0b0f6587ec4d14a17b0b0d2dcda43f6217b13b528ea8cf2124c88bb52c366c2f360b0b044585b2c3e1668a4b552c5e74abe217dd1d48825e2c54b3b53241050a96100216b9049098502d94b09db0eed8582c16160a2b06858366c754678c0b452c200417920d910f4888f4ac14b17b12052c2f247a8209d123928ea8c47465725964a8d5043e514725840082f241b36179b05858222c2d961f0b0f948d5043d015d258f488a34ada4b1e9b06cd85e6c2c160b0b04458352c2d961f0b356c524963f6217b106c887a444fa5412584009c8943fb95e258fa399542dc4b1e9d05da85f741a1a2943065351896f2a26e4533e285cec3e8e79c4b912c28d42c6a1e35058085cf4cd895c258b1d82cec197658010f1d85cec15761f6704f38369cc41148258f4e82ed42d5950258f6987fcc17e608b2bfe2c2934ef8a1ec71df68d802ef8b17dd17d082932cf8b0b3b1dd285cec19f609e737988cb82e78b16a5308054f16878a79c4b1e2c2694ff6143c5841e87a74176a1e0d1245823d411fa162d0efe85ab2f38b0c01041e83434121a17b50fda9e8c411f941c58be49354416763ba50b9d82d742eba5d04b362c5b4cba8a674506aa821545e060ccb0f658582c11161eeb0ff58596c3fb617db2ba29e5149aa209df0b1d82cecfe0a1e3b0b9d85cbc3e4e09e70542821bcbe0a08c31fd055d1675a616deb3a2df514f28a16df39a28330c61723ad2b9a2c930c13b6160b0f758eb4afa8b664504ef5751611861df324a297914f28a16df185c87fd2f28b4d51059d85cecdc89494597818332c2c161eeb0ffa960142dbd5e45a4c28277adc8b0cfb06538279ca59232e0b322d2614b30a1df305e4996143d0a172f04618598cdb02165b0f2d8256c15221f910b058242c16160ccb040d857ac3e520a8d0fb48227465c2173b059d99e1410c242850ffa85b7acf0b17dd19708c9fc3e4e0aa70b9d878ec1176167b06bd87dec18f61dc93080859c43c621648b2c2c32dc810a61b10b6f566162eda52851ba752616d10a0cb72d4290612c30b2a2f3e10506168d0a08c30ef99da14a5726684bb42c5db4103a4860b342d6064f8b14685860e94ae44a5d5a85b14285b7c19da5284b942c7d0c90c152858661943e2c50b1df53e4250a1694a20c00be42c7b4ca90a38771d7b8dd3c63ed548586008204417c21e411ba79a012d10b0bed30429606410c24704b042c5b7c810b1ee123825fc162f22168caf82c7b4c1966467904d9822cc113a40c0a382c2294da097b0585518298ab60b08f50f2e82f743e4e1e3b066382f1c665d7d0592e187b4aba0b0cfb29045b416d20a0ccb0f658582c111617db12618230c792969058b269441411863e22a882c2f242da617b10fd89afe42f220b91043785cbc3e520a850f749e0142dbe3873066187fd43dd6285f0b05820ac10b609db0b1c82a8c498609d337785e016b0325805a6a89a01616763ba50b9d82d74c00b737115c8500161b4a7ff98f4c9dbe2bff31e3b0b9d87decddb177f9840082f242f621fb104c882e4447a56bf985e48f50457421fb0a9fcc5cecc7f30cfb2b6c50fe63d320da50aee87c9cd3f20ca6bafcdf3e43d7155f9bc2885ae4f1f21eb8bcfcc591c3c8e69f98f1d85cec2c761f4726a89954283f317f904fc8a0842eb209b8a77cc7d64d4a176f9a768858ec16760cbb0f1d85cec15761f270fb38279c1b4e3a62a17cc2844b0317cf9840087f743f6248213c6096ec411820c3d0f6c5e3e610020b490ba482c8415821e80a87cc20043fba1df539bc8795412aa24c304ed8582c14561eeb35bc88f3cc7716b7984009f6c43fb973798452975e2a6f31fff052785a7cc772165eaebcdd5e4c772088524305d5e610021fdd05cc85e646bae088511285a5e610021fdd2d3c828d42c6a169f0eef828343dd6160b04ed8930c110a2efca33cc5b4c15660a8cad3cc20043fba547905cc85e64149e0acf263c825546f4224c2a63cc221444a20ab8aa3cc7ffcc7721e0f0b2f879fcdf720ab5050687bac2c1609db126182214dbb16fb9abdc822145a967bb8abdcc27cc2be609552bec5eee613b624c3185c82834181a16b52c1c58ee6179216d3205c858743c3a091d068e8203c3be679b8a2dcc2d74c2e179b984429c6e4156a31df13025c6e63fba72b919398282c3c161f0b27008582c1216088b0b2d87c6c2f360a6304de82c0c10d972b984529d2e2a5736b89315cc58ec16761e3b0b9d87c9c19f65a08ba5cc7f74110a590904de940e42bd60beb05858222c12b60d2b2168502e6110a080105e4984e42ee21f710478833c415e209290b0b829dc11ee1ef7060782c3c191e0a290f4c9e4e410c265390f2a9f562ca736dd921748598af2734dd90f128269416ee1df325188d6fac2736c3905e485b4c3ffe5c390bd287e9410521e29193987b8413c20a0b0b058772c16d617190ef98229416a9))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17bb063d878ec117616e705538a7dab25b17c91caf8d97ce25b0d9d1860544b62fee17cd0efb504b672be3ef71b2f578b6105a1fcd045f538b62bde1fcd059b558b6182a5870b316cacbc1ad26784bd16ce8cc99995a2dabe698612d45b1fdd050587c2c2c16088b051585e6c3d7216b9046c8e7bae85b16fb1b8b82aec3bce3600bc16c2d941ab20d44b416c305417b230ab1845540b62cb6095b0b0582c2c3d361e2b27e6c868c63fd77cd9024957e2af9b1dd51b0087724685e16e6ade6c5f243da60cfb06538ad04163a171d0f6e5f7361662304aaee6c30041a1a090d0fda8a9faab9b08cd0568877043c1979cd8600820f41a1a435104865c7364516218ea8e6c7cc43c8161cd8b5282694183e0cef05f191b3415260c3915c587b128d9b1fdd2a668f52c999a0a2b0b158582c12161e9b0435826f411b21644a666c5ae410726140aa66ce8cc14c20a0b24208582c3f561644a466c5f243da60b1d0f8e85f743e4e08a70f1d834ec176a1ea704e388a2c2f197b4d8f4e85f743e4e08a70f1d834ec104e1ea70f1394f12ba9b464d0be487b4c829a0b1d0bee87c9c194e1e3b0b9d858ec1af61f4739fa585365e0661a4a0a6d9f14f6ea79510b9d87d1c184e092729e259936119655f8a326c20f43da617c30fe185ccc9899724d9d388bc84bcea40a511a55f136518624c33c849d822989b644d3a26c5cec16765eb0b226c5f2419f60ca70bee85e74c6020ba8b826c35c413421e40b026d45c41801404d913f920947d421746b7c6c5f2417ba0be9138555e36194e2840b3c6c276c6bdd478db5c68e8ccd4ea7454b5c6c230c871a1fcf05af82ffcbd19438d8ef99cda4b21a2f030fd885ec42cc6165b04ad8582c16160a0b0f15820044902420120c6c230412421e80af46da234821a17bf043f877cc118608a52c869cda45e065da525fa955c41a3e16a533428d8042dce09e70ef3878ec2e760abb0f3d85becc201688d841e87b4c138617c3041185ccc2ede1df3046182294e6d2590d178185ec4bb4a16d125fa826bc193e0a850b5285c543c0a0b070b8387c1c3c760d3b0b9d879ec11f66100ac86c332c3d96160b04458596c2fb635c2a086d283419961ecb0b058222c2cb617db046187f742da634531ae15a8362e767b74a506cbc0ca7ea17c90f69877cc118608a539b487ec415224bf53bfa82c742e3a1f1d0b8f827742d4a08a70653834ec2e7609c716c087ed43f1977f5bdba95fd6cf8a173b23fac7d1c184e092704d394f1297eb225131525cfd644fe1dc8a9fac7f741a7a1df30461822947e46165b04ad82d6c2c160b0b04458282c10561e2b0b25915c4b76161f5ac7a8270c2bae170f0fe782d7c3c7e177f05ff821fc3be63f2333e28596c16b64d510b058222cd4ea5d7506658592c14862f030bd882744114a3552ac7ade9d4ecea2f032f3a9fdd2a1eb0ca704f38d8047a2d7f7585e485ec47a8209d10f9491c946a822b4f164a5edd613ce7e74adbac3004107a090d068682bd419ea17b529b887902baeb462533e28d8042dce09e70f1d85cec168e09a73ce25a5d63c1a0b470fa3878ec2e7616e73f3acd804dc895e759d1987c2c786628a0bb3ac7e2c74e2160b0f4d8ad3af4eb16cb293a8bc82d4eb1df31f91972d42cb5527598f88ad3ac4eb17c90f698302c8d2a75b505d2829942cca0b970fcb82bdc129e099f06cf8297c16be175f066f82b7c3d320da53cfc820d498aa51950b2a87954e6d21fb10bd89f9543f5e0a85059792494ed4a160b1d518f252eb6b083d38da82df42efa08370b47859fc3d324de4b8dac20f43da67e3504be835f413860bc30be187f0c104609d70eeb87c3c1abe163f05bf85ffc18fe1e9906d29315499695cb58b058282c74654cb58be49cda4c16a4d51225ac58ec16761e3b0b9d87c9c19f62f40a85ac9d0417b960b5b79a87fbc8e6a172530f25bcd6826a47350bd89ecd48daa176ea39ac5954a3297b358b6885f24a32a0d250b2a8327c3f6220810b8a82a442e761e09067d87c1c2b8e40650f0283134150a179d04d782ea43ed25d24a09ac290cdc497e35860085f24107a58d5061a834d4166a17350fbe8315c2cae15f70f4f85f7c3c7e173f0aef87a641b4a6e453fb285cec3e8e1e0d0b0682184148651950b2a879541a4a17250f0f87bbc8daa0c6f3aea8592c11160b5b05318348c6e2e63d50b66822c4fc0163d585e385f1c3c760d3b0f9387b9c7a2d75d58fd885ec4152216d1158896b54c3aa1db90f7282a146b2d61d586038281c3c7608bb0f6387c9c15f615e7296487e328dab3a713f2a85ec2b5ab17151f1187ec415222b11366a82a143e5e2d4b24925b3566b2e1e050f728348c3e5e0a6315dc92492b1ab1e990600820f4c12a5795052c859643cb20917058b8793c169e1ecf0fe7858bc2f020ccf37229fd941b4a173b0fc393154a32a1655069285c94189e1f8f332a85ec42da27e5505c785c54180a1fc50b6a85e247ec57e5585e48f50413a247251d518bc84ae4966558fc58592c2c16088b0f4d8276c16b63aa3129082e3c2e2a37173fca87f1298ab3a333a2ac282c1a161f0b0b0582c2c1116165b0eed85e6c49866694b02ac581411aa0d04bfcac5f241a4a172506278b90c3f1d5795bbd2858442f2e0a5705ab8235c2bae1fd706d29f65410c26314becad46541a4a172504cb85a5cf8126595841e8269c11ce2dff222887e4c48c60ad2a8cad72541aaa2f03066585b2c2c160b0b0b2d8366ccd2b3aa30b3151a562f921ed3058e85c7419ae160f04e787f7c3efe16ff21fc572563d3260953f8a85844122e0b97062b8275c2fae795906ab9e51414864624b04ac30042de217c8bf8ac30042f924c150620829042e221f110448832443d520b570eeb820dc1b4a4314b18adf024bc494315aed29cda4c14a1f17064b82a14b22a162305ce82f946d215915841e9f4142e7609a704738b7fc88a20ad3350a823f414061603051182de4109a0d07055d8771ad42b083d0f698264c1b060cf5045985b343dce0d3b0be3530561802) (ReplayFast.packedGroup 6 0x1ea904d48585c2f2e08d70eeb820dc96da6e03058285a143d0a0c970f8b950f4a07a24c33d7692772dc0709710bdd831ec3c7608bb0b7382a9c85f95a0384429b00ad4070a0b0f858582c111608db0bcd85d4c669e26d8b601c5f243da651fd058e85c743e3a09cf0fef87dfc1466093322fe877743e4e08a70f1d834ec2c760bc70b338271c18ce6bfd35c4985f2d7fb083d05d185a143d0a6dfd0fc68313410060922b6fec300417461e510438931b43c8145fd8bea9a7f4c2fa49fcb4fedc7f493fb0bed04ee5c7f6daba1f26a8fedf3f4174a1e4f0f4f8357c11be4efdbd7e9ae2417da67c4b37ec5f54e1fa3600bd7edcbf4b5fb17d504ea82fb4cfb972fdbf6e901f46c0242fd85f68f45af9fb763d0f79833543baa17d5060585fcc10165b7d04309ddf411ee49ecb87ec5f242dce1de71fbe878ec157617bb0b7d956b2eefb407d188091bb4161e0c8f1b0056df63da6513d2cbe829dc11ee1ef705878323c116616e704f3878ec2e7617bb059d9ae24a359597dabde93af4a8fa094f3d769d9f2c2fb1f270553878ec1176163b063d9c4f2ecfb0bed0484909f42e76087b06b882dc416620b510fd792774165d427d96c08287c1a12384b05779ffb4e7d9547d841e9e1f42efa707cbc3ec20f480fa360106be9c1f6a35a17bb2ffc821ea80fb16e70ef3878ec157617bb0b7d9aa72af7b0c010be4820f43da60d35059a85cd41b3e093f0f9f85ef4116616e70f738779c3c760d3b055d87b1c10ce17c70b7d9faf42f3a16dd05d4834c415997ebd85d187e34df5a178ca75edebb4c17a17c90f69932f4d712082f0f17822cc3bce0abb0b7d82fb43d3a5cbda85e8d682d97b62dd0ba9532f62c760b3b0f1d85cec3e4e0cfb0be482fb43d3a09dd285ec5824618160bd8be487b4c3cca096504a782b7c3bc26b890b1d824ec3c760d3b0f9387fec2e0e178705b382fb43d3a09dd0f2e94d74107a0b310602878142f061f39042987d241849713dab7683002a27b1ecf052f85f7c620209e70b9d82ceca191763da91e87b3c14be17df05bf833fc17da67c5221e9e272a47b59dd05f6970f411ee543cae1ec3004107a583d3c1e950f664e6643d8ef99ebb2887b09d533ee5e0f614ee56dcac1ec2cd42e6a093f0f9f9b772a07b09db0eed8582c16160a2b0f758366cb0da2b70abeed12d42f9167dd8be499f14e85a38b135c483544f4e20ba8a9eec8c846d622ce0a1eec779412f17ddd85b8883f4e7596dddbf3685f24e85a63d505d4834c42eba0accaceec77ccf5da6cdca4eed7fb4e7da0b530ba997c743fb97edd8f9382a9c3c7608bb063d9c3b2adbb080105e487dc411e20cf1057882c3c191e52dd851498cc2c5bb53f10ef18278c4c1e1fa2b66ed357411ee094f06cf82fb43d3a17dd0f9382a9c2d4e1e3b045d82aec2c760c7b06a39ae24e6ba66d905b8826942d4a0b5105778287cbd3a0b2eb9aec5a14a6bb1faf068497fb415de73ed2b105b57659026b88a6aec20f43da65c5d04be835f417861fc305f6925763d3a17dd0f938229c194e0aa70f1d834ec2e7608bb0b1d87dec138e0c7b35c485e34189a6ed90f3a8354413aa7f6d06b8571761802083d05f687a742fba1f2704538329c154e1e3b069d85cec1176163b0fbd82c1c170e098704e38789c18ce0c7b314e92a7418b20a590b2c8796414ee1e2f374e823542daa09d50b4287a14171e098f2ff69cfb416a61753058982b8c104a1f45062787e3cbd3b25d72cc45ba76d53a16c927d682e3cbfda73ed2b1096a761a121f8eb54ece8e42f914a9db5c49bb6413aa3af6b14ec3004107a0d350b9a87cd42f7a178d0fc685ab416a236b0bc4edae24b13b17c91caf946b46cbe179d0bdd85d7448a17f1d8fa287e3abe3b0c930f89826f4686e581d0b0582d6457b17b1dbcac85f341aad6b1d860085f24107a1ed30f64946b475ee38770bdd87eec18f61e3b069d822ec2c7616bb0fbd8311c3d4e09c705f38251cb83a1ddd38f682d742eba08fd045982ea42fca0d5106648272418123177041a879047a761e94ae0ec5f243da60b9d0bce822cc1752169506648a962b03b08010f4d85e6c2c16088b051587c2c7ae17fed92eb8efdabfdb650905858256c3bb63fc90ba98236c2db6160b0b8587a6c534573ed84008236c2db64ded0b0585c2cc8da1e80a6f6c7f7411b616db0b0585c2c3d36092b35b6826f293db0a5f23765c7b62f921ed30eee82d742eba08b305d483544f1027b6cab76c35c4712e0b70a376cc9ccf5db0a0b0f858582c1116165b046d85e6c16a617531d6b88ba2d9db08010fee82d642eb23780b276c5a145a2e0d8ebc76c31c41a621e311119523b617261624b876c35c416e21e5106a89fdb618022bcf0be45bdb62c7216b8a7b6c5f348171776d860382c1c8e59676d85ae8268c13997b6d99788308c14996b6d851c85ae296db17d51b0093b6412e1636d9b679ecb286db44513ce25f5b694da218eaeb6c7a742fba1f2704538329c3c760d3b0b9d858ec104e1ea70f1387d1c850a53c4a0b6c589c90497e6d86a88ac42bcdb1ec30b065b9b6850a3876a736c3004107a1ee72934834ec14b216590b839032294db09c73936cc8842fb9526d8af69b914cf8a173b21429b1b63e8e7b4ca636c7b34159a15f506d1591b63d36092b0ef5961b610021fdd17ec87ae42d7209bd0b608320c10195fad8be69a5e2df5b0b51049153eb616620c0504b885d541aa23596bdd6c5f242fba3717285a52eb615060da2b9d6c5f242fba3b390f9382a9c3c7608bb0fbd831ecab5b0d7105b8828c4679179ad8ee6825d4181969ad8400859e411820c78a8d6c2dc41ae21e31113b5fab6d55a08db0f6d8cee42c16088b05058332c11967cd9158c5aab62ea60b5306498bfa4415162ad8b69902b4da4a1753152b8278c18662ef70eed85f6c2c160b0b04458352c1a161ecb356c582b6e3021752a056c236c3db632970b058222c2c320a0b04658ee3a8e5b1db906025ecb6825a1ed2ad96c30042f921ed30b8887c443d5209a9041b859c417da)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb350f0687b7ace670d0d210982432f6670a8504c756cce1802083d05589318cd5261641062c829643cb20a770f2787b3c3f9e162f06c085e043f7a167d0fa782294110a1e490508998ccd3b15e33951785f244eee20d70af4835c2cc670801046a85b5413aa16850f4282e3c131e57932b299ef4c2f2a24c304ed8576c3bb60bdb14618582c12160b0b0b85828ac3f561eab068582eac1b361f2b222982f646bae0b5923e9cae7c83f17bd384009ed4c1ab20b6524698598cf5a679d30b0582a2c145608ab1aeb87ae42fb279430af05e74e10020a0b06d58c4dc8da6086b06358242c1616162b05558d75c3d7217d93ca187a028da71ef105225eb4e17b235d70515858ac3c56160b048582c2c13b60cab0fcd8786ceca61fff06169c30c85c61fa30bf18a08291a71e9b05cd85e6c2c16170b0445828ac3f5617ab0f858d75c3d720bd922295ed4e3f1e2233050498d4c189e43530b3158d4e2f124f92a1a9c7ffc182a0bd93b299e3b42eba0bdd19018229c154e1f09069d822ec602615bb063d8582c2ce20a1b056887c3418597653865187e8aaca7165b0f2d8256c2c16090b05858282c1b561e9b0435878ac63464453060a82f646bae0b5906ac8824a88a7080106278c4dc9f26178937c98356416ca35d7052285f64ec416f939fb187e3a9f271dc9188187f12af271df326c98596c12b6160b058582b6c2ea60b5305899764c86860c4eaec9c2094d5621f86a6c9c2e8cc7f2173b06c387d1c2f4e1ec30686822d49d261e9b0b058236c2ea6562105719fc729d270d090fd187e3c43fa2820a349c2cc4180a3f8b06b85aa4e17924c930494834a43dee0d0f044782294110a56dca649c3004107a60e33189834d4166a0b813449c7b7c912717c90508878344a860b470ba387d1c3d0a1e3b069d85cec3ef616e70add821ec194e32e105ee835a44d856313af718789413aa6413297188e046d9e173b059d87d1ce4266912ac89d0dc43fb96913860085f243da6395f1b2f85d7416ba08b30fce82ea43ef61e3b04dd85eec16e20d71111795732942716a5068f5c84e18027ddd3c719ceb284270c01041e833d4f4a16c138b5c87ae410720c3924205904e173e1ebf065f877ccc6da08613ff15c04e2d4a091f05ec9ed0c2d717fe3844282004f5da16a504d28247cb28609eea3f1c342c5b426a82adf1c5e4cb8496be386cd8c68a97c77a7131f1998b42f9163e38be482ea43ef61e3b0f93916e417b975e38b2d8256c2c160b0b0f4d878ac634569e38400820842c420d4ca8f1de424c31161e3840085d041a820d8caf71d8ae4c7f26b893b71c5cec8706638316eb9bb62f5c70b3b0b9d9801457220a95116354b8ec5724284b171dd134d3a142e38b6987e8c114628210619999442eb20ce50646879e2f1c7179d05c6879444562704d0f065438e472e0c32b071c7f742da6096306b185cfc2b7e656331318218485f21e851bf1836bc114a37b30ef98794c19b6090b043594fe44102081f0f789e0b2cac71e2504ea82214fcc608611b6785a946f661f6f1f6798e0afcc708010ef98794c11b616db0b0585c2c1416092b04d285a94103e6bc3054f5498ed5620b3ab131c221485f21e851bf19f68c1b5d4c638fee85b4c3ffe63230f318258c1ac61dd305e985f4c17ae1fd7044782a3c2c5e0cdf0b9f82bfc2ffe0b3d0ae9857fc133241a3058287a146fc60daf34d19f68e10021df304528794c11b616db0b0585c2c1416092b14515a68e64e60a0b0b058236c3be61e52a0d1c2294110a4ea33751c7754e0454ea3a791877cc2ea608db056d85b6c3db6160b058585c2c11160a0b06658216c12b6092b0ef58232c17da7f2319399828c2d4a7883053f8decc2f9a7b04b051c20043b9a4b22bf91d8ae4ef9a6b8922ac53c8e3bda52b931b655c8e3e2a08950be490e0cc70660f11a2852c8ed80279ad0f4054c8e16a27ddcb191c7f742da61fff2a618270c2b861dc30fe9820cc3dae15d7068785c3c3f9e0b5f0f1f85dfc17fe0a3d069e87bfc1332088526e18ef8cf846086125119a88e3baa205aa511cc9cc1416160b0b2d94b0c10c57c238452877cc7ffa165b04ad8582c16160a0b0f15857acaf8677c33811cd80413ce1de70b9d82aec167616fb35c49bb62ef874bc3396155f0e100209a50b5285fbc113e6bc3a4a187ae297876b890b5c9770c2f9a087f358e98ae2bb87080127048bbf29b871df31ffe8596c3cb6095b0b058242c16160a0b0655878ac2bd63273216187abc3d0a08a515b89b0042f9a087f3c4193c0cd7121ec933e25cb0e5dbe52c38be69e20c10fd42c3b6618adc41b2a33e2b661c2d64d35a1f950f5c5530e3ffe7243056b8783c2cbe1e7f04429030ae18721971a3b85be43f4540c38ef99bd0afe877aed2fa1cc9ccba856f438fff82294f5da32732ea191d0e1a120beebda1c28ac1256160b0b8585b6c2ea60b5321a1c2a4c11263436aea1dac0cda87092b181b85c2c13c6370ab2a1c7a8c13060904bca1c35043cf1594392eb8920492874ef90b5c5c50ea04a0834a8a1c5f243da65025041a8779417ca0ba904598337413460c190b79824146cb617c510b75c90e13325c83314192a0cf63a4f6d0aef859fc2fee0ccf042f831fc2f7e1f9f05ab93e0c13aa1dd52fc18e1dc17da7b2cafc1dae242b9262b8a7c1c2214a70616850f42859bc195e1df304529ebb44ee649dca9c1de60ca305638398fb87b4a870717c90b738779c3c760abb0f9385bec17ba712d0bee5e60e930659839b00993a413cd4983b5c482fb4d0095183ab41877cc114a38773d768d804b6060bed22ac55a0e18161ded31b651a0e2f92087b067d8cedad5076a030b6952a0e2eae0bbf0be698ee2c5070a17050793db43fed5c838f8682294d1054c838b9d95e32e9076a0d10405520e18020ca1055085892f1076b1d33e29e272d10757030b088285c122e0b97062b87d5c13ae17d7277e53c0e2faa407d1b0055c0e180217c9398185bc4b4055b0392849fab2d6073bf739f69b2f2e6070c010be485c443e22) (ReplayFast.packedGroup 6 0x25713809829bad737087f29e287afae7370c010be4820f417464b1b069a82cd42e6a1f7d0fc085ef414fa1edf0aef97ccc2c1a63d53a169eeb43e4e1ec30f1d8599c9136769b8fa49ea6c17521e6915885ea6e2f921ed305d185d74199a0acd069185b44116217e9063785ce41b461f730b128787c17b216b913718e7fa91370d250b928787c3dde17c905d1828243e920ba90bae87c54199a0acd045885ce491da0da2a58dc3004107a7fab062c829642cb21e590fe785e042cfa1f4f066798f54e85a7bad3fb287c9c114e1e3b069d82eec2cce16e70f03822942f92496b23b58930c93d60c4f27f582ea43ed25a9d05e49a8b4999a66730515858ac3c561f290b058242c161617650595832ac3ed60b55040a83054171e15b90458965aa9fd70bc90be485b4c3da617a90504879a412d21f8f351693334cce61e2b0f9482c2c142a1f6b144082d5418660b6505398263ca5d608b2a4f5c5f242da61ed337b587e3cfed60ba90bd4879a412d244eb041282e4c11660cb3061998bac131e52eb8b1187de2c5d70bc905b2835643d7232d30f1587ca416160d15152d513ae102a08d521ee8263c16ca0d5905aa87ae477fa1f6abfb5c5e243e2a1fc4b7b5c5f2414122a4305d487c5470c5476b8be48276c3bb66ca536158582c16161f8f0627828ac1a160d9b05048a90c9f9a0ba91c3183254171d596b86029e0acf665496b8ef99ebb494d61f49223582e8c3f8a0a250b8a822543e2a0cb104298368c11ea1e5d04e6529ae2f921dc9223585e2417520a090fc79b50cac4208db0b0587a6cf181446b86279ed0cd856544b26668263cba561f8f376582e3aff576fab317187afadf57682b3b7c822fcc7aa742d3dd687c9c114e16a70f1d834ec15761efb0b738781c18ce0be706a39e744f356091f069291aaaf3577ccb06008790410920aa104509daac2f920a09335582ea411aa2a50bb55c5e14ae467bf2b355d552c2f9146ab848f9b0ac498678ab05059a8b42c1609ef051587ae42d720bd9041c830e414de6ced3765822baf1570801060085f243da609c10f2087f04114216a10f40924ac115e5d2b053799db4150a08b305ce8588c17ca5c4119118d65c2bb21e69047c574ae17b216b90515878ac2c160b0b059585aac3ed609b93416524ae2da61ed30bdc966243d220b5929ee858ac3c56090b0585832ac3ed623010619829cc2c2a08b305aa82e741aca0b651911827bad85709db0eed8582c16160a2b0685929caf0570b6506ac831e2d0577fcb068582c2c3bb624c304529ebb2ff97524b26a8822fcfeca37173dd698f543be608a50f938229c154e16a70f1d834ec11760abb0f7d8301c2dce15bb04e382f9c110e0d4727a5822bcad96091f3da193334636609ef05379bb2e3dca0a8505048d65aad970c010be49f32c3c82084904509732c11aa7bf30bc290b2e14123e82be65c270418015ccb860087f74114216a13fa5829bcbfda502d11f987f64137a0d9b05858776c4d421fa2bfa5c7b4c2e2a676d142b53d2e10020c010be485ee4a8961db9048f9152c13821f490f2087f0415421e8105ac87ae4da8609ef2aa5c282479022042a2a5c2e8c11aa16d504c283004107a1ed304e087904f7e61e390f9885a842f0a605533b6828243d4608b30468823f4173a7b6ca925d1564c89608a50ef99512cab166a8b36a198b02a8977b432cc45912e107a08a50ef99412c19fa08fd32c59c62aa09708013bc58b604d51609410f40937b4ac41778b8b699362ce8e27b430b5c9644c18721e9b04cd9062c2c16090b04e98596c18b63752a6c5c8fcc17b2558bb1718247acb170c0116c09cf142f82248b3a16822fae3175fed3a389ed0cbae1418b8fee826f43d360d9b0b0582c2c2cb61ddb126187e8c114a260eb545c8204e78a742d0af754a2e3fba16d304b18358c16c61dd305e985f4c111e162f0b9f82cf42ba61fb7064282294fe160d532e5a8236afe177ef32e8557c2e10021fb12b3985ec2ee1708010bc58312c2d960a5b04ad85ec47f8208631f7f82a8c3d0242c131395742eefe6081f2bf99042cc7f21fcd041685cec14fe15bf059d835ec6e2e79453fd85042ec4160d5505ca82154bd020d52bb05c20043d7216b925058312c161615eb37045282e10021fb120c685ec2c4176c0b049585c2c2db60d52b605c20043d7216b9300587a0412420b210f9085ec43f16160b0b8d829b2c0170801046087ec418960b0b056d8354aefe753f32bf9c282c2c1608db06a95efce18021e4116c08212415421fc4a9f9c77cc1aa608db056d85b6c2c160b0b0b858332c10b60c4b04ad824ac5e06614121528a8842f620bcd1ba95fbce2d4a09a5054f8207c1aa608db0b6d8582c2e160a0b04959333295e77aed1d195cbce8c4a7951222858bce14524ab0a179d288410017cf391af8a2e2b9e73b5332798582c3f1628ab3bfc593ce19966ab2a279d6f8c5ffd78f397818332c3d96160b04458596c2fb623eea079c306417517f73b3c68298abee70b9f29bc87e7a9ee70bc90b6987e944165677384d38239cb3a17b738fee826f4b0720c8312505cdce3fba0d0304419c04414c57d73a541832fabae70c013da69520c522175738f238329c65c20bdd0be487b4cc00a2b9105798b51aa2e708db0b6d87b6c2c16170b04458282c1256664cab39c3304feb16673866585b2c2c160b0b0515929ce1b365912b939cbc0ceff15273a9fc87d1ac4e70bc90f9485a446a8209b105e6830c2e8e7080105e4877cc5afa6eb3315685d2416920ac10fa0827c4d366160b066582cac3d361f290adc833a41362084b06258292c2c96090b058585c2c11160cab04b582b6c11d60b5b0ba982d4c5c6e3ad7053c85b92d3670bc90fc592acc13620bcd0674830c4e2821f28b759c352c119626370b058222c3db61753161b8d0dad5673e233bfc52ace10020bc90fc58352c3f6217b10ba482d243f521f410f10833a4724144b384898584c901158b38b2d82d6c2c16088b0b2592492c1670bcd0be88e9c42f615f338600820f41a6a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca121655919e70ee1fb6a233c7f742da677a704b18358c2c5e173f0f2993e9c3f6e4c632853856fa9f4f0c851c5c5de9e10020bc92cd387dc411e20cf10578824a41a520a770f7b8343c14524ab104309969c190a65272d6d5969e186e4c632142877dab34f7aa70f6785f7c1afe5ea704db9318cdcda0cbeaf53c32148d4e0cbf376c82184114a7b86a353d3544ddb17aa78fee85b4cc14e15c3041987f3c3c7e17a304ad82c2c15b668a705588321489761ebf26a8984044abd68a785db9318c3d7e50a7a142968b2c14f08853b935029e2f921e9d1ad085d7416120ba8bb93d449cf24e5b272393c2adc98c64e5aad93db49c3c6e4c630fa7939b4171e344b0452982b4b5396d27b76c821849aa245273293c2294fab14527b5c485adaf24f1e4f0f4f87cdc98c66e6d05cf5449eb84e1e4f0f4f9bb6410c24d5105cf82294910d5627ad9987924a516713b36139451c14ee1e4f0f6787f3c3c6e0c852e13d315487196c278600820f41a6a0b350b9a87bdc3d3e17df0f1f82adc190a6dc70aef98f54f6ea173b0fa39f71ccf8e45c70f6f59f1eca8e3e2331ac8f52c2da25b870b668bc0c1a46285f36c35f71e10c2295f2f995b71ec9b257470f6f82184a4e61e0ca2e3c577cd2ea59c7843090e32d38f6cc722239c71ef1e60801305985ec42ba20bd131638582c2cb60a631af78576c2fb6090b04458ed4c17161ecb3ba358b1e10020a0b06c58332cee8d6cc78400857cc1aaa24c32020982cc13b615db0bed8582c1216088b0fc582e2c3d9617b10ae882f44ee8f62730f4055d1e76a6434706aa8930c13b617db0b058222c3f161ecb3bfc50d1e86b25cf2bea3c30e43d261ec4b6a3c5954c08d4d478f2a83554d30e654786aa8930c13b61ddb0b0582c2c1a167046a8a3c7f74110a550704309bc1cc88e1f37061b826dc8f0e16b72a23879544986590904ed8582c14561eeb0f5c9b004141a0c0d0f7e9edcaa88f08a526ac5911e114a7f86a223c7e2c2c96160b044582d6cfee570478fc587bacdb0d60479f118c2e4db0d7f8785e49de1c12520d292b6e5de1eeb0e7b87065f91e1ec5724d50bdc3c77cc910d5b87866585b2c3d96160b05858222c2cb60d9b0bed89c8adb0f0a0d2f8583032eb0f1df321435561e2da673693926830ccbb4a57a4b4c3c2004179208292fb982e7c3e1a59092cbd935ec2c160a0b3b059b9ec3c560d2b05858222c18960beb0fd88330414194287bf8390e34910e0b9f26a89e51416764ec10b9d95deceae60a850bd75221e3fba59091ea59cca4e7da6006bf83c5a94134a7ffab783c7f742da615c30fe9820cc1a1e0bb7225d8218c3d7e165b05ad9e5142c16088b043f8282c1996164b39395541e3fba16d3237d878942d4a09a52e038570c3fa608330687828f4176e089f04318596c3cb6095b05ad8582c12160b0b04458282c19961fcb0f158592ce8815c07ba0382cdc3be64980ba03c77cc10020bc928fd9ffec3ee208f1067882bc4125252dcb003c26f4e6e60b52bffdc2f242da65bbb0bd287e9410ca0829060f833bcc39a49fb1d19829842ec20a0b06858582c16161e4b0fd582dac11b616cb0ff882d5416a60a933720527eed45a71fb912893332a3f7080f058f877bcc30208db0b6d8582c2e160a0b04959e8b28df75cbb327d8203c1afe09b70452877ccf9f65d7b05df5f3ee3e1a7d732da096064150a4f7b0f37593eec4f61f7704af87cdcfaf61f0d2fb9960649d820a850ef985ebc114a4f7babbd9ddee7a963a32abbdc598c2cb6271928165edee16d61f6b0b0582c2c14161e9b0f158e8cc63457d7b8fcf975eef6ea173b253d535ee3d161f8b051587bac3f626c010628565ee48a66e7b05058582c14561eeb0f5c830342eb27b72b73dc2004ec161e810f15834ac1616088b062582fac78954a7b8f4e97ec45bae17dcb13dc7f742da659bb37dd8570c1a1e0bb70f5f8218c2cb60b5b0b058222c14160ccb0b258bc0cbf765d4d043f57eee746677f8b7ddd16ecaf7662e30b5b55eee97765bbab3ddcf52c7466590d30a656eee3be64af321c652eee2caa1e55069285c94cb764dbb3ada9b6eec3ea478ca6ddc27bc123e7483045f596eef6025cf2a2ddc2004e6760bc8acddc2004179244bb2d9d85954e6760d250b9290aec5ae264d9255d85cec1af66a8b2c208347ce85a63c4a55ddedd4eae6797133d8857ba8577173733d882cdab97717c90b1d89c2c774a1e3b05f49950289771fdd0b698570c1a1e0bb704318596c12b60b5b12658582c1616088b0fb08332c2bd6164b11af82832b677080105e49f4ece6771f710478833c415e262f2be9dc77ccf5da32733eac534ee5ce21ee12c868bc0c9ab273692ed295e944985493b8ef98dc7ae27763f90b9d82cec1af60bfb040382a1c1b0e1f870fa38309c124e09a70bd385d9c11ce088528ed87cdc186e0ab70f1b826dc176e47db0b5b98644e85a5fdb04308229480760d09059b540ee194217090f20500ee3be647e32ea157f6ee78a63c50b9b82cdc124a1df33fa151f6e9aa271db0f86830042f924383048485824c7061e410f9382bd43c761f7b066382f1c1752170d0bae85cc4159949db84d298b8ae3b753c50f5b5476e179a1fcd04169b36cedb60a770f679936aedb74adb2d6d9936c2fbe7adba6a8832fab5b71ef726a8877da95b75f3304529f36c197e53c505df5f36ec9b60d0f2b6e5b36e3c9e1e9f05cf9b96c3f3d64dbafad82184be6660db0fe782294feb570db868a8297413d160db84529f96cfeb7643d1d1957d6e8ab60d5505ca821542caa2f032f408332c2d96160b0585828ac2cb60d9b1ffe87f743d7216b90ba982d4c2dfa088304de5156ee7361e250faa85a94134a725b0fe787e3c94b60c4ebf2dc21fc3d7e6e5ba6a894f129cb70c01041e82e8c1a6a0b350bde829f4bcda1edea52dc77cca8b5725b8b6482324be66160935cd877cc88b64a130af79516ef5da7b4326665116e180217c93a169eeb417521f27045385d743c760d3b0f7d8271c183217310458879042b82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17893652965dc3e3d474f8fff876dc3d0a16af0b2683004107a1ed305d19d764e89e09092727877243cf60b7b0f1d822ec2c760cc705e38599c118e1e410b8682bd43c625c4f0b665393e180217c90b049493c3c7609bb0568859c43c6215e9172c5493e180217c90b1d87dece6615c4f85668243419e64bacba27c7ffc3e1a0c2d050d8586c1236160b04858222c1b561e9b043582d6c3ffe1ef1068482fbc16ca0d593d6996762f71f1fff0bb69ce3c2fda16beb9c7c7ffc95ee638fa631876da871f1fff0b4282a143b6e082d0fe685afc3f7e17ed060091a3c3b921e7b05bd878ec1176163b0b5d87a9c118e4937060087ed4a39a24f0a347d0a3c3c76163b0fbd92a3e2f92160905d4894ac1801428f8be4820f43da60ba304dd82d1c3d8e0ba72a87858241212227f05da82344b6ea093b059d832ec49161e0d069d85cec15761ec305b387f9c19f609e706d3857f417524541042685e2417d2085d05a68314c5e2d550f8600823d418921e0d0fda93102d21f1e0d124582bd43e9a366eb087c3004107a62c9056682e0c15ea42130f9c823f43c82228b3bb682764c3b14a0faba38ed4c6241520fb8d89883ef81e08ed05cf5f03e3fba16d328fb8258c1ac60bd30adf9a88cc01e400f041685f343f6e7af7053f5803e8f123272a007c2004c7ee16a504d282a7c103e0953046d85b6c2c16170b0505824acd78573f78b658bc0cee1563f784a98236c15b616db0b0582c2c2e160a0b06658312c125616b90f5c987dc97c61fb6a8fbc23b4a5ed61f797819282a83ef082d0be682edc10fe53d733ee5dbdeebc61662ab7bcc77cd45a53f10b315ebded5ee589cad7bd8db4d5ef09d525f152bde3dc2082d21c654bde197e1ebf35119f3dec4ee09d5056a85a94134a091f04f79c9dcc6da16b73652978b4f75a1f270453878ec1a7616e705f3965dcceee1693262b59dde2da61ed31d198282c1a16160b0585822ac11b6172b0adc9e0ac115e1e9d0b498254c15c609e31d589438ab2ef16d305ec83054f6f666771d1985ac43d621e0b14408242c18661eab1580599de2da66a2d33399315c5e0608933d405c9deb84e636d0b5b589deedc669d0a13bc2f34888e3b531d199c71a98ef51e30b315d1de3d4a171521b4591de3bea5076a23bced4cf0ef3a332ba3561de4702173b059d9375ae0ef173b2f12541de110a60778b69926dc3fa6083306878fff42cb6095b05ad8582c1616088b05058332c3c56164b21db58ede74667272a1dbde6dc176e3a3317818c7fc3d724a0b0fe69dfd410fd79b7b4db94f5cc7ad69b7b37e975b2936f55d7365b87edcf2820adb05858786c12b66ab70b315dade70ee23811b0091ade2e7662b90fa39a44ad56f7cb7315b85734bada0a7eb15bc7ffce7ae0c2cbe5bc5f54c8ce3600b65bda88cb16d4cb7a49b83002e96f080118d18328cd3c661e30f40562deefae1f0d34e885cec16760d7b0fa38269c180263d721c198e0c3e4e08a70f1d834ec3ef60c07066382f1c2b761e0724ed98b8ce78a170d059b8275415aa17370b499d8dc1a6e5137249bc783415ea3840a89bc3004107a0875063a823f43c821f3113175d8de180217c9067c82f6417725bd73a1b8d75c12b20d59049b835e412f2228b0ee0879a419a174378515878ac2c160b0b0f4d8256c6ee568379aeb85ae42eb20d5905ac8824c5fc6160b14108de229faf084506c25df5ef7ae414d0f5b59f5ecf8a173b36365ef5ea4da63d6adebc23643bc62db11aeb5cf5e3e1a63d6a9ebc5f548fd163d7b15c98fe4c362173b04ea9375e3e8e36cf34895575e15625ad70407823fce3ae1fcd3bfa82efae3af6a23317185a94134a0b1f0ef79ddecd45a62e30b5282694163e71fb0ef756b5e179216d30f249445c3baa16a504d29765c3c5a69d10b9d82cec3e8e0c2704938269ca78a75573bcb87e9410ca1f5f04148307c19de49fb1d1985d8414c20a0b0f058342c2c16090b05858792c3f560b6b0b3585b2c3fe24f733ea39b902eaaf1fdd0b6987f34d7824e2d053f87e7cd94a1693262b8e8cc14161e0b0f858582c1216088b046d859ac1476179b04a98278c3bc60c3304de8585418720b230ee2836b42ee54c57b51693334cce60a2b0f15824ac5e06160b058585c2c3d36095b0b6d8254c13c61de33a4487e8aef2f5c273ca082a7c11b60adb0b6d8582c1616170b05058332c1896092b22b85765e10020bc90478833c4111e177705bb9a7442e760b3b0fa38309c124e09a729e285fdc3f9a38b90b498254c13c62d4b05358276c93622640b54bca35ce62e36010b7387b9c13ce15e70ef3878ec1a76173b045d82aec168e16270be38309c134e16c70b7d9fc5cf399409785da9c732fe2f0c010be48797411ea43c51ad08dbf42e1a0d9d0f2082b342e620ba8b98bc3004107a69d10b9d87d1c134e79cd3da68797411ea257f2d828dbf42d061e410f508abf2e22f0bcd2e135445e822e239b31715045e2df60abb0ef38d804c5c54e17ab1387bcc19aa1dd50bea8d804181617f30b7387b9c13ce1de70f1d834ec2e760abb0bdd879ec168e162705d3827ec2f0e0b67059d8309c134e16fb223392d9c190a082d0fe69bb9cbe666be7053b877dca78a17f6b5f3dcf9c3f9e6b9ab9f3dbb641802083d05d1829643cb21e4f0f67858bc3f7a167d0fa78333c114a1ec33d7682434746608f522738214c104a0c4eb773c3004107a0861272d9a39c14b21e59053b8793c3d9e1fcf0b17859f4199e08a53d769139c189e1fc505248214c104944e7bda193334814e1f8eb473d6b6c81ce60e726a8856fac1cf7adb3fb35039e9aa21ebebfb3d3544173e08a506009ebb413821e410fe09b19c13de6d4330a052d9e8e4e7d67053b830dccb4e3876beb3c22142f9249670f1b9318c3e9e0a1105b8835c43b9269678f348d8ba92cf6ed933339399cfcce09b735335f99e98c64285065f9699a9ccf1fb7263190a142b7d666785db9318c850a1ebead33dae24d4cf1f3726a885adc114a7aed2fa182cdc4c026c67860085f241142) (ReplayFast.packedGroup 6 0x8c70fd397f3aeeff088535bf9a6bc1562537f313a9b6ead6ff08c31da99e1dcd35d537fa23f876fac6ff0c01041e834d4166a1fdf049f8577cd2ea1edeb2bfc5f243e320c9905d4565fe2da60b6505aa82454182a0c33189b8278c5d321e44b73fc332c2d96160b05858596c1b362b4f0b31569fe18020d0d048685f0448fd527fbd809a71ac4ff4d3b1ea59b51af8ff0c010f5082e8415994c7f84f9857cc3caa0d552ac3511fe3ffe1e6305ff877fc827e4cdf0b3f541fe3dc2438cb03fdfefc198653aebfdfc7b4ced7e0ba5047b8593c14be0b5f0baf8337c2c660d330ef987d0ca37e75bf0f12826942d4a0aef2b7b8287aeb7f79bf3f5f8217c11da63b8bcdfda6fc11da75deb4dfd04fc10be1e9d2e1f546fe10c208a504769ee1afd7f6a3f142087c9c83b20ca6bb5fd64fcce7e6a2306619aafcc8de49deb55fd42fcee7e6a3f365f9277c119e1df304769cde2d97f1fdd0b5e954fae97f08010fee82e642f321f99052782b3c2c6e08a53276542fe3fba0cbd06879385c3be64f3eb79fc282ce7ed4f3f84529883aee7f4fb13d5755cfe3d3a706eb39fc21843d5a5b3ebd9fce2e4f2815b3fa4ef82f3c185e1df30fa1823b4bf5a08cf0f4e9a8fc2fe6080b2a1f554feeec21f43270b514fea4c66b88bc9fc330c935d593f84e182c3c2f9e0d5f05bf85ffca47d413fa5078e48c3d360d9b0bcd8582c1616088b0fc585b2c3e16723eb51fc7c343d3a535eb91fcc484e4e5523f8fa1823b4b75e7c3fb92185edab87f543f06cc8253c169e49deaa1fc20043fba403f3fef82e642f32164f351187d0c10c24c78a01fc7d0c90dd7fdfb5ef9a88c174a08f7052f82d7c19be1f43047696ebcebbd6bdf84309577c174a08f7052f82d7c19be1f43047690e34ebbf7243045b5577e2f921ed304598779c157616fb2e5e5277e3e864baeb8efc20f43da60bc30fe187ccc431e1ec72ffc8571aedbf0c010f209c4f415ea3943043d56b7e2c761f3b065d878ec11760abb05a38589c144e0da721e25337e107a1ed305be85df43cc61f63067185f5c191e0a2f046f82cfc19fe0bff39af876fc904a16270f13878ec1a76163b04bd93544809a1dc8b9afc7d0c8f5d535f8461830042f921ed329d797e7c143a171d0f8e8335c181e16cf04e78317c17be1fdf0bbf87dfc15fe16ff0554857743e4e08a70653878ec1a76173b0b1d82f1c3d4e15bb04e387d1c12121e413fcf82afc107a405f05588b9c412de1f311317823f42cea1f8d0bc68288c11a1405fa357856daff3f4d51246657e7e180217c9314f83104148217110f888224419221ea90b0b8345c2f2e0a57046b8575c3bae1fd7041b9167c12ae0bb512885167eb33e46af060b5667e107a2e71064b8a104c7aa32e10f938229c2e761e3b069d8269c160e09c7062687e34100608fd0f5185b3418866054b14fd2c7c174a08f70b278253c133e0d9f052f82d7c2ebe0cdf056f9027c2f3e609f2357822dac13f08ed2dd75027e2fba1f2704538329c3c760d3b0b9d858ec104e1ea70f1387d1cdcb54b1f8600820f4eede40ef308f9d87c186a0d35059a87bdc1a9e1e9f0bef878fc2e7e1edf34ba828448b8e0ab6b08fc20f43da61f630671876fcd55e4824bb0fdb07cb43e4a1f0fe7858bce83d5a1f851f834fce83d4a1fa70b9087ce83e7c1f0f5f5087e2b7e7c1fbca28229499dd6c1f86cc93bbc2e9d741f860085f24107a0ba33f77829dc3c9e0b4f0f67836043f7a167d0fa782ed42fba32e10b0487c9c114e173b0f1d834ec184e09270bd387dec138e0c670b1685ab417525c270f1b8284491266e250f6185d741b4a1f5305098f0ac59ae0b4d3f5e5fbbee0de56ef0b6f93bbef28a67d7197055bbe9c2e5aef29779abbc2d6d5aef85cf9abbef28a08a50ef9981daa5df54ef0f12973bcd9de0cbeae77dd3bcd9df79452677c77ccc8ed74ef8efb9709aa9df62e30efb832fc2fba32e10f9385cec3c761f7b2ce39bb6281df083d0f6982f0c3f867d6d04df5ddbe1802083d0f69877d49cde097d06be8270c2f861fc3041182c3c2f9e0d5f0b1f82dfc2ffe4daf173885dbc508257dd0f93878ec160e0bc70484879043e6260550bd085b329cdf08010fee961bc1b320b990bcc87e6410b20c7705278353c159e0bcf0617828bcc8de08ed0ef9951be114a2516b237c7894d6f21df31128561bebf5e1df32437c23b490c1706fbdba976bc2e7673ad04ea929eabf5f4baf0f318323c11be0cff05ff91ebe11da6baf2dd7c229492756bafb921821da975f08ed270b5cebe935e2d8aa9d7c2f242e521ed705eb9e562bb5f6b893c2085f729b5f083d0f69825f417861fc324ae85edab35f15d906bc5a6bee35e0876a4d7c2ac48d5d71af841e87b4c3ec608e3051782cfc177a0c7d3157876fc3e8646af84769318af55f21ff33b056abe82da167eb557dc9b43c4d4aaf8f1d858ec54fd52af8f6183432c55f0c0105d1942bc13aa1dd506d28c6042e760b3b0fa385e9c3d860d0d048685f0454fd50afb69785f54e65e7f2fa59797cbe2f92163b059d878ec2e7617bb067d835c4d2ce0b70b597c79a417514b2fbaec89e6ae65f1dc90f3d835ec3c76173b0b1d91a0ada5f0ba335e78234cb45e1dc91f8f879ec1af60b7b046a878ec2e7608bb043d8329c118e1fa705ee87b0c121a2a5904668acbc2ce15a2fb7e79c8bce05e4a8eb917c2e8c3cf60d7b05bd878ec2e7608bb043d8329c118e1fa705ee87b0cef9e090cb417d573c3d0a4e4eb817c7dec19f61e3b0b9d82d1caba15fcf8f6197732df9f163b18d09be32ef9f0c010be482fa417423b830466859c2d79f17c904738c3bc2e760ca719c050f3e3ffe1dff056b8783c114a1df32ce75573e180217c90604857045fa159cf8fff8594c871e0d6f3dc797b3c2d7e08ed39c757b3e18021fff0efa91d3c3f9a1fbf05da82424b99e1dc90f3d82dec3c7608bb0b1d8231c43495ccf860087ffc3e1248cf3c678790410921f1ebc67c2f642d262b8b2b165233e2f921fff059d85cec19f61609068482ea417de))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c70ae3878ec1a76173b041387a9c2e8e092721e283433dd431e3b0f636ba86180217c94a508310414821711064887a654542086121c687f3416aef2a11b008f45c114e0d3b04e3a4a83e54316e70f1d87b1d25431e9d05da87e334543d4a1287a85cec3e8e0c2704938269d994243c53712732866c0216e70f1d87b1c812dd4a1ea9082d5b29435c270fe687a658943e8a10aef943d57143173b6c50c7d1c2f4e4e5af450e2284199ec8a1a0e2b200311430c010be4820f43da667c53dba85cec3e8e0c27049385e9c12ceb521062c859641b021fbd0b3e9d0b59a420bb50f4eab48411ea162d0b56858241a120d1305d48202c2f660db30bae9eeb4ff8a08a7069d856ec3c0e09c704688863c1af2174d046abb8835a430ba32f36734863e920ba305da94abb6a434d516400754863f9a65baca90c2f542faa09d540107148610021fdd0fff830d4146a1e35052b85bdc13ee0b4f04cf82f7c107e163f059f87a658243fe212c48af903fc43e0210bb6b58843baaf940f710c5f242bba1f270f1d87dec3df640f2eb10fc0858c4228d726a89cc5b8c436a3f31719a74413be09d5056a826942e767571059d82fec3e8e09a70b97935442f92083d21c198e0c996e1f270453831d4842608750f1d834ec2bb2090d047e87dec180e0cc705e38781c1506170d289b833341772175d3597825e3e0431fcd20e298fe4cfae09def010f5f042faa09d557e0600879f820917062b94ebc105a1e5757e0c2074c5c5cfc1f880820043fba0d99762075f06180217c96da082c642de287c1840087f7571820c350f5e8215c169e0b010f1e85cf57c821df57960b6b042c3e374f476085b845afa086f0b8abd70445ae09e34a6085d4beb8394c105a985d4c16260ae304f185bbd038236010b738279c3c76173b0b138309d238222511e4a91ec42d7191c18fe6a6b0413be162d2412607064d2a75733d7187f342e7609df0fc387d1cbae58ec18b69830cc13b617db0b058222c1a9608db0f6585d4c2dc23f96ed60c5b845a659ac186009aa5c51ae1e5d281d8abf3e583f4c104498585416a608db0f6d97a042c16088b06658232c2dc20bc919dc82d2410d23358fa60c5b845afa38d54a60c236c2db6160b0b85820ac12566f6cdc60c20056182c8c10f80b86043cadc8c1ea2085d3c105a7578d860c57b5c182b841270b7830610020bc90f808784412220901375985b845afa0b4904d887e2c1896160b0585820ac3c560adb0b5c82d4c158a0c930b1c76d07a6820d99048b879dc169ebc41270bacd06103a1f4ee9a0eb504142e0c5729d7820b43f9a1e5706ab82074a1ea41c52bfa6b50610021fdd5120830d42c6a093504fbaf904103aa9416ca085bbbf283687140a08d803b283e1410b52b79042c3da94184d2a450419aa17f33438b36049aa19141ac0291563c28362e31b009a88d028309e71d2c935437c834b71243077906179216d31c2585a4c11b60cdb056d8582c12160b0b066585c6c13b6086b0fb58bc0c10da0a6d0b7487ca42eca0b550b0a82314186609e30f788791344830c010be485bc5b882f100de20c20b49275dc41840087f75d8830b990bcc87e6410b20d4f7fc06d10674668800ea20c2004dd667aed28288f3c42d1274730f406e10610021fdd0fff83664173217990fcc821643c2e0c7706a785b3c2b9e17cf4020c2295ff0325170b5282694d6f2084f12eb85e3b9f0308010fee85b4c3ffe1df57d408274d8b020d9905cc8353c2d9e15cf0be7a76042c6eed810be68233d11020a2b0b059b6c41b1e0b313c4193c0c96da0d51197367606105aed81845288944d6f1cd818f69858ec16761e3b0b9d8591c13ce360118ed716063ffea981061a82d3c17be083f0b1fa8a0353031fff68c082b5c3c1e968131c774607ed02fe8170c0d4ebcf63a082d2e418205bfd039e812631856dde2019e8184169b9fc7a96c6810607bc403ed0309d705879f0fd2d03082d373f8f52d8d032f034340cc484abfdfa818fffa2a04161e17cf0b1f827fdca027c3ec540c7ffd19020c3505a782f7c107ea281ce4092dc42f9a09df5e40fb204b3067882ce40cc2e56201ec818be68277c9e067882c640c20043fba16d30fffb3c04186609db0b05828ac2cb6a08106cc82e641a9e16cf0ae7a22072102e081042782c94d6f19081843089203c10316a51abb68207fe02d50104168598bfe031fff72809318c3b6e4c630adba64039e030ce55380aec04181e16cf72809318c2b6da7018fff8783c2b9ee50131c76ec0610021fdd7a8083664173217990fcc821643c2e0c7706a7831e419560aab048582c2c19b60c6b104d85e3c7096084f0552951bbea0395017480b540698c60c36ca80f6405ca03082d29d78f88c2cc66e7f14af9f3cbb2034c634c80c205de201e901841694ebc6172b1017880c2fb49c2db101840088f3c3fb991018ef9bf8050202cc015f006040758021df6ff00eb0043d7dbe01d60082e7c114a711721c6978b4e85a7b7533e285cec150e1f8751008247cd856da010684827bbb4036c132cbb9315c14561e2b044982a4c2c160b0b042d8256c6ea5a201860085f241a1209c10b0485e1417521f153df96b006105a607ee600c7ffc143a1757046b8283c3d9e0a5f0eef85f7c3cfe0b7f067f98ffc9ffe0cbef400c230d500308a56400d41dc9c2d8801840087f74490216b90bac82d64a4a1a0018515878ac2c160b0b06b587dac492d4fff84618bd3c8ffe67ff8f4c9385a8fff08a50ef987a64a3626476a5ffd9f149aa173ff8b1185e32a7ff6477270b58ffe3bea1e993c9f826dc190a082d3affc2fb4c0fd55ffac598598acbff6543041e517fe2f920cfb38ff567feb79a7b74b4ffdfbfc569e61feb8ffc329cb79a2f40b0ffced4c79e25cf2bf7fc7a6c1b36179b0b0582c2c11161f8b0b6587c2c79e277f8b57fc7924e5fd4aff8461996eae5ff777f217f933fc2cfd42ff8be687f343b7e62af043b533fed35e082d0edf8594ce1fe1dc920b6878ec2c76404cb87fc2e8c3cf60b7b0f1d822ec2c76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e9f67686f747aba21e4f06af9d7fc105a17cd0f9b87e7de3a27242eae8f3b4414ee0b0f74e8a6744186efd515ce8c22943dc27d58cce8fd544e485e9d18416944b4186ed50178e8c5db4dd46573ee8e8c245c18ae09d729d7b8604f63a082d0bb699f14102e6b89375196bdb9da396d104769c90de202507f0bdb65b46105a0bed4368823b4f87d86d1b9d79385bf5a317d706478237c8f5e082d04769aebb95a31dd5357f62b463bee1e5704df82fdc3e9e1edf0edf85e7c12ae0b9f0f4cafd4415620c854868a934413aae4d10bb6989dc10c2be00f268c22954b41a4d18452a89042edad0d10b5282694e9de51f7048f827bc179a08615868db0adb401d0d1ffa89156321a31dd50452a89042eda6a237fa8c21852201bf518b5b822156ea217d50452bc4042eda453f3e7b6dd470ea2360104f385cec16766b8929eb61d47b6a2f1010bb6b2d43b6a31e25788085db4a572520ee5a8d1564c9d27572f9a8fd5443ca608db056d8eb2c2c160b0b0fb09bcfbfaa3176d40806f5463fba08bd065e87afc3e8644bb46a8c5db4ff7df5518bb6981fb6aa3cf810b97755462dda7284caa8f578418fde5519ea5a1a034aa30cfb0f238279ccafe7142dca8c77d592a2b15174a8c7ffdad221fbee4a8c7c352b22d15158a8c7a64a7fdd1518fffb5e4413aa15d50faa82b55bd221db74f4887ffc2d4a09a50f8f82fbc2d26bf910bdd87eec10f61e3b069d85cec2ff60c0705838331c178e1ea70f0387d1c2e1a67334a28835bc182a0bd95c2896f5c14161e0b35169d0dc2c16090b065c82a2c2cd61f5921798578328a3083d0598997fcc21e08fd05fe9a43b70a30801060087ffc19f20bd905dc96f5ce86e0cb904ac835643eb216af0f40825e43f827ac8dfc8c7ffc445e21430b57835bd9f230c1505ec9a0dd6f235bd73a1b75e463ffece915f48a6e44ebb287918600835c416e21e311ac166e4610020c010fff85f5411aa16850f4290f3c1ade16af1da98598c45467c4d0b2d8582c121217eb0f2082c343f821e8106a085d04db0195918b1d82cec3c76173b0bdd879ec19f6a9910fea96f359d21a991a9ffa064413aa17c90fffb06443b6e0b710f348f80b83231fcd2e13606463ffeee915f48c76ddbd231fcd223b67a47bc229310f748c7724d05e5f2ee748c7ffc1432d5210b4c876dbad2396117d4865a4611ba1f15060c87f1411621738fd48c230db6220bd50bea82355e12208556f08b4a44879ee710e948c20043ffe1db70b4287a14879e0d6f0b5788a8cf89a16630b2d8796c12b6160b048582c2c1b56086b0b45878ac1a120bef06ac832e417b20a21189b8578416820a44f848c7ffcb39ee7110edb85a143d0a0d6f0b578bc84c8e216630b2d8796c2c16090b06d58276c10d6083b2cbf91d0bce231fff21c6979d4cf760d6f054285abbb623cd110600995fc3ef60cfb0f1d85cec168e0b3b7f0864c4615da517337599ebb42ea60b532afc87c4c19260a2b0b058d0db9a23b1110ee487ffd7c2217c90fff834241212160905f79493c3c760b47113f82cec2e760cfb05d485e25a421b1118f3d82dec3c7608bb0b1d8231c1802fe1185da924db7c237f2f0edb7784640920aed06658582c11b6175305a987c4c19262756cb08c27542baa08857108858ec3c7617bb046187ffd942209a505f7728463ffe51ad0edb85a95a4231f1f0b49bb043c4231fff0b52826943e3e0bef046185a4d9022ec118fee85b4cd94a4c571d198282c3e16160b04458596c11b6179b04a98778c13c609bd061982c8c3f45c8118fff876dc176a09093b6f74046199657c10b657804700228fe104cfb3f830023164f0b67b4f84181693e12cff85754e0edcfe1fdf0a3f871bc297e10aeaa4f85a7c197e1d3f0b4f83cfc31e99317169f868d2a5e250b9d967fbf7c317c906d487a6517c20c0b06d29320cbc498be18ef98230d6ec1b3e18ef9adb83a7c31df35af064f862f921ed3397982c742fba1f270653878ec2e76163b0f5387d1c86d98de18f798302d6bc308c35b7075786107a1ed30fff82f0c3f8617330f99876f410fa09ff48f08ad043ef61e3b0f638863b63c30bcd293f747863d3a40eec8f0c2e8ce3be1dd506d2a07868bfe57dd0b9d87d1c2f4e5fcef770c58ec40fe1dc937e785f54be5db6e18be487b4db9c20b1d0b8e87c742c1e09cf0fefa8b843e4e08a70653a0b843c760d3b0b9d87a9c138e1f47204b68b8613ba1fd50f6e60b863e4e1e3b0b1d93543b9c3b8e1061a827dc169e169f04cf8777c147e0d3f7cd0bc38413320885065b822958a41b8e1dbb0836642cee164f06a7be685b342f0e1b3e29edd4baea173b0fa38309c124e083d0f4e82ed4f69ae7a10f068d6843bfa482504b6858b36ec3cc016db082e941b2e0cf70f2787a7df3421e99540076d8786c20c570afb8367d26c2637f2f9987f5452865bccc9b0c7a64142208a5625070d86114aad6105eb82a3c2c5e0cdf42d0ae6835ac317c90f69b6e842cca1e6504b282e5c11ee0af704a782d7c2c660d330f4c8221590c208b77530830043d3a0bb5204f877542faa09094f30834343c1a0af52d6f879033cc30c0105a38231c3c7608bb0b1d82c1c16f61e410ee487a841b4208490f8483014143e78cf0fd77a98610c2427721c6935442c76093b0f9d878ec1a7608bb0b1387c9c3cce178705b38289c107a1e9d05da9027c13ba1dd50f2e858b42d5a1f49068482bbc1a266ca56d00856f4143e08530612721861422b0610bea975b360c390610eea975b320c30c0105dab3e841a1a1e0d048492abc2f761e7b0ee496b7c4f35cfa185a387d1c3c76173b0b1d821ece279e7a1841e82e8c49160d0d047e8a9dc3d85dba18442820f41746d5a1048b829dc3cee1fcf0fde859f4176acda15ed087f553b425bccded0c2e8cf6ea9da18b9d87d1c2f4e52aee6d0c28443c6ec4a1050caba83ab43c5a1304a87a64efe9a5a1ca90b5f038b43609542d0c7a64a361f9a18f4c92ffb7343c8016cd0c7f54b79a173b059d91fd393431e9d05da87e343d8e) (ReplayFast.packedGroup 6 0x83f78248930c13b61ddb0b0582c2c14560d0b06cdb58243e3e3aa32c897c1263ffef87168c4935441422d60905218ea8c2c76093b059d832ec5ffe44f30edb87c7c3d36099b06cd82e6c3c760d3b0b9d82aec1626160b048582c2c2e1616470fb3827ec3ff617070be385c9c16ce1fe7067d8279c1b4e0a2b045582dac2b96166b0b6585cac3bb617ab0569995fc5e06f8094a0482fbc1ade15b93c1585abc150a17c95e4482ea4192a08b128a1746263ffea1894f4487efb43131fff5778876dc1422be89fc388593572a19e898fffbe1c43beae95126a8828442fc2093b059d87cec19761db7069d85cec11760abb58f0827ec3ff6178705b3833ec13ce168706d3995fdd11250252228836958411bc8985e485f24107a16d37c38822a42f521f29050a8262451020c3305399c36c15ba0a530b68833d41b0609ccf444fe1c4871aee0905da858242f921fff7c3882ea50e1208f5067a8342417de17853652b68043e3e1f151ca5833742f120c190458834242e7217853fb561c26179217c9041e87ffdf0e24d51050885f842c76093b059d87cec3b6e1e3b069d85cec1176438d58f082d1c13f61ffb0bc382d9c19f616870b0682ea4cafe1f697704834243e920bef0bc2b4044d94ada010f948bc0c3e3e17650f8a9fdac184a1dd904c185ce42d729691067ca800414e60852f704c7ffdf0e216a504d287c7d61a20beeeb04d3545b4120b3b066a87b542faa173b52a86e8262ca6d008ed04c7b4c9aa267310b1d82cec5ffe1e3b0b9d82e4c3ece09e73bc0822cb8413163b059d832ec5ffe1e3b0b9d82aec3ece09e706d390823e813769b0be46d0262d9631f111d16502617b20c150f62822e49fae0b54fc04c20f489661ed2ec04fe1c4edee24c304ed8776c2c160b0b05159af8ba013ccf10430a2bc5bfe2169f0f4fa7cc4a3620b9eeff8c20043be6b7f10b408353d3e6258050ba76dfc63fba8bf1055e85cfd3e6215bf557887edc190a08a504619ecfc3f9ad3e1053f62fc63fbaa3f1045e878fd3e6251b10f5f68fc7bde2fe7174f8b17c573e2d5f10b6f8277ccf8a08855af89ae24196db5f18416babc3abe39f310461be1c54be31e494568717c6100208814f988795b73e399f10461a27c333e30c8567787a7c610020a814f98877db13e3f87170f8a7cc49c2e0aed4568787c6196e16df0be69a5e4110a16ed20c277bc63bea58055c509d5cb5de3f8716e5873bc7f0e21fcd757895d1c569e1e9b06cd85e6c2c160b0b044587e2c2d961f0b39397abc7f0e24124d578d0a1474b27572c578c3664122e0a770f2782d3c3f9e162f4f9887d3c110a08c37678828443c6decf1fc38bcec359e3d3e10667733c6107a9f7106cc8245c14ee1e4f05a787f3c2c5e1fbd0b3ea7cc43e9e088505d1be1c4118675730b9d835ec3e8e17a70f6183434176a0ccf6f48878dcbc661dc8cfb8c2005a6e21681063b8293c1a9e0bcf0617a7cc43be6174f0461be1c516e21637064291564194a0b190576a1f0316e323811b67bc3848d6dd371ef38bf9c5d2e2a5710b4f828fc1a7e0cb70b6f877cc3e86088522ac85bb5f0e2d5515aa885f34a64609ded2b8c77cd3e621e570b5b82214114a08c36f987a5c615620c850ef9aa2c4194ac1714f988795c1186520f270b705c696e2d5510b6f7f9c6186a9f310f6f779c7f0e21df5453896064186a0c570f7b87a7c3c7e173f063798dfd34e217050fe6877ccf4ea84b0cd38c3004107a0d35059abd1c314e3b2710f4fa11c364e392710f7ba11c324e30c01041ea11c4186a0d35059a8315c3c7e173f31bf877cd48e2b4717a38c950c156db471fc38832143f9a0b1934ff691c7f0e2b870e238c7c35c02184718f24aa2c3f0e30acf66006e1c63fbae071045e87f3c3c7e0bff54589ffe43d7e41f704429d7fbc0e3083d0f69be2c5ef620b7d0bbe87d8c11c60ce30beb8323c145e80b0fbd8c3004107afeb106cc829642cb20917053b82d3c2cfa1e370642a06c43bead3b10461bcec7bd22b3e1066774ec76b620a4361d8a72c4c4e9c3b1b1fc87f34d79e173b0667835ec3e8e17673dd6877245342c9b0dad8c5f25bd220ccf31fc9fd946e2e173b06bd877242c120ba9064a857a41809c9b18f6982b4c19a6090d1667835b411660a530bd99d1db03639f310fa77fac61802083d7a58830d41a6a0b350b9a8315c3dee0d4f055b83215f9621edf0416bbcc42bbe63d51b8b9eeb43e4e08a70f1d834ec2dce09c75d98abcc43e5e0cc30f70931fdcaa1fcb18efa98dfdb9631fcd4e58f7a4475461e9b06cdad2c42f35f4b1a9d8aa2c36963160b05858222c3f1616cb0f8598edb09632f03257f7e2c7d1620d9906a7828bcc309e8b1e4589a763516308c322ac722c6107a1ed305be85df43ec608e3067185f5c191e80b1859f82ef418fa6afeef98d483cb6659f318efaaccc3de630c85209f6bcc63da6d73104d1822cc173a73feeb98c5f242d9a0ccd04589bcc417521f510fc66ecc61aaa2f03066585b2c2c160b0b0b2d8366ce7e1b331840087f743ffe16530ef987d0d3c620d9905cc85e643f3208590f0b8345c18ee167705278593c1a9e0acf0b678573c179e17cf0617828bc3d3289310b1b832153b0189318558822152262176d4020644c7bc6217cd046799f14d7124f033a5f96273bc638d514020678c63fba16d30fffb300544621e6304b18358c3ba617d305eb87f5c111e0a8f0b1785cfc15fe0b3d0ae9857fc3d3292310fdb9dd8498c592318642820b5e6a1a2318b6987ffdf06208330f6b8575c2e1e1fcf0f1f85dfc17fe1eff0f4ca90c4156257612631690c6176e0c850416af543f0631e494018b80c510621f5724d7bbf442b6d88318fffb7f4415aeefd12357876dbc0631fff062fb7f442cbd80318fff8303c3c1edfd1c56887a655fa1efd1864292bdb5fa387d10fcb82bdc129e0d9f056f82fb527a208b70642ab0030fa30885060085f25d7a216f171e87af462f2eb3d104769c90d73a20c16d9e8c20b4182e93d184769c90bc7a3fad168e8af7443dee)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e2b044e831753c525b813a5b82c3366331653046182295fa32173b568ca34642eddfd1985d1835ec3e8e17a7428c877235a33087b067d8c96b1a3346835594a1e442e760c9f0bdd835ec5f0273c4c28cc7b0cb4fdf9198f12827543eaa16a5064fb35241186ab2950e47c466107a1ed30fffa48643cc61f6304718338c166617d7041b8323c2d1e0a2f046f82cfc17fe0bbd063e877fd64320c850f4cbe1c55de2167f550cb2b44174681e0d50cc302d943345ff0b9d8249c9049b219843b82664e35d92198fffbb064174a0d970bcb833dc149e169f780c8597bd8331fdd0fffb1064157a16bd05eb87f5c151e0cdf780c857fb88331fdd0fffb4064117a0cbd0f6b8575c2e1e0b5f0f7fbc0663be61e997400740663be6fae90442830042f921fff79f4821042c2217110f88832443d521617068b8295c2dae1e9964d082d5d5de20c170f3892db42f760c7b0f1d822ec2dce0aa731c17cfa63ffe81e961f48783c121e15cf627470fa6c12ac47170f487a65ebd208cf3b5ba7da43f9a08c376c07d7a610021fdd5be4828d43c6a16f764f4ae8243c4a58774fb4be1c42ca608c36090727a7f0e20c0b046182294a7aefe214fb4787a611ee164f04cfb9da303d31fff050b82e5c15aec47106ab87a652dd208c329d787f34a7ae9f68cb74e9ba4118653aed374c355c3f9a58774fb47eba63ffe0b0505ea85f5413aad2e90b088285c172e61b1056b74ba6c12a1fff7074a53a41a2e164f0ae78594c114a08c33a5f9ade5e1c21e2b046782c2c3f9a3f38ca74c7ffdf1d216d76274c797c107eb768fc74c30042f92d0e90b888324414aec9a105ababbc4b65a0c16e874f9da4133e61b0f074c20043ffe0c8105408585c11eee8010f0767da62c6e0cb7040b830dc3f6e0bb773b46dda6114a1df30461afa23ced30c010be487b4db2d2171d0f8e82aa4157eb96958e487c9c114e0ca70553878ec1a76173b045d858ec178e15bb06bd831edf2d21f0d5778856dc1332a56904ea82dc4445e15c10568695a618021dc93e3f8e103f2d3cfe10bdf6e5a705c2b1c8ecb4c5f243da6f7c90532859943cca09650654858cc1a66179f6254b59a410becfe145f08302d6cd21e25069285c94143e4eb105776d9a61b4a8d48eb34c7c343f9a08b704cc8284537521e2504ea877542d4a09a5050f82bbc3be608c30f7882324107af8690fd78850cfb9a0b310f5185eec10f60c7b0f1d85cec117617fb058387a9c3e8e0aa7047e82f7410ea690efc34c33e417b2e7a90597820f5bf52173b059d87aec100e1f4704d396204ce661e31057a87e8413060b38efd4c21ec194e0d71111782f742fba08cd0b1d832b464261e0cf3d4c35641972162b3a1b8242c3bc6086b3c1666ea7435217d50b4287a143f5e0b2f0ef98230c114a09090600a56a4168e17470fa3878ec1a76173b0b1d856ec10f61e410568878c42ce195a9d4d485cec5b020a1f060a82f641a1268370b49ade4415dda9a98edd821ec194e0ad105ee85f742ce208cd16ad686a61802083d7014b8aa42e761dbb043d8241c14ce0b7106b8878c525521e410568858ec19761e3b055d877ec168e0da70684acaa410ea228b068685ff41af1b2a985d18788cb35d92a98ae083003c5530c01059d835ec3e8e09a73399877244f3617bb0f1d8331c178e16670b86b92a4c09a3840f254c20f417464bace254c77cdf0e216530461822943d328fc90f86abbc59a92590d045b82845aa5209d50eea85a94143eab290fd78850c166217bb043d831ec3c76173b045d858ec2ff60b07066382f1c3d4e1f47055385c3417ba513734876aca6100276f70b3182f64182a165b0f2d8256c2c16090b058582cac2d5617eb0f4d82bac10361e2b7f14832e41a8247d2ea94fe1c58c521e850b4282cbc3f5e4c7711518598c2cb61e5b04ad8582c12160b0b059585aac2fd60aeb040d878ad3c52fe29fc3885934161a8428cf14c20041792f87106a087e443d021f2929a0828843c2a41f9065c718a61002f87178149dbdc2cc6165b0f2d8256c2c16090b058582cac2d5617eb0f4d82bac10361e2b0b2682c3508520a9106a082dc43d02087b0510820842e760cb95814907e4182a0a1ec214c20043fba168d0ba087a043c5a0a210ada87bf41971f029f01487ebb60530b3b0fc382424f7e5e02986008850c8d2617bb043d878ec2e76163b06bd877241b423840c7e4f4f8410bdf7c98ef9adf263c921e9953e490715d001a7c9fc388594c1186dfd0fde4c3004107a1fff069a82cd42e6a0d9f0fef830fc17021f81053e87b7c3d32e9c957788577cc6fe7b75043085cec100e1f870fa3b62842c1a0c0b06d28290ce85a7bad31ea87c9c3c761667244dbd023d3930ab73449828442faa2542f8e4cd804c571b1c98be487b4c163a171d517068726107a1ed30be18208c2ede7dcd0bdb67b262f92087b067d9acbc2ce18ec98600820f43ffe0c590b2c82c5c3cee094f04e78773c105e1e2f06c087ef515929f3159a062b27499209d50aea877541b4a17c94f9887d3d59e2aef10f1b828446d9e63830f9382a9c3c7608bb0fbd831ec1ae20d313c0069327ee921ed50bea87f541816080b1b0085b9d3e621e3b0fa7826ec2f7616070433822142f920ba3567887c355de21e230f1b835e414220b710f3482b43ee9316534f9887d3d9692acf10f86abbc43c6e0999680487a142f920a1169a48eddb96930b050642b402413321e36e9a4c5f2411520d310bae82f74114e0aa7069d822ec2b760c7b0568859c39a93f8713a2a6352610c20c010be487ffdf49217110f88832443d520d17052b85b5c1816e949850887a64182eaef105ab943d4c7aa173b04d38b7fccee6083d0f69b9925ac9208fd060985ed43ffa08b30426bba842dcdd6498f69823cd0c91e649841e833d41b0616ccc324c7dcc3d99fa498f6987ffde4920c0b0ff982fcc3cbe814104597c927189292490b27900132493a24904cfb9f834493400526a8828443d32163b045b878ed5de21f2714208217b18931fff7c388573c3cbe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x93f616c87b7bb7b3ebd90fbfbcb63d7b3609545ec6af66103acbd98508bc46317b31fff7c38a4f654be216bec9ecc20f43da61fff676c82f0c2f861fc3041187ccc3b7a087d04ff820743d32a5d9050893545e9b217b6d2ece5545d9b2ba99446ca4764135e09d50faa85a94134aa1c9064f87fbc2d26cf90c8ecc3005ddc275d90484bf4650f221e410b9d85f543c6263014f6473b6775b2083d0f6982fb5e1b2f1190fb18338c14224d51566c821db75b31fff0eff8797c118617ed788c82185a311f2d98b7fa4b64157dd2d9eacc82afb25b31f5706078317d09b1c2d9861a8595c2bee1f3f482c77367f0e2165362907b3663f9aef98d66cc58ec3c76aef12d577d3662c761e3b577887b1c431e0c7ed26cc2074838af118c26cc7ffc2c1ed59904bf7636618161fed650c7a366431ed1e11f6287b1b11b31e85614c7c367f792e768d86cc7ffc2d7e1edf04df82afc17ee1dbf53ac7fd663baeb558dfacf1d643dbe09bf0bcf82afc3e9e1e5753ac832142d6e099949ac9385b4eb393596cb471d66e486ab593aef8205cf87e15b749ac99ffb56b30c85041694ebdf0e21ee126a3989fb26b3a35971ace7cc4173da3598442a7cc43bee1ebf0f2bb3565f0e21df30652a7a439ab3f871060e877cdbfa1b559860085f243ffe0c410520858442e221f110448832443d5216170bcb85b5c2bae1fd7041ba85653e6215ed04ab68566110ae8594f988255d88320861552c8302dd4b2b6690f1285c941a4a169704cb82844cb2a0c170b9d87f34194e09e71e8b82d5bd4b315d574a46a9663be608a5682cbe1c41562aea117818332c2d96d0115a048cb4c2c160b0b0b4b8325c12b20a2b06858366c2d72b4413339877643e2e0997054287b942e2a0979107083013d0b39f3104abbc46410c2f87121c6b416614220c16c82cc57b5f791e0598efb857b5e2321e992d6d82cec2e7609e778e47be662f92f8710ef98e2e54f3216a90f8782fdc103a9698d3ccc7b4d8732eb990b998775c137e1fed72cc7ae679732fe9904ab72e67a73216ff055f87fb5ced1d399860eb4a65ef92d1990edf70e67f0e2cd9904ab826fc3b7e0abf73b4b5a65bfa1cd99ff4ca56643efe16ff6accc2075ced1959985f6b9666107ad29968cc876f410fa1e9964ccabbc57532f9194c4c72667f0e20861050895d1c2f6dd199fc38bdf25e2320861050895d1c10edfe998be4be1c413521dd7041b8207524320861050895d1c182dd6998bb6a1a632d33f119043095d1c14220a36c34cc3295f0e26820dd4ce6a655de217b6cd4cf9da5e2321dbed54cc7ffc13fe1dff04bfa48642d7dd2998fff8797c2ebe0adf70f470a662f92dc991805822a47c05dc998600888bc2f761fbb0f1d834ec3ef60bc70f03964b419aa1ed517c585de43c82095130268a9633133eee166a4acc642faa16850f4285dbc135ef8710b298230c114a7a757e8c8598c4546d8090b9d8596c3cb6095b06538582c12160b0b0bee82f74165616ab0bf58306c1036) (ReplayFast.packedGroup 4 0xb2b94f98856fb65731df51fa7a42e325730801415c822043dae94b8c15cc7f75e97208bd05af878fc3d329f31526c87afb19730cc3525c7d2e61002e4b90540a52e61186a4b8f25cc230dc671a4b9d31cb68e4c12a1fff505c8593c1a9e16cf0ae785f3c145e9f310ba7820752173f1190f4c907134173083d0f6987ffde6721e7d04be82f0c3f8617330f998275c161e09ff0bdbaece57eb209bf0bb6820b43d32607edd9cc77d5d9b20c7f040e877cdc2720c0b746c7cce63ffea339056b8783dc67308a5731c68ce71a721f57060787f7c2dfecd390bb6afd643beaf2d8e69ce7cc5ced18d39f29c823dc3dee0c8f4f98b8163ca738e39509ca7cc4107a1ed30ef9bc36561b20b7d0fb18338c16660877766c859fdb1b2e1398452bc0e342730b97062b85f5ca75e08170fe6820b41aae1e577cd0b11c31c73176d4b1c85f5c103abf58cb1ce7cc53471e6398ef9aa0e34c730c010be48210413520d177fac768e63be6ea38cd1cc57b561b1ea398f69a28e42e669238c51ce48e42d9e1fdf4f98bcb63247308a50fffbb0e5a8720d4f0ae785f3d3e62abd90ba77b0e63ffe0c57056b8275d3e62abd962f8750e7c8721ef7541c790e63ffeb839641caa0e42bda1e0edc1cea0e4161e9f3165ecb20e350731653781c720e62ca6e9f1781cc7ffdcfb20c3504fb8267c17be083f0b1f82cfd2fb209996bec877d4b12248610be68277cb5fabc80ebeceaf642dbd97d9ee6c832dbcfb39f316dec87ffc187e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd1b8e03cefee500f30b4f0b17b86e37f73cfb904fb85c3c151eafb98442a52e39f731fff6ddc87bfc2bfe083f061fb8ee43b6eb1b90fffaaa64142216beeddce0ee54772f3b9059f832dc190a9eb8f9dcfc6e43cc60bff043bb8ee6190a94b8d1dcc295d877308c35aac60ee61802cdb905208295d6ab20cc355ec8255b9b73f5b946dcc2cfde371f5b9841ebc6e416fa1e6305ff8221549720cc355ec876fb73731fff0b088285c122e0ad704eb85f5de37308854f5c6c6e6110a8cb8e8dcc7dfc110ac1b8f0dcc22143f9e8ec8e0dcc7ffc19ae160f04bf85bfd3d73a6b90fab8303c2d9e0bdf0fef85dfc15fea4b90661b4b634d7308016d5c85a04179e0c2f4a5c76ae63fba92b9055e8337c2e7e) (ReplayFast.packedGroup 2 0xc8a0c33cea1e42eda9a79048ba01e334f30c010be4b49e4108209a9052b8775d8771d2798fffb31e413ee090f0b8782a3c103a0bf70661a92e4e4860c85051b731e63ffeb0794a3c8798de37215feca3cc7ffd08f21eff041fabee308f38db9040ea7cc43d7e1dbf0461afd6350f3083d5cdcb81e41afab07984e1858fc2ffeafb8f03cf01e4139e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbc90fffa45e42ee209290b0b829dc3c1e0b0f0647bc6e322f31fff433c82e941b2e1797067b8793c2d3e1e9f062f8597c1abe08df71ac877d43be608c30452820743d32) (ReplayFast.packedGroup 0 0xfffae5e41b320d170b3b8293c2b9e17cf0517bc6e372f3))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 32 ||| neg 43 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| neg 43 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| neg 43 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106)) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b54 : f 54 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b74 : f 74 = true) (b76 : f 76 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 87, 108, 113, 121, 149, 153, 168, 193, 207, 208, 213] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| neg 43 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 65 ||| 2 ^ 87 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 149 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h149 : (2 ^ 149 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h65, h87, h108, h113, h121, h149, h153, h168, h193, h207, h208, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 149/2=74 by decide, show 149%2=1 by decide] at ek; simp [b74] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b54 b56 b60 b74 b76 b84 b96 b103 b104 b106


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x277007743dba0edc06dd86b702b7405ba1cdc0cddc09b811ba00dd0fae07aec0eb836ba0b5d01ae0eaef06ae02ae8257402b83cbb072e032e8697414b804bb87170317408ba085c005d87e703e740f38373be0b9c039d0ece836701676099c019d0f4e83a701a770d4e054e80a743938193b024e044e802707c7783c701c74363a0b1c031d8747034740a3a091c011dc3c381c3a061d0d0e050ec0438383a0c1c041df8207000743fda0fec07ed86fb02fb407da1dec0dedc0bd833da09ed00f60f76c1dd80dda1aec0aede02ec1ced0676823b07db60f6c076d0db682db00db70eb606b6815b402d83cdb07360336869b029b7c04d838da0c6d02360436c00d83f5a0fad03d60dd6e0bac03ad0ed6836b016b609ac01ad0f560756f03560d5682ab40558395b06560256822b401583e5b83cb01cb4365a0b2c032d874b034b40a58125bf804b078b41c5a062c1a2d828b008b4385a0c2c042dc1058005a1fcd07e603e6c3798179a03cd0ee606e6f0ffe04e683ff403980d9b0d660566873341998099b8233003343e9a0f4c074d86d302d3406983a9be0d4c054d04a68053079360e4c064d0d268293009370e260626811341098009b0fc607c681e306e3782e300e343b1a0d8c058d8263006343d1a0e8c068dc3518051a1c8d06460246c1118011a1f0c0f0df81c306c34161a030c1d0d834301434121a010c1e0dc1c180c1a07fd0d060506c041837fa1c0c0c0de040c080d000687fd01fd60bfc1bf501fa877d00ff70cfa00fa87bd41de80deb0d7a057a877f00bd7c39e819ea04f5047a007ac3ee81eea0dfd03ba0dbae0b7403750eba835d015d609741e75073a0d3af053a013a871d408e810eb003a0fda83ed40bf80f6b86ed02ed433fa03b40db5827f007f41368036bfc3d681d6a06b50d5a055ac0568396a04b5045a005ae0f3407350d9a87bf00cd60d340535049a804d078d7838d018d41dfa06fc1a35808d030d4086a08340035c3fa81faa07d50dea0d7ec17a807aa1dd40dd5f00ea0f6a82bf405f80dab0e7e0d6a82b5405a839ab83350135411aa00d41f5583d501d5436a816abc06a83aaa055504aa00aac3ca81caa06550d2a052ae0c540455042a801507e560f9407950dca067efc172809fa03950eca06cac0b28132a01950f4a074ae1a940a950e4a812507c560f1407150d8a058af018a0e8a834540a28122b008a070a818541428042b870501054102a1fe40fe581f902f943bc81bcbe19e409e50f7283b901b961ae40ae5017287390339702720472803941ec80ecb05b201b28359015978059039940cca1a640a6587190119410ca00641fa5c0f4811fa0ba50ed206d2c0b48134a01a41ea5fc1d480d4a1aa5007e0552c0548394a0ca502520452e00a41f25079281c906c960b241f7d0192874903df78349014941c4a06241a25828900894384a0c240425c0ef8104a1fc507e203e2c3788178a03c41dc5f06e202e2807143d8836fb0762036286b141588058b873103314098a08c400c587d103d140e88168bc06883a8a0d4502a204a2c02883c8a0e4505be01bee1d7c06450d228291009161c440c4506be0222fc1088008a1f8507c203c2c3708170a057d04be00bee1e7c03850ec283610161609841e8503420d42f05420142832140908110b00420f8283c140e08360b82c100c143a0a0d0405058241004141c080c0be1a040a05010287010301604040805000287fe03fe703fc0dfc82fe407f01bf302fc0cfc827e007e787be03be41cfa06f81af982be00be439f20cf804f9c11f001f21f7907bc03bcc36f016f21d780d79ff02bc04bc805e43cf01cf3033c033e869e414f004f3871e031e408f200781fb983ee01ee437720bb81db9e0db805b904dc806e07ae60eb806b90d5c82ae00ae70e5c065c812e4117001730f9c079c81ce06ce7c167006721d39069c029cc02703c720e39031c051ce02381c39001c87f603f6607d81bd905ec01ecf0eec06ec8176413b034fb00ec0f6c81b6435b015b380b60736419b204d808d98036029f404f83eb3f07ac03ac86d6416b006b30eac06ac805643cb038fb83960196434b20a58025987160316408b010b3c00b018fa1f9907cc0dccc17300732047d06cc04cce01981e99074c81a6021f6007c1a99054c014cf87260326409321f180f1981c606c643f7a0fbc07bdc377816321e19070c030cc3430143202181c19e0c180419040c800607fa60fe807e90df482fa00fa70ef406f482ef413d003d30774037486ba02ba7f01740e74833a409d001d30fb407b482da406d03ad3835a015a4077a09680169879a039a40cd21a680a69e1dbc026906de816f026f61c6801bd0634811a021a700340fd483ea40f50375305d401d4876a036a7c3d780b5209a900d40f54c1d500d521aa905540154e1ca808a9005487ca03ca607281b2905940194f0e940694814a4125002530f140714818a434501453808a070a4185204280829800a03af43f901f93f03e40de482f2407903b9306e404e4807243d900d9386b200b2439920cc804c98232003243e901e93c0e9036920b4901a40ea4c1a900a92094900a40f24e0e4806490d248292009260c48084900240fc4f81e202e2407121d880d8981620262403121e880e89c0d1035120a890e440644c0910111200881f09e0f0807090d8482c200c261d080d0902848242004270f040704818240d7814130d5e055e870200af7f872f000243fe20ff007f182fc00fc4197a1df00df1c0be013e201f10f780778c0de035e20af101780e78f06780278823c43ee00ee30db805b880dc43ae01ae3805c079c41ce21a700a71809c071c4097818e3e04700871003881ec06ec60bb003b10ed8836c016c704d800d887ac41d601563045e0658802f07cf7812c022c401621f300f3181cc06cc41e7a073c0331c3a60367a0b3d06980498c02603c620e300631f868c028c404621c300c31810c020c400621fd00fd1c0fa037a20bd101e80ee8c1ba00ba209d001d1e0ed006d10d6882b400b461cd00cd1026882340034707a803a886d4416a03aa3019e04a88054074f7c08a010a200510fc807c8c0f201a7a053d049e0dc8e0b90013d01c88764036460590099100c80f48f0748034882a440520392306480f1e812441c780c7b868f028f41122023c0711870f074441a201223f8044078441c2206101a1182840084438220c100411c187837c20ee1021e041ec11c001c21f6107b003b0f0db005b080d843ac01ac302b000b0800f43cc01cc381980698414c202601c6183180218400c03f43e0fa007a10dd082e800e861da00da104d0806807a870750035086a84154005430e50065081280228787f707c841e4207201b2182c800c843a4205200fddc124002421e2107100310c3440144202201c21f830801084104200201fc183f001f040fba1bc00bc1c07803b820dc102e004e0c03803d820ec01ac1e02c01cc10660823007d060f40074105a080d00750706a002a08250402800c830d200520871003107c088000821f8107c003c0c370037ba1d8105ee01eee1ddc01810f4083a001a060a800ddd0e400640f024002ee8677401003e0307800580874041a000a038240004043c020e00060186800100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4704a38e2c2739336c911208ad843eb609470fa38f3226d9316bb0f5d8256c3eb60b4704a38f3261c9a1f4c9664c2b345f120b471c64cfa04448128c98bf988e226193178d14a4483262f1a1e750b7a82eac4e93080b07354ed2612a61ec310e088d265e421ed29ea4c5fcc12352d49872e87af410a639499e9882c8a52931e7518a4c5eac14163e49858d82c8a5c930c0115b087d6c2eb61f8104c887ec410760e3b04ad8336c174e0bc711b04c1262f621fb10be888bc25f132b61056689e263eb61f469dc4c37443f012b898bad87e0267130919066c48e2619960cd89ec4c214c137a0cd89ac4c7f04197125898be487a544dc216ba98c4c5e8c3da5218984a985d2c1b361ed30712828943e312a898600826244e12095b041d87ec42f6209910be8837442f921f810f5d8dc263eb6175a9384ccc2413113b098bf98332c2eb133098b5d85eec2f920c9d0be887aa24a1317ed07144e42617e617f317044c4262fe60bf29084c7b4c13c61fb29704c39741236089b051182df43f2532098bf98266a44130953048d82c6c2fe60a0b04cd82a6c3da609e30fc94ffc612a60bf3060585fcc1416091b044d82e6c14462df18fc98d7c617661ed292f8c7e2c10960a0b068582c6c3d362ef1851182ecc3f2526f19b388254a75e3095305d18f3c43da522f185c885f2279e317a50f618288c2d72091b1478c5fcc105530f18bf187e4a41e31f8b1fb8c282c16360a229bb8c7a242f520da906a44adc612360a2299b8c397412a60bf306058242c2fe60a0b06858246c11360b9b05f58a9c26ce30ba3051187b0c3da52a7184ee8288c10a61ec31638c2e8c3da534718505827aa48e3095d109082f0c6a61307184ae829f45b613fb18600825742daa0ad50fc082af4196a0ca105fe85dd25b631e7d04d94d6c612ba17c30f468280c10f131b1860087f0c3d1a0d730f90834b42d693ab186a182264127132b184008302c2d962cb191e08320269630e590bc2492c6109a28b09c58c39342e9928b199a0893046d823f318b458262c2fe60d0b04cd87c6c6f81333184ee85fcc2dd53d31934882a6a5a6317e304ee4d4c618060d729298c2e4c3d960e0b0b4d4c4c614161e8a9098c5fcc11353e31844d8b8c62fe60b2a9b18c354c184629209d18c2d0c13652a3185058c8c62d9608d89118c38ec76220cdb05f6890c6178e0a5c9c18cdf442fda0a5d04e382d6c5fa30bbb07144df46180209891ce8825842ec21f810bad8e5443eb61ebb0be44e74613122cd118208317415121ec705e38256c19b616bb071d85f243e5209b09668c26241aa62b510be485aec1376095b0b6d87b1c18ce2751852e82fb455212b5184c482aa4115209b10544828ec4aa31f5b045d4e5461aa60e5b0bad8256c3eb61ec70fd38cb8456c13a5184ae827f43dfa0d729128c24842f613c5186a985aec1376095b0b6d8341c3d8e0c670f4a8297418ba0bed12f04ee46131216a91cf087a5417da0887052e85b6c2f8d39918b3a82c6c141617aa90c8c32743d513e91866c8ba46164616cb1348c282c16353a919f4085f225523089d07194ca4613120d530f5d85c1c1b8e1fa715b085f2418ba16a9054e87a546e231eb3071949c462e0e1e949d88c26241aa6083b071d8256c19b616bb05d382f1c2f920e33054e831727c2316751708c236410d60d0b04e54e8461802095d042a8295415be17ed1a08c297471421ff49c08c26241aa63ae1052e8317417da39e10be485aec1376095b0b6d8341c18ce1e9512f0c25cc1c6539e184c48354c153a16a9071987a54174e26e184ad8341a75c32ce104c44ab863eb60dc69970c317417da3ce1854e838ca59c31ec705e385f1c12b60cdb0b6d85aec1c7608870be482ec419521e9495b0c371c3f4e23619a00829727ac3095d04138269c157a39618629827f41ca5316185bd8858612b608fa9f30c262414761ebb130082ec274c30e0506fd85fec12b61f5b04bd87dec13b20a389c30c20043d120c8106a482084175208b09bd0c254c17f20a6306998aa8267430e5d18d08968418ea0dbd066c496861b9a1ecd0fd94a68616aa1ef498d0c39743ffe09dd057e831d43e5a16ed1550c27d411a932a1840087a243dc209e10b984d286528209529250cd6043da538a19ee087e1a5143099b0bf98332c3eb13f218b88835225e4309eb1b90c282c173527218f92837b41c521f9d1ee082eea7a4316951a0085e744a430ba71c90c256c3d8d2921845987d0a62430b5b0ba348486113a0bc30f464b88612660e329b10c5fcc199608d89d10c397412a60bf31c108930278430e5d04a98312c668238218bf987e0c4601302184ae85ef418fa0e5297e0c5e94197137c19ac08d7024f8308010f508a60257830b5b0bbd4cf0616ae35c091e0c266411b13dc185ad8271a5b830e5b0fc04d7061cba0953071187e0c628131c18fb987b4a43830e5d04a987e0c428136c1840087a246e820c8105a887a84116234410fd4835224983095305f98302c2fe60a0b048d82e6c528137418f4485e847082344106a44cd0612a60c4b072585fcc1a16091b0bcd8a5066b02314196c087b4a42830ac304ee4f906193a17c89720c32c412820cd89320c317414ba2a41864e8c9062fda17c89120c262414d209690be44d10617521f5104584e1063f520e1106584c1062e7608bb04ad87d6c174e0dc71dc0cd00418b92b818f448254c18920a490f694b6063ee60b229ac0c5dcc3d860d229cc0c7bb414b929818bd083202630317f30bb54860610160d1a9f40c256c2d752e8184ee8320417d60d0b04854aa063f4e34011c4048a061802175b045d87e0413e20a889c40c28ec3d760dc71040c7ec42f620989062e8297415520c290be44cc0612b60e5a9180c246c1c453d0186a282a0c19b135018512821142fc93901845d85a2252030a79045c4c4062f4a1ec30f5c4f8061c4a08389700c7aec2f6226018be885f22740317c90f6887e0264030a6d05cf835fc11fe340198008354a48031efb0bfd82be410093001857987bcc1c65) (ReplayFast.packedGroup 6 0x1fe50514832943f3a0e3305398e5941b0a0a8e9bb2c7a542d4a0c6505478b31446cb095305958266c2e0a256585f187b4a72cb095304098ad14113617f305958266c477217049d32c80e42d752a658b5283194404a0a8e9e32cfc94744a2b249a32c27c460c924658fad8e19611763c249432c22ec2e1130658547829142ee209f112124de963d2a172507194ee9610160acb0bac4ce962f4624a514d28214a5b4b213115a24d696113a0d7292d2c214c2ff229a5864d8202c1a5521a5860085c841a421fb89b52c2aac2fc926a58600826242f621fb104e882f445dd12ca599928e894614924a584a285e8c144a0df89852c36b4564a3f2596f48ec642dae17ed0fc68293a564b396919484cc9616460b1b050585b2c524935258f618bf024a4b17910fd84e4961996292586a285d62624b0c010bd887ec41ba216910fc049896598a0c4a9d12cd004174e095b0b9d8f0961b5a16889612c5dc42de2242585478ad1410263e31044248096568a081317ec8226a6f8b0a0b06f188fa2778b0b7d04ee4af161002089b054d85a6c2fe60a0b07058e312738b0801048d82c6c3e3617f305058342c17e60c4b0bd58262c7e8922c58fe0822c2798b0bf31662c5fcc785134c5848d8a3c4157138c585f98312c3d161fab1fa2c32044f8220e913a2c59d4104208b095a2c291410261f9291a2c5ec42f722d4590b0820ea6a8b35850f48830ec57820d3898a2c30042f62083b04ad8396c2f761f81057887aa2648b172b1bec8202c3fe626789a22c22b41c6d2445862e87a542f8e16db0443481163e0e0cdb071d4be1612ba1f7515c285ef415792b8584ae835d41bfa1f749ec2c5a6c10a52d858b3e85d0a6b0b1e910fd8496162e7608bb18208256c3eb60ba7161c4ba1613120e5b0bad8256c3eb6083b0f5d87ec41b2217c89a42cac1412a5248584c48354c2eb638290fad85c743d761fa715b08a3a42f912b05846c8332c2d961ecb160285fcc14160e0b0bd285bac13360b1b0b4d87b4c10a60ba31502c87041445320584308368448322df89602c332c2d961ecb0bf98282c1c160dcb041585bac13360b1b0b4d82b64197208531378887025bf3080104308d8e24bf316d70bbc8343a53f31f93044d85fcc14560b2b0fbc85c124df317670bbc8379a55f30801072e83654172a1f5f0630884e249f30e5d04a987c8c11460b1f047982a0c1a8a1ea50f4c82e4c7c62343891bcc372c105637c896bcc7a2412a616c5047985f9252f309890bad87d6c3d761fa7111c85f224cf308010b5082e8419013279962c8896244f3173b045d82aec12b61f5b0b6d87f1c174e0dc706d38fd625f7308010f4482fcc18962bb99b4c8320267732259134c48ee61b4a1ed29edcc5a0c18e92db9842687d7a6b730c4b052585fcc14160ccb04f58896419b12eb99b1082fca6d730dc3051149ae63efa0d229d5cc2fcc181617f305058246c59730b9b138c4d2e610020e5d04a9833743f060e23048d82c6c3e3617f305058342c17e616cb04c58b4e65c820c809a9cc7e0c1c452539840c8244469320cd8989cc289c157921398b41821345c220c749b1cc368419012639840082fcc5bb20dc10640488e61aa63829161ccb46456c13439872e8254c11460aa30b824c0e61cb6203984ad8ff662e76168897eccb8c42e0937d9859585cac2fe6080b066587bac44b208d896ecc28ac16561f7905824e7666db2080094ecc32dc16f20c6e90ecc7cdc16f21fae976ccf564100136d98f75837ac17d6080b07058342c2e560e2b048587de419020cf105824c36614420c80906cc5c4c69613f5984ae87eb414ba0c5d1bf48ad663d060983055e48d662ec60abc9eacc2fcc78d20c809aacc312c149617f305058332c18162e589f2cc7b2c5cb308d91b2cc20041cba0d9911e08eea413b92259872e82c0c5e312c59868582faa68b316eb04f585fcc1416091b05cd8d2827f3323c1066c8de6610320c8093ccc397412a61f8304914ce664332271891ccc7a541a0e1f0704ad8336c53d20e3b0fd84c666186a09dc90ccc39743e060d0304ee4da661aa20d48934cc5a2c131617f306858266c3e362718964cc2344116134998b658c4c419613899871982af43f4e1f5b04134fc6668322b60978cc220c13b9371986f68ec624e33351905914ec6672d22b60958cc300412ba1ee905f4820125a331fed15484d46612a6177318e04e46613360b9b0bf98282c199632b1040c833624c3317f3062d4e8663dda17f4950cc308c3f0e172712f44f06655020d751a0cc7d6c3d0d24199c84884a270331fd10bd84a06619b60cbb0b44480663d8e0c6717f4c9d4418b937e986a98394c14a60cb30539838ca47d30a9b0fc94f7a61b5a2de98b4489544550125e98fa185fd273d321690fc04a7a618020989072d85aec5dd31f810b4885f224dd309890f5d821ec432217c89174c354c1c52085d06528aa4249d30c990fea85b0251d31fed07194c3a62fda2b609074cb5a43d113f6984c482e9c18ce095b0b6d85cec137617c91eb4c5bc411112d698fd482ea41a912569864e8317272d31f5b1c804a5a62e76095b0ffd485a613120e5b0bad8256c3eb6083b17004a9a617da0e329934cc104151122699fd48200278d30801072e8254c105616eb04ee8870410863fa99ac485ae25f530e5d04a987e0c14453ba999c483202575309890bad8e0a43eb60c9d0f5d8ad841bda17c894d4ce644164531a984d6827541ae93ea998c08226a5d5316ad069a82cb4118e0cc704ad82d6c3d8e17a71dc04d2a62fda22309254c3004174e1fa704ad87d6c1076175b0fd889ca613221f809d94c7bb44a512b29852e894841c652329862e87c742f912d2984ad82e9a6a5321810fe5494a6135a0cd51ce44a4a6141616cb066c484a610020e5d04a98320417e633710bf987e0c56e1222986f187e4a7853091b05914b0a610023a210640490a619f20d849c14c396c2eb6095b0fad87b1c3f4e3b809be4c2b64520127c9990487b4a77931f810b9a835d2679316bb0f5d8256c3eb6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cb89fdecfeb418b92fbd85f98f6f4181527bd860985bf2777b31990b3a4aef61cba33bd84ee88ef6598a16ea9edec5fcc1416091b05cd8daf2737b0dab0bd585fcc1416099b058d8daf66a320d22935ec351455793abd84e083202557b0e5d04798fcf4497a0b7d1ca487e4a497b0d23058d8282c153630f0905ec88244f393f3d9c6e8acf44679373d84ee8ddb4461a16ea959ec2c8c6f8a0b1a919ec254c3da63c290bf98f33410a63d3116c04c4f67102255105444f8f675ba17a11e1485fcc189620e9072e8254c2dd633dd0f3a85eac3f560a0b070582c6c2d360d230fc98214c17660b7d1e664cf7610020e5d16a48350413ba0cb10f458262c14160d0b0bd587c6c2cea177d06914eb76738a0b22956ec226c153617f305058266c163624dd946e8348a71bb2cc504cd4a37612a616c318a0483762f3209dc9faec2dac2ed621cc9baec7bb42faa1f4c9daec7c8415192b5d86a98384c18e63d5d86ac87ee25abb0b5b0f9d85a224abb0989061485a2414ba2ae1045d4f9761b22265c972ec37b414b9365d867a832324cbb1fb1061d82d6c1bda2fd0912ec2ad42f860a8c962ec30042f6235851dc44e176193a0b6515348217240bb0e5b0b5d8e8025f3b0d9505ca821d24f3b376d06914ee764a1a1e9511cc87c1c13a20cdb1dd64d6763d8e3301160e4e676174e0c6704ad85b6c10761ec704dd882024d3b09ad0f5f4ea76135a1f3e954ec26b43ebd329d872e8ffb4793b249d072e4b2761cba338d124ec5c0c120609dc944ec2e9c3f4e0c6704ad87d6c2db6083b0bad826ec4d49331d8600825741aa61fd10bd8820ec1c76095b066d823ec1b0e0c4705d38259c3e0e0bc71a0089fb2443b179105c882a92583b1ec705e38256c19b616bb071d89a92403b0cd51d0c4ffb610a61f9304318b4c24fdb0e3319f68295445d933ed84c48354c1c66089d06b287f0c45da085d132687a543f72247116768a4b419ea168505148aa2245db089d0fe185a3259db0c0104ae827a41bd21f0f0fe885ec45a8a0bb897b6c2e443f61376d872e8254c52da1ed304cd82e6c2fe60a0b044d827ac778a1f9294b6c397412a60cc305d982774555a1f929336cb7e41c320cd89536c28641901326d84a9820ac13361ed30f6185e942d71386d9a008a1b614ba0c5d1036c27b455213fad85e388eb419b60dd11dd6c38ec2f612bad858e82ab418b923ad8f6382f1c12b60cdb071d85ec43f6217d114f4486b613c61ed29f56c7f1c12b60e269b56c300413220b911cf44aab6426216ea9956c20041cba0bf306e5820ac2dd609dd0b8c8346419020ad911344bcb613120ba70fd38319c12b61f5b0b6d820ec2eb609bb1296c5ec4624a26009496c7f441aa63fcd0bd882c7410760e3b04ad8336c188e0ba704b382f1c3d1a3401071983174185a0d6506b94ff361aa61fd10bd8820ec12b60ca705d38259c2d2634010719835946b4939cd8f448254c138a08f890e6c29343f993ecd872e8212c41e20d0b05be87a6c3f2532cd92f88254a459b1f790f824f3361cba09530b758266c571938cd84a98332c3d9617f3070585bac1336169b15a64ed3610c625a495a6cce343da5334d8f3c85d62469b0953066587b2c2fe60e0b04cd85a6c10a6324d0fc94f9361cba0ba31de28288a4c9b0d5305d38259c4219324d8bd189592449b24850f8e8e0a2589b0e3b1d888336c13da24309426c397412a60a4b07258282c1a1609eb0bcd8ae3658e209dc99c6c397410a61f9304318278c13b9258d84a98246c11362ef098c6c354c2e0e1fa7107a87a526d1b0e3305b287a52751b095306258392c2fe60d0b048d8226c2f362df106914a236774a1fca9846c7e4c7a620d229f86c36cc1c652f0d84c48f1442f9209651dc889112661b099b1186cf5241a453d0d85918d4a417b1350d86e889ca24a1b096505e887a54408a17b09086c35cc1c653e0d8b5d826ec12b616db0f638319c641b2fe906a94883612a62bf512fc4b03612a620751fba8e8943cf2269516528fbd42dae25f905bc85c3c57eb1759066582b2c2fe6080b04158266c3f9635250f698389417b13ef584c48354c109a1f8d04278293c10da28f50be485aec1376095b0b6d8806251eb2c25064e8c9a241eb08a507194fdd63cf226950600826246b2a2a550fc08396c2eb6095b0fad87b1c3d761fa70be48d0044ad20d53043682424109e084d0bc685b5c149e0c9d0be8821744dd20bed05b2838ca40eb0c0104c482d247d6a340105d387e9c12b61f5b0b9d85d6c784a1e790bac8ba446b2a2a550fc04fad66c6a0c791a9a89a5412a63d3504368213c109a16d712fc8e49416f217f30b87820ac133617591a9287b4c15960e25040587f2c17b13d3586a9896142d113535860089a546b2a2a550fc08a5e410da343504274d8d679aa170f053c8b2944baa086d042789a54686b0c011aca8a954109a178d0fc085b5c149e0e5b0bad82e442fda095b0fad836ec3d8e1fa711744975618020d53134a8d65454aa1f810bad8895470521f5b04b98cb563f4e22d594748ad8279ab3c55146a836b478ca1e791df24a35618021e7910aa821b4109e26951aca8a954109a178d0fc085b5c149e0e5b0fe882e4412b6083b05d8485564d2a0c011aca8a9543f022a65112a4a95612c20b611cca489564f2a09889e2ac3004131217711a328ea5412121e79134a8c6546b2a1f8113cac396c2eb6095b0fad8341c56c22d95851487a526b2b08e10bb08e656109e084d0b6b4c6562d4a0c65054782c1476120b2a934acba442eb13a9586d68e45478ca38950b3c8343c3e4a2a650f4a4e25612a60d53120a8223c674a29150f4a832942d12173b04ad82e9c1c660db30f698ec24133539159cb485c1a522b09530b5283194151e2365058285fcc2e56091b044d8202c1a461f9306cd8d7c2482b0d53059285a242e7608bb04ad87d6c174e170717724ef961aa60a890b9d822ec12b61f5b0b7d87fec174e170706e38eb94164a2ee58f4a8dd941aca2e209d72c26241aa6088f067c8ce946eca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff1fd585bfc13fe1f4f0bcf82f7c2cfe0b2f0677832fc2cf22d230456881aa60d7087d0729481ae128a2abc9fd5c22743f392fab95298afcc2d9a3719060087a241312095d06a987ffc2dfe09ff042b827dc3e9e179f05ef859fc115a0cbf0b4485cec3e7608bb04ad82d6c3eb60e5b04bd85bec120e0d8706238391c158e1fc705d387b6c2ef617470b938229c1cce0a3b0b83839343d2a16a51905833d42f7e2f231f6587e04108209d50f3c87d34199a0c29050e8368c2d820e3304be835941cca16e30bd78387c2df23c2116148291410260d49042c8ac0c42620b929f65c7ffc3d8224cb053c859e412f217af059785cdc13a20d910f584932e3d12095d04a98354c3ffe324b0732827c418ca0e330bd7824cc143a200b1e1082334157a0d4906718256419f238dd1ea187b4c3dc61ec3048e8c02a64971e8904c48254c1aa61fff070f829141026390b06d98274c1aca17af04ec8f08458520d4904788bc2c15da0c291db182cbc11220b231ac98246c1a3617f30405828ac16560c6b04cd87f2c190a1f05047a87b4c7c020c590fbc8270c65592f0b8fa6823343daa0da30b7182e4c2df2089b0bf9828ac165622cc9c85c25741aa60e330f4e85d94143a200b055e82cd42f86088c9905c3354183a1f4c9e05c7a2458520ad106a44902e12a61ed31da48cc326017212304a94802e60e208e305664bfce1cba09530f918228c17252bf38fff8d88c2dfe09ff042b827dc3e9e179f05ef859fc3cf2247317398c3cc6fa6233304ae8e3cc69e60abd1679c80e43f8d34f387318f74c18a538f397698e10c2d1130f39ffe87ffc56e60e1312b98294c3d0628d295b9c5a241aa608bb1c2187d6c2ce6271092b9c7ffc1c2639150f4a8c00c68e616889739c5a242e7608bb04ad87d6c174e0a3b0b838f2cc3d29347393a9833ba48e708410b4485cec3e7608bb04ad82d6c3eb60ba705dd828ec2e0e1e950fff8f2cc1c520a110fc885a442f7e1737179182c8c4d323ab9048d899e42fe62fb90b984f2ce13120d530fff830a43f6217371d99859cc1aca35830bd7892c4197d3b3386a9828741c6533339a0185cea46673ffd12198ff4a5a670801133c8320414320cd89499c2b9417521e8904a983524138a171f042f839bc77a609f89119c398c604209b29619c358c1c093433981c87e02486709631be94e0ce41d22543133c82e6469713fd39cb0825725fa73921072d4df4e1aa6270307194ef4e10020e5d070c828645d013dd397698c08413662d5d07334e74e12a60c0b17de8282c2d8630fc9769c30042d4e0da704ad85b6c1cb60ca7055d87e0415120df104f887a4a51a70cbf16918834e72d20a3a9fa9c336c130d2f5387318260c1ca5275386a987ffc1b660e6506b2859cc1c3e17af1ac18211449820cbf16fc87a6411b20ccb0b6585fcc4df92a538b4485cec3e7608bb065d8256c16b61f5b066d8396c174e0bbb0bbd828ec2e0e09870f4a85a941a8a39929ec9c2c8c6a521fd89ac9c2c8c70c609f49cc9c20041cba1fff1649823a419d20ae90b7487a3c129e1f4f06678273c58192c93860087ffc644616ff04ff8215c13ee179f05ef859fc3cf2211316918bc8c197e17bf060e838a43f221f810b9a833541ae921138f44839741aa627a31271838cc12662a231d46835745a920d49147e8287410020c010fff838a44b1a0a110bf982fcc1b960c6b12b185efc172208510fc885cdc165e1f81107487b041646269906408346c3e620b19040587d443f9616d90bec4938e3ffe0db307328359451fa0e1f0bd787f8c18b229f89db1c25741aa60c23069c828e42d662d849ab1c26e413b12563840087a243ffe0b231a318346c17c208f504058ab741cd608eb0429837d43f4616ec9a31c2c8c3dea386393a48346a50c70e5d04a985bac13360c5b1084827724f470d530fff85bfc13fe0bdf1951829e42cf209790bd782cbc2e6e0d6506c887ac41c660e2904dc85acc1a7132a39ca488a8e10a61f9304318d50a6947089b054d85fcc14160c4b0555883a42fc92f238fff87e342e6e1fb10bd88374453d1232384288f48e183a0e289691c7ffc2f1a084d0bdf8bdb42e6d31239a8087b4a42470d231f6189f24123536239c8a87a54644616889511c82f46a05322386a985cec1176304104ad87d6c12e60ba7116a4c08e16b60b069011ceae44cf13fc386a985c1c3f4e368c93e1c30042e4217f095e1c2624193a0c5d0f638371c12b61f5b0623822ec2d1a1f2905444fb0e1a461fb3130c8246a4d870a890b9d8256c2df61ffb12144f30e13123901059287d6c3d7617c90b7882a242e760abb04ad85b6c3ff60da706c287fe418a53d4385448a5a4170935438bf18aef24a8708011d81899e41c8a0cb10fac822c412822fb9058887c6254870d451d814c90e100208610f3a85d0419b13443854b831846541384384ae85cec1576095b0b6d87f1c1b4e210293c1c25741cb60adb04ad85b6c2d4e0a2710814d60e157621830b6d87a0c1b4e0a5290c1c25742e760abb04ad85b6c3f8e0da7055e8260c14a53c8384ae8396c15b6095b0b6d85a9c144e2b5905294fc0e134e39030f418294a4e07203905d34ec0e4cf208d89581c7dc4134a2dd89181c5d4416a20dc29681c7bc42f91350399fe8254a4a070e350fe64e40e12ba082704d38840e157a0a530fde8314a6c07095d069a82c741aea1775062e821f43d8e3403855e8256c3f8d38038b9a87e0250070d1d0be64c00e3ec60c531ffec5a241b4e16db055d49ff6150a1f6504424aff6186a1fcc99feca3f416a636fc9efec39741646091b058d85fcc141616eb054d827741a8a30f09b7ecdcf41cb926fd84cd8282c163635c0997ec2c8c16360a0b054d83514445228fc9c7ecf3145bf128fd9c6e88cf261fb0b9b0f69483f61cba0953135e85e0c3f060bff07118246c16361f1b0bf98282c1a160bf3062585eac13162df90f3a8e9f47bd21f369d3ec200441d239c506a0832c278fb0a0b06058b7e268fb3fad052e491f64f8217a106058e7141416) (ReplayFast.packedGroup 6 0x352706f38fcdc2e5a0b23134c8346c1636344304058282c2ece26f9073585b2c2ed229a1066c87a5c1c321791040b83494118a38311a0082e9c3f4e095b0fad820ec2eb638e70fd84fcde1cba0b2314a482c6c1b7a2928959bcba5c1bce2a370b968b4de6a063537872e8c4dc2efa1f7d1f084c4de1cba0d231cde82c6c2cea0a0b057e8c8c2546f0e5d04a98ee5c577a285706918e6f412360d1b058d85c6c3e3617f304058282c1c160d0b0515822ac2dd6099b05c585d2c1a561eab073585b2c2d56098b19138236419b234430bf385a6415fa17990f8c85d9c4df20c750b3a8e734142e16f90bb4831943fa2174510ab836cc3da6218904328de842fca0b4d040482dc242af318d0fad8aea43df60c07067c830044e8e37fb0f428b13412420bb11c2bc7a443f012857872e87df45d2208d89fcbcddec18b92f9786c38311c19ea168c9dcbc2a542d2a34010fd387d6c2eb60b230f8d8342c131634430bb38fa5e71ce2f2c974bc3764422e0b23072e8254c3ffe091b068d82c6c2fe6080b0505825ac19d616eb062d87aac1cd608eb0b6585eac13ba08d9057e87df42cea090d068e82d4c2f6633a0908bcca9c10021e8910f387b8417c20b5705008362416460e5d0fff8246c1a360b1b0bf98202c141616eb0f55823ac2d9617ab04ee8236415fa0c7514538d64c1aaa29c7071285bb243cf0e5d04a98999c42ce08a3065188d9c11b20cd9040c8c39a59cf0bf30bf98226c5fe538e78600825846acd30e7840082c8c123617f305f985dac19020c210510820b246cf1ecb070585a6c5fe535678bb087e024acf0801046c833641732379890b3c2c8c7ccf0e5d048d8c29c66612667840087a2414e21e71060788ef41cba09dd05918246c163617f3050585dac2d9608d9067e82bf410592ba7925383972674f1e89072e8254c13ba0cc30fbe82364199616cb0bf98282c13360aab0f6985b143d8a17e49953c39741b2e0cf70fbf88ef4494f09dd185382c8a514f094d046a4c29e1002091b058d85fcc14160bf30b658236419b21f991bcc4f49e2d96338919584d49e18323e909293c20042dd60beb0bf98342c19960dab048582364744f16751513cc90c61b13227872e8870413ba0d2306cc8be6a484f0989062e82274193a20279c4385f227f8f27c707294bf1e14a623c7072949f1e12ba0d53048982c4c70b523c784ae8354c16c6096312e3c2af41c260e3294e3c20043d120b010f708378414ae0b5706f387f642f961fcb0bf98202c2dd60d1b10cc82c8a518f091b058d85fcc141616eb0b658f86a4e8f2d470f4a8ad1e13120d530652828a456512d4786a98341c110e095b0b6d82e9c2f8e0e330ff6829726c8f1e8904a98318418ea0dab05d585eac10d639bd0bf98202c14160d0b05d98312c16561f2b0f4582aac13960d491074822c42fca0cd90494824943df223fa98c3c354c1bda0a5d0f638271c12b60b5b05d38399c1c660ca504b1888cc7ac1248796dc830da710f32d506a94a21e13121ebb057d85f2412ca0bd10bdc49c1e3df617fb057c83012660f08d91183c83747a0f0801046c8ce245ab525078697835e41b5d290790748da6a620f0d211dae4841e193a30410b444b81e195e0d790fe74981e3d320c849d03cd6047a92326c9903c200476062679116282962680f0c65104d87a54151225510b834801e72d23b3a9ffdc23a419d217589bfdc354c7f5a2f2d1dce8dc4414b923fb86d287c127bf708ad05bb4b7ee575236da9afdcecec57521f5b1b9d4a7ee128e1f47157d487ee2e761f3b04ad82d6c1c8e1747157dc3934199932fb96bd8db6c2ec60983072d8394c12b616a6947dc7d6c767530fb8f3c8edec7ef727031a004bdee62421f3a9bbdc26246eb60d529dbdc351442f52b7b84ae8c00c2d12171319994b5ee12ba36db056d8f20c2db61713189c485ee75760b691d9d87d6c2eb608bb04798397473762dbb04ee85bac13d617f305058226c173608c50ba2836dc2f6e1f93042985e8c17c62b809eddc32d43f012dbb8462836dc4b770e191da64e6ee6e760b771f5d82a842d113ebb935d8d40c5a922948935dcd0ec2d113abb85b48c4ec76761f5b0bad8fcec717617450bdb4e2ee2f321fe313fe8f8c43f253f3b96ed82ddc6e7736db1c8049cee78b60e529d9dc26241aa61ebb06e387e9c56c20c5d04f6837b476b5293b9b6d8a76a62770e5d0fff85dcc6a320d9b040587dac15d63ddb19ad823f450052c3b935c8236268770c0104c4821342f1a0cd70fbb85d8412c23e0d0fc085d6c72a21f5b187485f227bb717e30fe64b76e2fc639db1f5487e4a73b717e315fe4a76e44f2168898edc7cd4116a0abd06ea87e026db70c0105b0823843f012adb84138269c7cb522db84c48354c3f8e082704ad87d6c3d8e1ebb0fd38ad8418ba375b8bf682fb476b73ce10be44ad6e18320bbc99adc5f8c4a05235b855e8375470052d5b85cc832026ab70d6112adc7d843f01395b850c8386462b70c810fcc827727cb7095d1e2d8fc0c1ca617750fba8300c3cfa0abc9e2dcad6412b92c5b8400826843f420c809c2dc2af41cc60e32982dc38dc2f1a09369fcdc22b43ebd2f9b951882c6a6f3708ad0f5f49e6e115a0abe9dcdc20041cba0d9505ca87d7c629208749acdc254c10a61f93194e85e8c1bc623489f4dc370417820c849b4dc20047606267905cc8b4e2653717f305058332c181609eb1e0d4926e2fae1f8d040f4a26e1a463d4914314826e131216f10632896226e371e8904a985b141b8a1fd70f4f820bc11e61f111ec94946e13120b490fe4823cc4035211b93e08b2627c370801072e899b45bf209dd046c833643f322a6c9e0dc39745a663b03133c87e6419b20e1904ee4806e13120d5317d5828a4164a1f250652820a42d12173b0f9d822ec19760abb04ad82d6c3eb60cdb0b6d8396c1c8e1fc705d387b6c2e8e08a7051d8371c130e0da707198f9ac1802095d12b58d60c1c260abd04c18394c3cfa097d05ba85b047005256b8b66839343e9a08cd0f6a85b8a7cd7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40c10faf8c52418e940c19b6d85d6c3eb65b40b7a0c83a4189617f306d5831d4f9021f5ebda0d990419bd5b418f5d8371c3f4e3f9715b054d06ec8208f32f2082a0c16460d1b058d8202c14160e6b0bd585bd415da2b610fad85d6c76320aa12120831d43ebd5e41861b931046bf61f5ebb20c5cb4c4822a9cb320df104186e7a418541823cce4824a41959f8db3ae483172d04368ee6ac48316833e00509066ab60c00be20c36b4e8820aa130205310618c26040ba20c2a0c6d9d54418f8887bd2c8830c61043687d7af0830d5304998fdfc2e660e3305768feaac0830d453dc0501061b860d22bfc0c34d4163a0c5d0f638256c1b0e0c471b2e51e063d762026bdc0df60418960e4b0bf98342c2f36351905418f0a2fb030e0d26c082a0c4d314d818f448254c11620cb1304087c442e221eaf0517835241af20b29314087d7c55f21683063a836ac737a17f30fa58306c13360a5906e18d46416a63646b140c2a0c850336cf3e40cdb6cb903175b1c1487d6c113a54819c438ca42c9030cc505b491402f10308010f44822c419620d110b888aee2c1031e891a208fc8419615f018fad9bc063d76319ea780c2da4198a1f9d0f639cc041b8d7b01a70083362b6032c5b046c9280419b1730184ad87d6c1cb61e871b6d8ab6aba031eb9045c8870418320ad8aa80c28645ab56501913c822228a03293b072d85d6c15b6095b0fad85b6c3d8e16a70fd38289c7eb16e0186708db3a9c030801072e832c46d363c1b1903825041aba1f18a500c200418120a09061082d0419017c018400839743d6a400104f2837946a32099b0bf98332c1b56500117ce88efaa00308011ffd8397280030d451dff4fffe3ffe1e8f0b8f88efc2f3d3bff91ff88efc3cf23b9a91ffc20041cba08e906748cd343cf22e9094ffc7ffc13ee1f4f05ef8b7e43cf23ab8937fc20041cba377f06ca82e542e3e16df0f3a836ac2fe6099b1a8c879e453513f7f84a9834cc2de9377f84008397462fe08e9067487a3c129e397f06f28a2846a31397f8f3c8ba443eb1317f8fff88efc13ee179f0b3f891fc16aa1e7506d585fcc133635190f3c8d67a48ff307f0f3c8b3145f7d307f8bb987dcc1bca285e97dfc266c6a3231490f3a859d42eaa2e5e91dfc7a2412a6223f0736825b41ada0b6d067b823cc3cf23abf05aa8e3f441913abf872e8ecfc5bf20bf30ff98242c6a8617f304058342c12361f6b05f58348c13ba177d05e64ecfe1a8a393e959fce39c667f0e5b0bad8256c3eb61ec70f5d8909a727f0e5d0f3c8949c13ba2a5f0bd5821ac14160d0b058d8272c5875223f8f3c820043d1232df0438831c414e216710f388312419ce16b7043b879dc15ee17f7050785e2416d23edf05508c77c13ca2e1e98efcd67c4f1e0b229f6fc967c3f0a08c506db823cc4b763dfc996fcd57c3d1209530fff8b57c2d8a1ec505c4821245bf20c61053082fcc2fe60d4b0655821a411e60d450bf24b57e75722df89aafc23cc6b3e31490f3a859d42eaa2cc5172fc20041cba0bf30b758aa7a54bf0801072e879d42cea1755051a82bf45d720c80942fc20041cba09530f698eae413360b9b0bf98282c1b5609eb0f3a8ea7c2ce9359f85aa8c3224b3f0dad187d4e67e3d220b3894cfcb4a41075319f86e38909a433f0d25158c4fa7e13120d5305e285f143d293a9f8baa8aa7e13ba0a35064048a7e100209791d5c89f046e3e3149108f879d42cea1755178fc20841901371f85f28d4641336179b0bf98342c2d160dab0725832c42cea171106888e182423f261f1f0fc989441d12e1f84798fcdc5a6d261f934c822c2743f3f37072e8d4dc4a4e09dc9e0fc20043d121fff048083404160216e10f70827841bc20be107248239c2dce0d170f8b82e5c10ae0e570bab828041b121f890f3c8be3c1542272f05b4895bc2e5a0c6d0479835145446326f1a81899bc12660d7d0bf38ddbc76de17669bb7c318410da0a969db7c354c513a0e33198e85d143d5a1fc31fe6495be11e62ecf11d78d9bc18c2176717d78b7a26cdf35fb054b499be1b320ac31a628348a64df248f15118d6bc78520de70bf9835e4105616eb0bf38870415712faf871882de44df217e71ad78e81c481523af872e87e144b5e33bc9ad7c38947b2525af8ba282314142e08170bcc87f8c598a095305958266c715e0b530bd182e4c15360a0b058d8cf02715f09530f69882f41b4a0cc3144d827341909272f872e835742d7a26cf0bb383184152e0b69043689a643e620be5057287b941646378f048d8346c16360de70bf98202c1416099b06958216c2d960a9b17678d73c2e8a08c5050b8205c1c32086306fc8cd34120a0b929ae7cdb3c1af217e719368ebc42e660aed1d8c4bb3e112a3f7a9b67c946c564926cf871885da4799e172d04798cbf2799f2f4f05918346c10161fcb1fa789be47a9d20cf97968d0027e9f0c190bec4bd3e2dca35191ea78266c4df217f30be587f627a9f095d154087d6c3d0e0827055e823cc16460d1b0405839ac3fd62de91c2782314102e32fd070c8218c2f6a0bbc9c27c2a5c570a09550f7a833543d2d2f8f86a28e63a6f1f0c191e8649e3e1cba091b058d85fcc141616eb0bd58eef26b1f1f5b0bad8e39a731f08f3143b82a5c791e368f0b968cfda6d1f0e5d059182c6c141616cb054d8f622791f208f174882364491f0e5d1a8187df419fa308c9047c5cb44e1d3f0f8b4585fcc2dd633b89387c300416462699048d8346c654217f3040585d9c2dd61eab073585da4644e17e705bc8ffdc6802280f0f4b8c8343d8e359d04ad87d841ac22dc09407c27d468c60d4d0faa4ffde18021fa7144e87d6c3ec20d6115c44cfde18020e5d1a938379c16462699068d82c6c6542080b050585d9c4df20e6b0b6585da419b217e906de838643dea08170f4b834942f2208c512bb8d004174e1fa704ad87d6c1076175b05d887ec41c42255a92bbce0442fda0a5d0f638271c178e17c704ad82d6c19b616db04bd85dec1c760887051c82ec46ac61e94943bc7ad4566e) (ReplayFast.packedGroup 6 0x5e7184c485f44a6627671b13885f22ace317b10fd88264417225a7186008817413114a718bc6888fae4e3097b047d9f4c2c4e317ed1174509c63f3208d8be38c2a546802299f05d8531c6733a5d30ba38c34d4191954719e2d90082c8e353b1100e511c63dda0a5d0f638271c1b8e095b05ad87d6c1cb60e470fe385d1c3d0e42413a1055ec6168e4e20b3d8c2e44742147b186c1825d2f7634241179656ec61802098906b88243c876153b18fc398ec67b820a5ca1d8c7bb4135a0cd50fa689e2456c175b184d696d04a4421f5b2120966c63d0e4d50b4d8c5a34191a0ab50411546c62dd61ecb0fd59fac610020e5d19c48336411b209dd0ba082bf414e97ab18bc689bfab56317910fa15aac63fa20db905d887f9417222f0ca158c262414ba3e0d2db05b2c63dfa0822a658c262414ba2e490f6382f1c12b60cdb0b5d838ece16317b10fd887b4445e140b18bf682fb42f920e3304b2891c463622708b398c3634106a1674bd98c20043fb2094105ec52cc63f6217b12998c37446d5963318fc08cc041bb57d318f6c836e2ba637a3106a95b4c61802098906a985f843fc209c906e48235c13620dad041d838ec12b60cdb05d382f1c70d96e3184c48d1f47f7a563186f68f902cc631f770bc682ddaf463347d10368fef2d463084d0fc685cfae4631f6f0fc682f5ac4631ea51303508c61cba0bd72610829bc568a089b0b4d85fcc1c160bf30b7587b2c4cf223071d81540c6469a6031933c9834280630e5d05f98242c2fe60d0b066582fac19b208d9070c88372b7a309bb1f0685b6c18ce3400a9e8c246c163617f3050585bac2d9636591d815d74613120d530f5d8371c4482176d0fb682e7293a31fd111a25c74618021f750bba85b5470057ed18f868394415820d74a768c300412ba1f7518ed85dd28da32f85100e5eb4618621f80ad68c5d14118a09ef07378318cd9a21fe30bcc8c9142e096cd1872e9fd44798a60d1066582b2c2fe6080b0b75834ac13ba0e1906fc5834611b20b9916995fd464cf216a105f98ef4c2fe6092b06fc59d4613120d530bb6833b414ba1ec704e38256c16b60cd50fe387e1c5f0a17f4a6a8c7bb414ba1ec704e38256c16b60e470fe385d1ce84171519cb48371aa2a35221277088b6c3eb61e8704a387d1ce8417651842596c02aca339191a8c8d49c644d7a518fad85d6c6e756a518fd885ec4172209911d00589462f620b210fc05f1461a6a0d74ae28cc41c18016c5186e38e60298a3099b146e5d14688a2267928709758288a30a83382885b3c14be0bff31c85c14611e63f0f2a48883a4196208b105918246c163617f3050582fcc2d9608011e808a90ce72309410fe083202c7236191244882efc3f7e08f3054183514a9223f0f10749de84cc222507040f85d147ef636ceb0c8c25741aa6178305218250c10de08f30541835147e1e54911074822c4ef420951330887cbc1a3e0d790ba2831942f722039047d5524618960e4b0bf98342c1236179b138c52246ce220c4b072585fcc1a16091b0bcd82a0c1cba09531a9c89c62ce2320e92308826241aa608f30541835147e1e0cb10508998448222176d0fb6833b4143e179d0ba28271c1b8e0b5b0fad87e1c450216d50ffa504469dc27e11a91087d6cdc231e8704a387d1c104e7420b308cba44a3414611872e85d7411e60a8306a289e6412360b1b0f8d85fcc14160d0b05f987d2c2d96098b14838c81af0234de10bc18255c3fee16cf052f830fc16fe0bff0fdf823cc4f325221048d87c6c6db617f3068594384edc20c4b04c58380c41d208b105a88351469714de1a4709138441d274e124f0517863eb679e186e387e9c6802320ca4f0c7a241162344105a883524d54238411e4e8b0a29dc31fa726705db86fe4252211a0082e9c3f4e095b0fad82a1c104e4020a970c35d4150e1e8704ad87d6c174e4ce19a0096d02e9c3267904858c9e4744144e18b458fcc42fe616eb1e4e5238614967f611e105438611e627992fb08246afec334711e4e57d862fe60bf3133c53d861cb6175b04ad87d6c3d8e1ebb132056d8654820c5cb5b0c311c148e095b05ad87b1c2f4e320cbeb0c99e4bac30bf306058242c2fe60a0b06858246c17360beb1a8c9d98292c30bb9060a821e2a2c3095d04138269c7e063c5b0b8988d641ca57661912c82c8aacc3098906a985db43eda1f970f7b85d3c1bbe177f057f93c0284c30c0104c482e042f0209710b648203c121e0cc532805e18613360d9b05cd85fcc10160a0b05a58332c11960c0b04f588964f60177a1aed08d46413360b9b0bcd85fcc14160d0b0b458302c1c960cb13350822c2bb433f0f0658822c48b4222591a938ae9a8b4309eb05f58282c1a160a4b048599a82a3433ab91b4d5868613360b9b0bf98282c19960c0b04f588964783566a1840087a241622091115dc5aa8610021e8904f582fac14160d0b05258242c1a92384106405d28610025721072e5928612ba0d5305b18258c713168a18f438ab6a91431eed066a829743eea40a19a0c8371afe4322db2da0948843eb61e87201055c861b2a0b950bca8380411ba53c0b590c25742d4e1ea704ad82d6c1c8e1fc70ba383934157a0b6305ea85d32ca430e5b0bad82b6c4f06095b0fad85b6c2d4e1fa705138ff1afc430e332b108bd4c15794e218f76833542e99562186a985bcc19e60e32bd10c7d6c7e055a21852e8e28414194a21872687bb43e9952218bad8e0a43eb61ebb0fd38ddec56c14c218ba285a22e8436421201055086118a1688b210c25743dda0cd506ba8ae141a6a0abd072687ef42e9940218600825743eea1775056a85b547b760abcb3e0c26246db6175b1c1487d6c113a0c9d23c054f0612a678c1296082f9415ca20e906258392c2fe60d0b06d5829ac12361f9b0bcd9cb04818236db066f8396c2eb6544104ad87d6c145e1ec70fd3835e43d5e7841054189282e5833db90faf54b06898240c10faf933042d0631491edc533066a32099b0bf9836ac7b7144c1a9a08337af1830a8304799bd04f682)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53599c7382c24667d43598f3c9656416f2177906d7834bc11e60d4529b88c814d3915959bb2c96962d2b3286d06a95256613120ba706338256c2db61ec704dd83174ac620a5cbb2cd1964acb334011ac787e9a8cb338e706d697202b4b32f2d1a00836b46d9d725984c4828ec3d76252ca12cd5c6412a57c5986cb836fc2f1a23bea62cc239c2dee4a71047b5916615ea0d45302c5e1663eb66c50ac2ccad6c13b9685986008348444a17059a70494884da116059adcc85b8411ce16e7068b87c5c172e0e570bab980628f330a953ab48d002b7330c0104c491a64ee32087104b885b243d920c770b7b8203c121e08f306d6879e4a6e22df93cf087d6c11760889046285d14176e1fb711a693a664cda74f139d455a66111245e1045d51a66180209890bf087f8413920dc9067382c5c2f2e0d57046b9f1c4a1320c7905bc85de43fce0be73e14960a46a32537134e4542661762083b071d8256c19b60ba705e392fa2ee331e79298c55c6617e6090b0bf98342c11360beb04298b2746311531984c48354cf032176d0fb6833b42e9e0ddf0bbf8374c2fa66c19042e87b1c138e095b05ad8396c188e1f270fc385c9cac3238e72c745586612ba0c2305bc85de4a4321ff50606829f43e85521986008308c132216b134d887e02d8330a952a0c963a4c8315419a20c990661b5a179ca20cd35243d8d7819b9f482b141b1e1f1f062f8357cc0334fe91c73836b4a4415fe9854a9e7a468014fe9bdf49dfa6152a0d150b8a836b4df917be9bf649d5a468024be986d68c832e7d3412905b983854162a0895054a82bcc3de656e905509fba410ee5770bcf4c2624174e0c6712548256c2db6083b04dd9c2c2fdd3756919009cdc42fee0a0f1a0055ba61aa679292a7485adc10ee1e770bfb8283c1c660ba70fd39f3a612b61f5b041d85d6c71ce4b30aa74da5a4f0d24b6929b8903a2b1d31ec705e38256c19b60e5b071d914a281d30dad1c8087d6c147617b10fd887f442f2216af34e4830bab6d3099135b4c834c3f614b6984ae98da4117a6d68b1b4c2574ead234010b9e9b5a696622465051d5d5a6174e0c6704ad85b6c107609bb3b845a5a61802098904ae8354c10aa0c55052a8327c147e0b3f0fee838cc174e17a706338256c16b616db0bc382c9c148e09bb2a3485fb41b3a17c90be883232a8d30c230ffa96ac42fe97869a9b8972a413120d5329d48e39c3d9e17cf071982e9c18ce095b0b6d836ec13760dad0f768f484193a4f090be45cea6c5920852a9d4c25741aa60e5b06ad85d6c12b60b5b0fad85e1c168e1ec7052387aec3f4e4aa907198310c14860e433754836b48d516ea984c485fb41b3a17c90be885a328d5309890bce83034193a22f0a554c25741aa616a304d1836b43dda08ccae54c26241aa61fc505c78397c2ebe38e7072d8356c11b60adb04ad82d6c19b616db05a387b1c19f60d470513836b43dda179d058e83934fa5216af2d789d3c410a60da304665f4a612ba1fd106dc85ee410060abd05ea87d328a536b7106005e4a6169e0b9f04ef8c8043f4e1f5b0bad8fa5a82537a2905a782e7c13be0d7f047f836b4a4426c2936845e8a6f3920dad3914821dcf8517229860082574a85274293e14cb7e4b85308f329b85b0a61a2a171537e45d0a62d6e56c8aa14c315414aa0a3f059f97722b053099b05cd85fcc14160ccb06d5827acfd6232b0afe4d3d8413116fc984c494884b7a238311c7382e44420e17c8ade4c236419b223c106cc915c2a79330211b188f58287931fb11a54932c2bb9367b104c496f44d6c217c90be883274191979c9847994dc4d99169c9ad789d3c43f260853348483972839317d505665fb263d8e0bc704ad8336c1c765670ab64c20043d120c710538859c43ce217f7050794b262f12217ab164ca31c10c617a31bb68288ad9935549043b82e3c193e0dad0f76829743d8e0dc705e385f1c12b61f5b066d85b6c1cb608bb071d8221c71ce43491f4f87ec4118a17450bc8825bc1bde5689061750d262e2a1688bea4cfa7cea920d0726a4ccc0471cd75499c8a8fa7aaa93095d06a99b124167a173d06218390c1b5a51498f76829743d8e09c706e382f1c12b60b5b0fad8336c1cb61f87071d8e39c2fea0c0d1c3285f54172217152d3885ec2d8930c0104ae836b43dda0a5d0f638271c1b8e0bc704ad82d6c3eb60cdb072d85aec11f61ffb072382eec17f61f870ba385c9c11760e3b3d8495c243dd209e906f482fa42d6e17cf3344830541a2a171505bc85de43e1e0b0f2d789d3c43f2608530f718368c130a0c050b478323cad13234d12b359a2612a6770920449aac43e1e5af13a788214c1b466089058e9222417220e29139082814568e0b0f0647836cc72323188a444c26242f921ef10444582261c9a08cca044c2054122a0e09138493c2617220e28bb84cc124131157099c738e1942e2a3facbd84c300412ba0855052a839543fba17f50ffa85d342f223630b684ce39c9a1309891a3e92cc47f7a17ed041d83274752169098bf18378c13ba3ccd29f885fcc10322388af04cf07c2f1a1e96a704c2624ebe24b311fd68bcb410760c3b071d8256c16b60cdb0b5d825ec190e0c470fe38259c3db60bbb0bbd8381c3e0e5e7133b88262412ba0d5304ce82fb42fda6171071985f2413b20b651384891c4628a0d09055e8264491e21e94a9f8c20042dd60beb0bf98342c1996090b16585d7c6131238e704848396c2eb6095b0fad820ec1b761ec70f5d87e9c9de217d105589d9c29de3098906a982ec4172217c91c2e89ba2b5e33d27050582c6c173626f104298226c2d3617f3070585bac7cb174f184008226c2d3650f10bf98382ca3620c80a478ceac449d20aa4a878c39741136169b0bf98382c2dd61ecb213882772aee30b9f39b859dc610ba0c9d0be482e44c4e16b718bd88d4343f61737196fc94dc617e6090b0bf98342c1236089b05f587e4c10a63e4d1ff8515c610020e5d040c830645d01497185bc888342e1d51718b928b0cac2e3098906a9826748161) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe0b068582fcc3d967650bb72c35045e3d56e586258292c2fe60a0b06659ab9613d675a4a572c83a4f10172e5af8087a1aa5cb1e8906a48384470820b3105c685b4299cb178b04258fb342fe60d0b0f4d8214c659a3ccca472c9a64f10170e58bb18358c4b8d60e585c6833447e6208b0afb2c300412ba0855062a835d411bd67658fba9aa942ee97b658600825741c624fc53a32827a41bd216b706c782d3c2d9e0bcf0627835143cf20ce12132945943e1e2de9040a97192a2cb080116f485d14118a168f0647823cca6e263790f5287a64669a08d9052087fa4190209c116d288de284cb171527125f196757a5d00ae32c7f441b722d450bd85d1963d1250650624829243cee0bf70607835143cf256c8a832c300412ba69252dd28215418aa4fa5846f833841aea3c1904c385c5450315ba5a19287e142e2a5ca536928aa04733a1f5b0bad87a1c8d4a55a4bad2ccc1c1cb955a58600826241aa6347d1fde83274113a0e330ff685f242d76095b0bed820ec3f6217b1162e9fb42cd4b1745040f51a96180243c93a92932c2d54b0c0104ae82cd446b552a5846c83364173217991de957296153e0abf0f9f823cc98e20aa10f3c82004a6e21745046287fbc82f2176eb052c302c6e424258bf92c2c4cca415f2584f58b962de4b091b058d85fcc141616eb0b658b962f64b080104e085f041a194b259a938f99ae64b08010720831041be94325999f9bc0471ce2464b692cccfc84814d25bd288eceaea4b17ed05fa826444462625106ba564967e1a1ed2b492c397412a61f230451834fc3d7e7625301282a849c4b5f011c805d8963f0a17150f3c9f0941542399d0ba2893e418de359d34ac588961152092d0bf85f096100208f306c98226c2d3617f3070582fcc3d9608c50ba287bbcaf0a0b1ea812ca3ec2eb560258f3c9b8042ef229d920e2822ba9f8b0e5d04a987ffc3d6a73450b9187c8c11461f5305ab87d5c181e0e0f05e782d7c1a7e0cff0bff87d742ea609ff0bb498b1418f2177914ec822bcb58a41c58400823cc1a8a0d93044d85a6c2fe60e0b05f987b2c7f315ac596fc82fcc2fe6089b04798364ac58b0d450f3c9b314b98b089534225b31611e60853044d82a6c2d3617f305058382c17e60c1b058d87b2c3f560dad25208b7e4f68a1745382c831fc49f2178d20205ed1610020d8d192199cc419017345872e8254c3ffe44850bc187e0c10860ad30b698295c12ae0bf70ffb85b3c14be0c3f05bf82ffc16ba175d0b7f85da43cf2638510ec9891415425a453d22c225474495a4596fc82fcc2fe6091b21428388ac48b0d4504798bea412360b1b0bf98282c17e616cb0bd59fe14808a68459a0087e9c3eb6175b1c738e192808b678531425fe16100208c50ba282bbc123e5785af3c83362cf0b38e7046c9ce142f1a1fbf27048ccfae70b080115138a6a2c70b173904798bea412360d1b058d85fcc10160a0b05f987f2c2d9617ab054d8b7e4b90a172f0bbc8351410a60da3195883364648617e9050c85e3415de1fbf0462834942f223a60b142c83f4850b178d382c87efab90b7485195887d945db17485840c9ecc419ca0cd8a242c7ffcf1b21eff06ff8215c18ae09f706fb8233c2f3e1f9f0bef859fc3cfe1e792bfc82de42ef217af05979b414ca097305872e83664133209dd22b88a3242dd56d0584f28d46417363c7d2c14594161a8a7904a282c5eb4c009790584a99b0145bf20bf306058242c498217f305058342c176a0ccb0be585fac12360b9b05f58a81418322b5b05118cd343d861f390f6982ccc17b16c05872e8e464a6e25af13a788214c3f2668b9046c8336447820cfd22b85801656f61f63180185a2417aa1f1310fd5dfe610fa21faabfcdf1e411e6657906b49bbe43fca1fff2efc833bc128a43f9a9b89f7e65bf25378aefcc7ffc2e4a0d25059282cbce3f20e1f0522943e4a6e22df912b35c7e6aaf21fff3d5885efc1312667906a95bbe63ffe6e7906a294dc45bf24b31041d830ec1476095b05ad87d6c2d760bbb045d94de419de67790fff8387ca1f23d011e8385fa4e9e2270706d18214aa1f30ccb0f6585fcc1c16169b042987e4c3fc60be31e6659de6131273791b568a1942de23d230be45cde613e21708a9bcd3a64c6f31ecb1c668382c2f463d84b6bcc374419414d798be182ff43f71557986a29cdc2caf308010fff87e14a6e208c50ba2833bc1c3e2df920bcc8d347a025e79aa8082362dcf31fff0bdf9eac42f1a29feb33cd2cc4ead2083b07198256c2d7617bb0be485f442de27638be3cc7ffc15427ab10bdf958e42f5e0d453b9c87ffcb052351906b48e39c1cb6095b06fd8341ce5725bb9046285d1419de0e1f11a687a6411b15bb9b0dc87a52d77317910f928f982e773098904ae8354c4f060a5306298377415660e331d2885a742f920b910f92828a417623631058683032c3731fff29b896bc4e9e208530fc998b24d1720cef172c833641a4a53f1040c82cbae5731fff058a82254a6e25af13a788214c3f260da33164833bcd1720cd90bf483812d1730e5d04a98332c2d9617f3050585bac16363e4d10d682772ee731fe5040a828541c2a58291a8c9b4e471ce0e5b0bad8256c3eb60dbb1e918f982da73098904a987ffc172238e70bad87d6c3d7617c905328ff0c1c3e09330f4c87b4c11b21ec31fb885b2aec73169d0f54558e61a8a1fd106b4826241cba095d04a98354c71ce0e5b06ad85d6c15b6095b05ad87d6c2db6083b067d87aec1af61fa7051382ec42f220b910f6c85f24510e0965046185f0c3f860db9055e838cc2d3216bd049982364199617f30b758206c133609dd0f69830d44f7955d9ab1087a52cbb3098906a9958843d2a1f25045285f241c66169d0fe187aa41ae61fb910d285a1456b956d984c48396c1ab6175b04ad82d6c3eb6083b0683833ec3d761eb106c885f2412ca318d0f4a87f0c187217b8bc6cc5da4c8b24c593e2c9782494e20adf053f87ddc1c9e099f043f82efc3d3e099721ac85c54112a53591796836b4ba61) (ReplayFast.packedGroup 6 0x7bcd847999332b79b0c4b05258392c2fe60a0b06858246c13d6179b19cc5b7363cea4e950b3a5d73611e66accaae6c20043d120b8927f282a7c15ea25273a4698a342fe60bf3378a942342d9609cb05058342c3d16086b0658835043ce96acda4669c144c99a0a9f1b6d903042eb6371b0fad93a349bca0d790557593361cba25271e628fcdce9e2584ca466c5d14118a484ca866c397412a61f83056985b4c17ee1f3735868388c157e091b0f8d903042fe60d0b0fdf82fcc1896098b25725f5361cba0953271287e142e8a08c5392687e0c15a616d305fb82d743e6e091f07118246c1a360b1b0f8d85fcc10160a0b068582fcc1896174b0b658262c7065724da12682f5c11e632a2a126c23cc10021e893cc69213418e20a710b38879c4189252c8ac26c277487ca1f92a426c7a2412a6670d0b6287b14138a0b8904f7839bcb5a2658d133c85a8417420bf3060585fcc14160d8b0495832ac11360a4b05b885f943f261fe31499596368062458d974898342f31b0cf7060f823bc4546089b0b4d85fcc1c160bf30f65980c2dd1b3cc5133c53a361646091b188494f42cd1b0cab055585fcc14160bf30b7585b2c4cf22e58b146c7c2c2d160ccb06d5832c464860a90ba46c94e4a11a0bf30bf98332c1b560cd90b3a8306497c9508d84009bc54190216cb04e58282c1a161e8b043589d12ce1b08f33e0a9c142f61b78113a2856c3640467414b586c397412a61f8305fb87cdc1c46091b058d87c6c738a17f305058342c2f420c4b0bd58262c74fa1e74b886ca2c418c2549110748e87c7e1e77a13c308d462ec1b08f31f1e55836de021f5b0bad82f6c11760a7b0f7d85fec3d0e09470fa38209c124e1e7937ba87f5c19ae0a370f6b834dc3e6e41f5071b8c16c856209c705ad85c9cb3ea0aa106a2917d417ae08c5060087bb4111209210fc08dd7483921f410460833041c9a0ae32d1082fc46c620d251200517d611e660a529bc567d6984254210beb82f5c108a08f321fc507d63d6a36db047983514a6e25f7504c69fdd417ae6379269285d142fae1f090bb8825341002359b04098226c2d3617f30705826ac2dd63f5d0b859d6942f820e61049a828642f32334cbfbac23149a495f75ba10824dadeeb0b8d0fc6821348aea5b750b5b82d3c92e95b75beba98dd492ea09df29bacdb6c3e7d63758f3b8db6c16ed7d75afb283514aaea1f3f3a10836faaaeb497505fb95b228aeb0d8f0f8f82a7ced6a1e9ea4bad99d415425f65273a85b3c1a8a5674af3ac7e94123a1728a73ac3514dd6a5675ae14899e2cceb65b505f28239415ca1ee510748d28c18960a4b0bf98282c1996091b04f58bea41cba0cd9046c8214c3f2609bd067e82772e0eb0c0104ae8354ca76a0c55052a82dbc135e6b61215887b1c12b60ba728b8838cc113a1fc3044654ed652761fef2de890ac4984209c705ad82eec2e4e76d4b2dadb4d43f0a0915066285d14118a72b52f5a85b3c191e43350b4757ad6ad6a6eb58fdf82afced6b36db3a1055ad6a66a08f32de890ac4138e0b5b05dd9d2d2e56b0c0104ae8308c10aa0c550fee838f48f6208deba5ad12d42ede36db2118512d6916a36db386a974d43fdd48b58600826243e125b350be485fb41c521f910fc0837c41c9a7b352018974d2f66b43b10ff756cd618020af10f78959543f015335b35287dbc866b08f329b8974d6a1f260d0b69ac300412ba0c233dea8215418aa0a55065e830fc2d021fdd071e8237c15be097535b096f44856209c706c182d6c177670352d1ac2624111242350be4832743e520c8ca11ac254c3f9217ed32ea838bc15322a190499945c416de61a11a8c94f543da5703584c4831141c8a17ef05b7822242de217c90bf69975415325171150c5ef56ddaa16cf06278393c1a8a45d4a9eac7a24104a1fe9066c8d6e42d960d49050587e946d4965d584289c5528bab08f329b882224a3aa168f05f88eca2a3ab50f930689c954191e219f05875bb5689aa4d25055f5db5618020989316a87d0419826555044494f242de232412d1058b56eaaa0c00a16ac266c173617f305058332c18166ae4aa6ac20943fd20bd8a26ad435418160a0b05cd8d464e1ab0d4529b854356ccaa36db0b9f8f834856208f306a28271c16b60bbb30aa824bcdaaa0af90ff7943e4c1a20cd90bb785fa41a4a0804b6aac3004caaa75558fc0827c4111165558600826243e8208890b7885f24e2ab17ed0f92838a2c2ab72550ff7830041112092105f882b84acab0e4d1bae599566d9e525506a2823cce4aa4c2127ca5c956a1f22566a92ac351411e65c5526109de52b8ab4c2104a997e545c0e50f9046c9d6942f3216eb0f7591e542fe6080b05a98246c143636b8afcacd2143d324f95a69287fbaef2b5af11703943e47a0d4795872e827742dd609eb0bf98282c12360b9b1a8c8288c1a8a376cb6cac397412a61f2304518328c11a60cd3060782f3c1a7e0cb704bc83514dd2a17932fb08226add2b5615264a53a5610020cb13b72822c2cd2b0801054587a2c14960e1b058d822c46d820e2311818370c1902211b297253256dc2a5095378087e34109a1f5b063f87afc117640c10b4454256e62a0be5047282b9469461792b78ac200419b208d92d8a87a2c141617ab1d1356c5610020cb139c8822c2e62b7d150f658382c2d361792be8ac200419b208d9388a832043f820c210510822c42d1617f30bb587f32e22b080104a0832c43d160a0b054d85e4adc2b0bf30bf98226c2f2556158ba282314163e1eef0bc98226c2d3617f3070582fcc3d9660d0be0ad4dc44cf15c15bf9088b6c78b54c159f4d82002e82b3ab92c0a85fcc2d1626253c4056056189648e4b40adfc947905481590748312c1c9617f306858246c2f3624dcb7f2d31441a454fe5854f8fffc3d3d57e58f448254c3d8a2d78bdf2c256c168d5be584138269c4e754be5872e827745cbe0afd1b1050f961cba0b7d067e8be6c1a454de58b838371c56c20c5d04c48354ca902329104b98b652e3cb089b0b4d87a6c2fe6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40312b729177441d20be318915500eb8da4c71071b5100e964a0b22bc01c3974199616cb0bf98282c2dd60b1b17d482772fffb1eb52dfe57ff675726ffd933c95cb29ffb0cd923be82362affb2a810fad85d6c89797bfd8fad9a282b7fb1e7935fec254c8dfa0ad30b6982fdc5f52091b058d87c6c2fe60a0b068582fcc189616cb04c5927f2d3fb26792572527f6edfa1f37133c883a476060cd92d8a87e3482221fbebb7ed9bf4a57a6cbcb37ed7fa488e146fdac5e983f4196e2ff3054d8282c1ad60b1b327e82c8af9fb2f2d15408d0043eb6333f0f4395692c9fb70fd347e8263488e20c7eb47ec7ffce57a0c4cb87ec2a54bfda3400b07ede914c6f940fd84ae87dd4570a577d055e9ddf61c9a447cabbec3004f0ba095ca3bec200472b60e5cadbec20045cb209c33d929cc941901637dbb5e82bd476761f5b0bad822ec3d0e09470fa38209c12ba6cbd31ae92564d2b20e4d0f638271c12b60b5b04bd8361c188e1fdb0bbd85c9cfeea4d252610833d417ae1715048a85f5c1026407d06eb9e1f43eea2b85055e911f63f7a0cccbc3ec300412ba1ed504ea82af43f020c31112e501f618020d53061185ce43d3209d92d5e9d6f4669a17e90ff48275c1c720a3917c282b0414a21ed506f685d0c116608ccbadec332c2d9617f3050585bac16362a04b4deccd3411b20c190ff4820644c7239d90bf98870456e14ebd8f7c87de2ed7b7abd28a8824dacd7b52210fad966c2f57b75b1365e56af61c32086312988cd32e57b0af5365e54af6152a20ceb15ec30041a6a7f8118d48ee22d97b333f37808d7ec3eb61715225ec7a1c733a55a4ac5ec38c4a67a0cf70fbf9fcf43f1a411106df5fcf6f48a4d250ba282314183e08ef3746900c49a4a174504628307c8b1a08eea99ec7a2412a61ff12fce822542e8a08c52a6e8253476761f5b0bad87a1c128e1f4704139d084f07a7add0f628271412be0b8904f7839bccb1a267905d085a8417e61ff3060585fcc10160a0b06c5824ac1956172b052582dc4afca7d2d14995e0f61cba09530fc68926ce4620c7f0f4f98684102645dd133c82fcc3fe6090b0bf98202c1a16089b0b958296c17d60b930bd18218c3da609dd06d285e6419860c8504e687eca8bbb4031306895b94199616cb0f65883a42fe60a0b070585bac1636169b05c985e8c10c633a705115eb76b8da2ff3058f8226c1536169b0bf98282c1c160bf3062587a2c3d962906aa6ec20043d120a710b388303c2f6e0db71d9d87d6c2eb61e8704a387d1c104e74210fbb87e347292081305c985e8c598a0b2b04cd88fec5701635d91269f17468020ba70bd387e9c10ce0c6704ad82d6c3eb60cdb0b6d82a1c168e0a4704a38209c170e09bb3b2e93b429cbb0cd523685d97618020989058e834d4c8423d2118d4833d41bda1f810646820c42f917c5d86008257476761f5b0f438209c9da24d513c2ec2c741a6a36033fc08c6a413fa1f8106908baa2ff3b0b8d2e3657e76744a4d24b7ced59b416e60e15058a82254152a340104f982bcc174e17a70fd38319c12b60b5b0fad85b6c2e760dbb05438389c100e0aa70bad826ecdfda651d04bc821343f1a3865060082574154272b52c4e827a417d216b706c782d3c2d9e0bcf049e8393c1a8a5371324e85a3c3d0a0bf1054982612c93b50f912b393db4161d589db1ba98274a13a36db0f5f54276a6ea409cb04ecdb6c157d409d9b6d85cfc153e0d4529b895c72ee3b401d0fc055c76180209890444824843f0208c10fa0934742fda17c90b78890043fde5d350bb75347613123d2107148f902ca3b4b6d248e85adc19ae5eed1796524763cf25e1d0f6b93f14189e7e1d86708b7a2bc3b3865390e96874cc3a0d373e0e598769f8a42410f9f90872b43b0cb727e2909043d7d721d8f9b93f1484820abea10ece39cf83b0c010feb8db6c1c6e305b06a294dc4fbf20bd7200e87e0411821f411200894247ed1401d86008248411115fed9796832dadfdb0e5d04a990fb43e4608a305e7834fc1b2663ed065b93f14beda1ebeb1f6c25e4729143ed840087a24edda0c710538859c43ce20c49052485adc3cee0bf70bc48c3ec15425eed04bc995b4c6e95eed866b93f1484820b76bb76d33b4169e09df04bf9cbb41a6e4fc53dd887cfae5db0979367687cfc70ca0aa106a29ef32d9db36db1c32533b612a66f6d0b6985b3c187e60ed0718825e4d61a0abf2876cdb6c2d1160ed8f9b93f14157e5f6da1208b7a2dedb1e793db653db613121eed1e9083274464617c8bdb6d45b4f2da536d25b6c28dc9f8a72b4a9b6db5b43dae4fc50627833847bd16d6d9c3282a846db6456d32b6c35145c3d456d9c73838daf2db0d8f0f8f87f5c9f8a7bb1054f545b6b8da0d8f0f8f8e194154236db054f83514c999566dbdb287fc4db2a560d3636944b42d6e0d8f05a785b3c3dae09792e36df584e0a16c6d86008257410aa0c55052a879dc3e3e09df061f828dc12f26dad056f9ad849dc21f5b0f439f6b4cf5a45ad046f59eb6ca5a2699108f8f31412a25bcd0546883a4118639bd36e65f6b61542247d2fb25b6b6453e572d046f82a84e5ca0d74a2d6c2b7ca5c259ad85509c142d35b6cad221692054100260e5045885d4411a262ad0bf98246c1a4628dd06cd85e6c10160d0b1d5c8322c1c96772cb156c200417e6088b06259dcb2d95b08010fb982f946a3239d330728266c1b36179b0bf98202c1a16168b06458392c1162175104689dcb6a5ca0c80ab96ceae4865a0be51a8c8266c2f3617f3068585a2c1c967880a196cf87ce8297d2d8bcc8284c2e096d2d8f72980b29a5b09e505f295734ca5b0be51a8c8266c173617f305058302ce059512d872e879e4fa9a0aa12866990b43fae0cd7069b91f341c6e542d04f28d4644a4e099b0bf98332c1b560cd91921879d42cea0dbd25f2550b61a8a3a1eb216c3514ff99442d8b458262c2fe60d0b0f8d9bf92e05b168b06d59b732c05b269918a49b732ff9b1e893be683124149256c8bbe6dd734f79a1f3f23e6cccfc6db5) (ReplayFast.packedGroup 6 0xa0f06e78357c127e08ff05ff904cc137e4e2105a385d1c12b60b5b072d87ceca1d9413386419504afc670a833719578ce7e320974b719c300413120d5324099174c14da1f6d0476833b43f2e0af706a785d3c1b3e1edf06ef82dfc2efe0cff057f823243f3a1ec704e38371c12b60b5b0fad8396c188e1fc70fed87e1c2e8e1e871bae87e04cba608bf04ae9574c1c6228b105d7830c444ba0abd05ea87fd42fea0d4306285574e8bc60b36b2e9cdb6ccea145d3860082624eea6098106c085f843fc2081106088272419ce1ee7058b8225c2f2e095706ab87d5c11ae52d30b4b83354682152d3a1699178c3ecd42d384ae8a2c43fce398135b08ad843d8e09c70fad8256c16b60827047d87e1c181a1ff5053e82af42f860a8d050192582eea75e530562821dc131e0b8f044f8327c173e0a5f072f82d7c2ebe55530b4f9d54c8bc60836baa9c22b488255553852e87b1c138e0dc704ad82d6c3eb60e5b072387f1c2e8e1e873b5a5794e1802095d394991a4ce8a6685304ca8215418aa1e770bc787c7c13be0c3f069f8237ca5c20ce122d6828dae8a7095d06a985a8c134609bf38f193882d0a77b93202997e4c2d9e0bcf35c95014e3fbe0e3f35c957e4edf3a579335c999e4c157d57938f5f99e4e81820d4520c95ee4e3ed2439304275ae4ee726252906275ce4eb4265d930faf90e4e818266bd15b05764edf3a55932cc99964c1c6d5593854f9964e81820d4504799aff2b3275e930fc29464cc3261f3ea8c9dfa4cc32740c120c9c23ccfff97e9385bb971b2bd274d2505bb87cfc56c21f5b2cd68e1928d27095d06a98310c1c8664710b5f5ca4e1802095d06a987ad4ba260d3d059e85cf42f060a4307218250c2fee0acf062f820fc1afe17ff27f18a2c410de39812fe487b1c138e095b05ad823ec188e0e470ba3839346eba1f8106189258411420a8cae89c20041cba66130fb4823a419d20ae90b7487a3c2f1e094f06678273c1b9e4e130456823cc1a8a2c0ca709c7e14a00208f317485984ec42608f33d09c22b477355a13a77097f8c3eb64cb10b8a8e402c4277c132c095084e2fe20888be09c5c8c141e0d5f047f82ffca82708ad3c099104e1a8a760cbc09de364156d581384569be72d0276be31a225204e3d120949052b82d5c783d40138f4a8c08c17755fe39c738bf4c14b94fe384ae8354c167a0c43072194524116d5be3b9f182adad7c70e3122f152f8e798a79e2b9f1c25741aa616a30f518373c127e17dd051e9fb8c137e0c8322f1c22b49f8979e396fc9100ab3c7095b0f638b97293c757b1053f5c78ec7621746a8f1c256c1cb63802a0f1c360c3ee97ee386119238c2e2a08950ba28331471021f5b0bad82cec11761e8704938360c3eea17750f848300413121f210fc082b043f620e3b066d82f1cc44a0c5ca471d0d8c152a5b630b44826242e7608bb04ad87d6c147617b10fd89a1643e5229e8adb1c2a242e7608bb04ad87d6c1cb67258a1b1c308c7ffa0c53333182a24627a173b045d832ec182a095b0fad8336c14760dc704c38349c18ba0d830bba89c243e1a255d04d85998e2d120c230b9d822ec1976095b0fad8336c14760dc704c38349c18ba0d83323185dd2a8c70d8338e85918e18020989045487c8453d21f0d04d85c18e3ffe0dff042b827dc1a8a41a2afd1c5cec12b60e5b2bd15de8e2d1257a38b9d832ec12b60cdb0fe38261c78b66764b9d1c25741cb60adb1e418256c2db60a8705138f16c3eea1775056a8300c157959a38b9d832ec12b60cdb0fe38261ca8e141a38fff8264cd98617af256191a8c197e08ad216151a8e18021fff399187e342f7e5f23066a9770c89460a890b9d832ec12b60cdb072d8261c779144a3860087ffc2ee23039305187e0413e20e1eb051c7a6410263245311857c8e1a6a5b2306f89ec8c1cb6095b05439a10af6477e43060056c8e15120cbb066a9d90ae6470c0104ae87ffc2e6e562316798c0e42d12173b065d8256c19b609db04c393b44ec460d3506ba821f413aa0abd0fc09c08c17fa6d78bb11c3354f8a156238600825741aa60c2324e19770c90460a890b9d832ec12b60cdb072d8361c188e1f2704c387e0419ea173506e898f0c151948238b449c08e1802095d06a98308c2e760cbb04ad8336c1cb60d87062387c9c130e1f81067a834842e6a5c5131e1c32342eea1e7336585770e12ba0c2304ea85a2443f60cbb066d8261c1a4e5ac30fba5270e12ba0c23066a85a2443f6173b065d8256c19b60e5b0fe38261c1a4e40212d61cae143f7a0d82a561c7ffc2e5a42c305d6832fa85871fff3a4193f142e6d6cc38fff82de41af21737042687e34197e17bf05d682574fa860a890b9d832ec12b60cdb072d8276c3f8e098738e894d0c1aea2b85069a82af43f7a21faa9a1c30042daa7ad11fd85f50e18023fd904ad8396c2d76167b04bd823ec188e0e470fe382e9c3db25643069a837c4fc871f810b4485b54197676439fa9835d2ac870989072683354948617c904549490a9487168917bd8c82aa487095d06a9828c42de20af11ad883564157a49610fe185a241c6608e310fd5a10e18020d3506f8835d42daa3432a021c35d4570a17350b868f5729f070c0104ae8be5c191a1ffd0b9a9aa941ab20abd0fc08be14e4e208991ccf5f60e11761f08aec1d5cb4757227c0a6c1cf7eccb0608ad054f5960e1cba0953314187c8c11461ebf3d229060c59ce2df8a0c1c20049c4a1745046282c7c3dde0b93044d85a6c2fe60e0b05f987b2caf0972838525883a4cd29628384569920a85076f2505915f20e71fa4031146382c8a9907426526385d20e18c2084d38285920e3e7e0abf3d229620e400e1715048a85d14118a1fef0bb79500c98e20e3730d09a8c485621ec704e38256c16b60ba707339b80c8606081322ee50c0e12a60d53133c82fcc181617f3050585f2c11360bcb0b6c95354125e1eed040982e4c1b4617a31d1896492dc0709530f4c87a94cd1a4203133c824c41a621ff31a808202c3da60c2b18805080e12a6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e7904ae8308ccfd616e70b5b826dc2d9e083d049e83354dfd6501b0b4a9006ceba1501b861193b8480371f5b0f438249c83c56feb867087b5c9ad609a92d7559faee7d66beb043887fdcfbd56beb85b49044297d74dab34955cfaec7d61ff736f558faedbd608713ef5dd7ac2ed25bb0b6f5c2da45bf54deb85b49ac2aebd76a6b056b557ae911665eb8b4a9d7443eb6175b37085a7ae3dda0cd50ffa85e1c3f0e084704ad82d6c3eb60e470fe385a1c3e8e64210fba5ebae12b61786ad75c300413127d6b04c0836042fc20c1105b497dac154270510fc68265ce1d6340119068271c16b61f8720755c3ae174e095b0bc3903ae3dda0cd50ffa57dae86d679e10fad87a1c128e1f4704139adacc84248a0b5b5cd004174e095b0bc393972c6d70b1d3a3850daedb560996beb5d71b43f1a0b6926b5d65ac15be79e132b5c7d6c8ad71e8704939cad2b2d7716b0727925aecf82488ab8b5c2574a4424ee10fad87a1c124e5a6b041e824f419aa7a6b069a8eca2f4d70c2323d8569ae6db6488ab535c3004131209710b648239c3d6e090f04d682da490d60889045d87d6cf75620e9131287e34d515486b8ba2823143f6e0bb73fce98684b8da1f8d047b9e62cf3c20aa10fad9f60af75708890b9d822ec12b61f5b05d38371c6802320d047b9b6ae3f1a5b0ca6d5c3254152a17152195596ae3ffe0995044b859dc12ee1f8f044f87b7c17be083f049f82da4dd5776ab1fcd9af2aed57732b0b969eaac112a582abd55decace556224d1b6d9f172e55740731d9d87d6c2eb608bb0f438251c3e8e08271b6d8300412ba495934ac903f43d8e09d5355287b5412b61f810bba82af41b0e0c470f7e833d4b8a21f08bd95c7e34cf826f01335e8337ae657692b054a85c54aa55432bb29585b9c3e2e4813042682a5caa57086d2692594ae8c960801072e87da4ae95692bb71587da42dce09b70fc79bd2cdf3a5e2b84368313adc57522b047387c5c9026084d0fc682a5c3d2e086d3cf099f04fc21522b840083974ed964ecb04ca82e543f2a097735e5821b4c056482b06b7560ae7ef67bcb1a00520aeaf9617453be582fbac05708c521408385415e63f7b2aa58db6aef97234d25e555f2e9a4a34013d229ef2e3f4e37091b6d5af2e490e3b9aa5e5c7a24568a0813044d82a6c2fe60a0b062585dac155620e905e687f341c3a0d290bb883524184a17e506828236415426441182087c229d974acb2e655db2e10020e5d0474833a415d216e90f5b96d2a95975371232585d14118a1fb7281882edab9970c0104c497d2c12e21eb737a585ddc10da08890b9d822ec12b61f5b05d38371c68026958afa5d3d2c8c956f4b84269d8329e970801072e95d2e11d20ce9057485ba4b697178f39a55ad2e4cf2708aa5a5c3514e6972c0d0ba282314a0020a8f11a68223ada97084d26a5c35145d225000aaa5c354c1cb6175b04ad87d6c1a0e1fa71a008de92a29748132f0482134c8b21766af25d392cacb27058a725c5e3419be4799382c5992e9f8a0cd6a325c36b4df397a4b87298ff4c12ba0c23055e8fab41705624b84c482e9c18ce095b0b6d87b1c13762328aa25c23ccd096584b25459212ab0975a8b05bb5a12eb5160abea425c3004b5160a9f06a29fe74e0a26a312de893b843eb608bb04a387d1c9d161fef216a9e62c2ede08890490919cc19824a2106008262411822401044482c945a05798ba9529b80c8bba0ccb0b6582f8c3fc617f305058306c163636b8a745c30041112092105f8919cc19824a20ad45c2134d3e56a8bbcf0823da95171fff05368365c2f2e16f705a782e7c2dbe09df0b3f835fc11fe730b378587cfab1170a833445c351491175bfd37ce5c22e10020e5d1e80823641832081918ad5bc2e15063a9d338582da4df39670b86a2823cc16d22dfb3ffe5ac2ea44236daa585dfff4df39730b8f5a82da4d4e60d3704bc82134da170dad34f95342e9af2095cba85c26243d76450ab285dd7449dc1450b86e39d7444c81590ba9059c42cfc160a7eb885c5e343f1a09bf3f7182adafc175be30426826fc13261689061185cec1976095b066d8396c130e0d272a315482e3cf25c0b2df19ec34e8155c0b85418eae4dffa5be2ba05df7cc137d540b86008257410aa0c5506ef828fc15be52e1046f5402e13120c69073485f22ffe7202334d657fce1312173b045d8256c3eb616bb0bdd859ec11f609670b8385f2412ca65d8b1f9dc434798a6d2cbef9c7ffc2e460bff06ff9d1ccf6660a7eb2f9c3184e0a145f38fff85bfc13fe7472b4f9dc7cc2d064812b8f9c354cfee60ac5043b8263c173e0a5f072f82d7c17a61fd304798320ce1e67cf30fc2823142e8a096f3e41837baf9e774f320798267c115a23beba79d93cc115a5ab2b279dd1cc133e1eed33d982c74e2a2179cb879c2a841a8a08ad3de6503cee2a23980bfb9d89ccf2e67a450b418801c9c2644b2b3b9c20041cba08e9067482ba43d1e094f0b6b8351492e1437385f99ca0afae7173b055d8256c2db61fc705d38369c5f8d45738f769684af2e70aa10b66925cad2e7394917f9525ce89660ccf04e7823cc190608ad27099eac4149e4073057987bccd7654673860098cc415c15a73a8128e39ad4e7168335f1529ce12ba0b63183583332c4e717830bfb82b3c18be0d7f0bff9becae8e75d8310cc85bac13d60beb0bf98282c1a16168b05258242cbf654073857a87bb4fc655fb393e092b92df670c8304569104caf6778d9045b59eced7661f6905c787e3c89656bb3840083974eb6655b30474833a4131e7a45064182a8472fd75b386419e84aab6741b33d2282b1410ee0b9f052f82d7c190608ad220996aca83670aa1355982b1410ee0b9f052f82d7c190608ad382896acef1b20836b559c30041aa60e3305d387e9c12b61f5b0b9d82d1c2eb6094707268dd74ee3944b386419604af167095d06a98310c1c86201d12328211ac1670e5b046d82b6c12b60cdb0b6d82a1c168e0d47051399082f667095d06a987cf4117a17230b518268c2eae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16db0b9d85d6c13766046b453d7c9c3ffe0c4507228387c19de38e7228257c9e1cb608db04ad8336c168e16a706a387ffc188a0e45070f833bc3ec60c533d2587c4cdb0d5d278fff9791c3f6a09b506da835a4984e0a95060a82de42ef217af059796f2419960acb0bf98202c2dd6081b0ff583974e0c668471c738396c15b6095b0b6d85a9c144e64c706299051c4f054c27a213958843f4e358f3cf45109eaa8e1fff34239351c1cb60d5b0bad8236c15b6095b05ad87d6c19b616db041d836ec140e0d070bc382d1c164e16a7053387eec3cf60cfb06b3835ec1a8e0a27259882584a18e17af33639891c7cc20b2f060e96f241c520ccb0ff285fcce77216eb040d9931acd8f09890fff85e4417220b2f0be496f24199617f30b758206cc98e0c5304b187d8c443a3fc2b263c7b8c478e7a4b0b5e88704f00673050b7e5431e12ba0d530fe89151c176265d90f4a82e443db273b91443836e42ffa0c7311e382af41ab20e330729821f49e0e081d1c585351e71ce20d336bd5551e2d767ce90f5d5151e13120d530ff2825941aca17c9071983074ca0d414786be8368cb0b15e4786b487ffc860e7c471c738396c2eb6095b0fad92f8c1b760b2f0bc89891e7cc26bb91e915f11e3ffe20d325f189494165d74478bc68eae4198a40470b4a95884d08f1fa70fad85d6c71ce3900b023ce39cc47540478fff85b34da0e45870622839141c3e0cef0fb19361c71ce0e5b046d8256c19b60b470b538351cf4966d878726929ca9b0f095d0b448adeceff27d72a2c3d0c1c3ffe29ff25f190a0c165e17af0fe89d21c71ce0961072d8356c2eb6095b05ad87d6c2e760d07069d87eec3cf60cfb06b387aec3f4e65d9063282594842574878600826244a3620d32b6c87ac43d221f811d3285f2472020af10fad82a243f4e5ff2a783c7c4c17e20c6525838e39c4a3626c31e618d01a960f0d5b13c182d6c100e20d8a183c7ffc2ef24be305975b41e3ffe0cbf0bc6917ccd0f5650784b1888ccf49579078f5a9841cdc0e49078fff85efcac76487ab083c2bd42d9a597b27039b81e16d24b0aa703c7ffc99f617150f8a82054122a6c7b0b9b931ec3ffe174504628387c19de0813357d820ec18760a3b04ad82d6c3eb6167b04bd823ec1b0e0c470fe385dec3d0e0cf533b29d7ec2f5e1ea50f4c9a7ecb57a0bf30ff9900c4eb7a17f3040585d641616172b050c930541cc175fb84ae87f449a164f83055e821f4808569fb8400830043ffe17390f4c82764b57a75bd0bac85fa43fd20a1905978320414721ec11c2b5abee3ffe2c5d1c0c82cbc2f5e42fb8f5287a64d37a5abd3ade533ee3ffe5d7b223d971ecd1f620d32c7dce994daf568fb8400830043ffe0c1505bc85de4e0c617af05978eae4164634592b288246c2fe65dc3063587e0411ea1ec10640831041c823462aebdde5ecef456d7b8600826242f621fb10be8837445dd1797b8b4a960eab2f70e5b06ad85d6c12b60b5b0fad820ec2e760d3b2b3d85a54eba2447aab3dd2c2c2d1217150fff85d14f8f617370bd885f441ba2427b8bf887c22f8f71f8d2e36571ee2e6e6c7b8fc697ff298f741bb35dd5d1ee3fd208251446820e288f71fff04d49b6acd0f70d690b9b521eef57616cd2add82574a01616bb0f5d8256c3eb60a8705a38251c19aa1f753bbe9e86ad7770cad38f293394a6e208530fc996c041bc617e3066585fcc799955bb8b4485cec1976095b066d8396c130e0c01066a9770c779141bb9bb8832b4189617f3044d8214c3f260de30bf18a132f57717150f8a879e4b1760e5b04ad820ec15061fff265d8231419dd4cbb8fff92cc42e6e1745070f8204cde7558bb8fff85d14118a0e1f067782a0c2d9a08133a9d9bcee1cba095330d0917744cf20bf3048585fcc1a16091b044d82fac172608630bd1827743da60cc305115d4ee3ffe17372f1d87d6c3d0e082720108257419aa7a1b0fde8a7ea82770c4b194d8292abc770a3b0f5d83004d4a20988ab1dd08ecac425a3b0f8a990eab47773a334509668c3eb61ebb311dd402c2d11423b85d387e9c12b61f5b054385d6c104e5470b21dc3314e74659a30b44560eed1421f5b0f5d9402ae077403b23ed8227ccfb5403b84c78353cd3b609f324ed9942c3e2a7bfcb3eddf76c8fb746db25ed87c5493b669daa5edd4f6cd3b573db85b493492a7b75661345087d6cca157ddb84c482f2416d245db04f983314f0b268a0a2edc23cc1506779aacedc23cceeb569db847996b6a93b7098906a9970542eda0a5d0f638371c12b61f5b072d87f1c3d0e5470a36dc2dcc13e65adb85419dd6ad5b7095d06a987ffc18860e430619828cc17ba0c3d0f7f9236c448216bb04ad85e1c403958db85c69ffcad1b71eed23495236e184678b3044a8331481b7750b2fe487d6c3d0e09272a315dd6e13120d5328ad85db43eda0ced0f7b85d3c1bbe795b0f638271c1b8e695b04ad82d6c3eb61fc70fc387a1c9cb9795b8bce85a541739695b8f638256c1cb636daa8addc96c132a09770fc785c7c113e16df0fef838fc9bd64c5b0bb4879e4186e0d4532d55c96eef361f690f5b8263c2f1e4deb32f59316ea4424ee13b7087d6c3d0e09470fa3825743dda0cd526a89e86c1aea3d210fde93884145a0e4cbbcdd2a2ca7360ac5048b831dc1b1e1f1f26f582da4d115539ba6cd87c5c1aee0c9f05b4835149ad54d9b86a29a66c16ae0e0f05e782d7cdbd655eab4cdc26241aa6621b0be287f141a2e0877053b82e3c14be0b690f3c9146c106e4b1b060087bb419aa471b2aa982254152a5dc3324d87dd41aea1735305987e02c9370c0105438261c12b60cdb072d823ec19761f810544834842e4209f10bb8836e41bde60a30b5751c6e163a0d350bce902841ae94b1b9b6d8396c11b6095b066d82d1c3d8e0d470f76833542f3a0b1d1e645146e19c2691b054a911c2d237711b044a911c2e2370c01066a9b86c1aea5b6928f18ff62dc370a870f438256c3eb60e5b051d914a2f437095d06118ae143eea0abd1f568360ac437) (ReplayFast.packedGroup 6 0xa3132ec53a3e3ffe668f394785efacd1f1fff2eab85cdc19c26a8fb22b83834f20d728f8fff9915c920e36db06708396c2eb608db056d85cdc12b61f5b066d85b6cb1b6173b05a387aec1a8e0a2728059d43abe1f1e8904c48257412a6645705a487f241a9209a504788d4043da60db32f3a87a743d260951059a85ff43d19750fb22b9c144cdee0cd5388783074e5ee0d351e645c43e1312095d0fff9915c2f924a0f069a82cd41c9a0abd3507833bcc342798b2bfb5a83e15c60ccca507d483c103a63f6a907c26241aa61fff322b833842e6e70512c6d8db6ccdee0e5b06ad85d6c12b60b5b0fad85cec148e1ebb0fd385f241c66169d33fb95fde7ad20e1eb3fbc26243ffe08890bb887ca43d1a60a30fe185ebac7ef09890fff9915c6db60ce1072d85d6c11b6173704ad87d6c19b670512c6d85cec168e1ebb06a385f24a01666f70fa6822243de20e4cb37bc7ffcc8ae174504628387cf8ce0ceeb97bc26243ffe64570ba48307492ee767736bb8387c8e6e4907216a839a43ffe64571b6d8338411c269b7072d8236c2e6e095b066d9c144b1b6798b06dd831ec1bf609fb067782be4164a0ae304628201446460a98b6bbc25a49dc21f5b04139e5dcc8ae7216bcbbc7ad4bc663c5b265b525de1802095d0fff839542fbe0969277087d6c3e8e1f4cbb3bd4edcf8ee473704b493b843eb608bb04a387d1c2e8a088905f892882f8ef1eb5223b825a4996e4ee104f987d14f4414477b22b9fedc920d58779b6d948dc2eb60e15058a82a543eb66ea6bfdbc39a46db61745072d8236c12b60cdb0b9d82d1c1a8e0889190582fc41c9953b78f7196cdce96e1eb5265b9915c920e0e6922db9f2dcd36d45b7a8db82e4c1b4669b79b6d8396cf7ca0acca8dbc7ffc1136169b0bf98382c17e616eb0f658b9649ffa708b0bd7833bc165e0c65059282d141af2401311915f2de1aa61f330439918da996f645734cd5d2de8e6e0969277087d6c128e1f4704139288412ba0d5304498324c157a2cc90471838ccb06e3d21071687d328e6f1fff2bcb832fab66f1f450f8985c4c1a266b2132508cf24aa6e224104f993b843eb63186aa9bdd8dcf26e095b389b5e4de12ba0d530fe382e9cfc417137854382d1c12ea174d1e2d83934184e0cdb06a35d8de3ffe645720d3832fa8c6f0d530611837cc1c662d2905b35c8de132673d6a91bc354c6db62d7b072d85d6c7906095b0fad8344c2d4e1fa717a9838cab06f0ba72cf19892a906f0a4b1a388d562a06f1e990f5285c1416b24ebd0bf25bf5e12ba70e506a95df5ec8ae42831a8c8266c173617f305058332cbe4973d7b62b82a849cae75d70b8f87c7caf2e2dfb054f5d75e100208f324eb822042f1e57973e408213a93af0e5d2d6b85b741a7e57970f5f9795c196e097906a282a0cd2e61f8d34ed831fab5af0e5d216b83374187e579716fd82afa85af6357262b95d5c81ae6f57386b87d7c19be52210f3c9235c71ce0c36a46bc2134fcad70d7abcb82a0cc8ae6366a06bc200416025797054b5bd5eeeae0a833dab5dd5e12f26d56ababc20043e02579705bb5ed5ec8ae7217061b87d7c2f1a1e793d2058d5e3d6a7c8132b593792baaf64572c2b5b55ec8ae1f8d3f2b95cb4793a16eb04f582fac2fe60a0b068585a2c1496090b25725f95ec8ae74a0af2bd09046e124de4a72bc7da42dce16b706c787e3c2d9e0bcf2bcb8313c3cf20a833e2b833843dad7c57b22b9115ab8af69db07275b15e72d24de4a62bc2654af2e08deaa2bc2bd4e075645784a792a2a88af6c7b2ced8393ab0af1f8d363d889642dd609eb05f585fcc14160d0b0b458292c121669fcabcbc7ad410020e5d0fff823cc190662970fb4823a419d20ae90b7482b9c3dce1eb70f478263c2f1e094f06a787d3c199e0acf04e78373c16d26e970b6b825e4da956e978718879e4cd2e172d25a559a5ea52e178d05279488471ce479933b993422a52f71a725a558a5e1cba09530fff92a2cf62e17230f918228c3ea60cd305ab87d5c181e0e0f05e7834fc19fe1f5d0ba9827fc16d26717065b8de6c9f89671784bc82134a74d7b1784a987ffc922e16d3052b8255c3fee16cf061f82dfc17fe16ff05b49e45c1c62279b27e25e45e3e6e097904269969a922f5a17330b9785c172e6be3310b82cdabc2f1fff390b8215cc42e45e30b9b5985e3ffe0d9f390b85e7ab42f1fff057b827dce42f636705b49085ac42f09793a415085eb02e1717053b82e3c193e175f06d69b79c106e09792d455605e3cf20c0104c492f9c9bce087104b88239c18ee080f0487836b4115a78d9262c82b5cde961f852b4c52f9e162e7de704569e364f5ce1f66bef3c21343ece6de784569e3629bcf47672e739e79c3cee1f1f28735e79ebdce0d8f062f9b42c109a178d0feb87a7c85ce78d8af73d439c2d6e17f725739ab9c19ae55a73d73c351418c22e1eb573d469cf1b14ae78426998c419ae664b2173c5cb4b98a4572ae73c5b9c3e2e0e5724099452cbc12084d0b96948842ece38e72e629320aa1cf6f6704569e3648c9665f3045b5bd9e109a0dad33b3822b4af656767b4099be728ecf175705078357ca826084d04569e04aa6cf08952c8558d9e16ee0a970b5f85ddc189e08df04df85a7c2d2e0a9f05b49e19c1c62097936339d99c2e2a4e670b968801c1542484aa733c351497d5766786a293b2c2e5a5c670ba282314fd2662830ff785dbc171a0aa13e33d0b54f3155c67a2338db3ad8cf089506a293b2c2e5a7a452233c2a84a8957867871b879e4ff4e0a9506a29192c2e5a5a732c415fe9ecf4e34010fd387d6c2eb638e7295e59e9eb74e464b0b9692902b74f1f85232585cb4567e4d82a9d3d469c1b26089b054d8af142fe60a0b0bd090dcaab4f172d2c255969e1cba0cdd056e82afc19066b0d38d3c5cb4e3e551a78b969a7cac34f6adb043f5069e3ffe66a73a4185cdadd4f1ebb0b8387e9ca01655d8b353c7ffc1c624fc50b969d11c2f7e0cc52e939729cac420d6934535729e174e1fa706338256c3eb6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73cf0541977bc995d7f7f84ae8354c3ffe4e7f0b9185a8c3d4609a3041985d5c11ae0a0f04878373c1abe093f05ff85f74147a0dff2f3f825e416d264572eab829fca2fe536706119036aa2ff09f330bfdd42c3eb61f472710579fe156e176939f1539fe3ffe727f05628245c162e0c770f4785c7cff7e179eb93fc39743ffe647f0b6e87b7416ae1f57070782d7cff7e09feb23fc39743ffe6fbf066e82b7414ae09570ffb8297c2dfe7fbf847982da4b1156fbf8479998fc3cf20c0104c487ffcfd7e1e810b7085f843fc20c1104e48339c3dce0897062b82da4d3d609972eab87d9c1b627c71041d838ec12b60cdb05d382f1cd2b17ebf8fff954fccd7e09f706fb87d3c87bd66bf860082624917e087104b885b243d6e09772e5f823dc132669daae5fdd2fc2ed25d57056b5d2fed17e08951a0082e9c12b6173b29e75a2fec87e1f08a45fd515cda7e0b693b9f8293cf9fa76df0fc682a0c9a95773fac37859dca67e72370fc295ff4edbe645705419baaaa67f6457054183514a57a76ab3b6f5b4fe10ee098f044f94b7aaa7f1fff04738345c10ae54570f4b82da4bc7e0a83240987e34a57a76deaf1fd38fc15064812a71fc7a5c3f1a57fd3b6f598fe3ffe0c79064a82a542e2a7c3f0b708239c1a2e35fb042b5f0fe13121fff381f85b241bee1689321fc5cec1176095b0fad82e9c1b8e6958b81fc7ffca3be73df0f738263c3e9e099306a282a0ccee65001262d85b2c149e0a0b0fc68f922e7bf1fff2eef8315c87bf1f9f05ef9ab7abbbf0c0104c49277c2fc20c11044b9a7ac132e5d57369887d9a93bf52df044f8d7eaa3bf08010fff85c043e020ce7043b9622c13ed76df8b6b830dc2ece0cd7065b87cdca5bd6adf86a2823cc15066a8ea96fc300413120d532aaf85db411920ac9045f9d57c855e1ec704e38371c178e095b05ad87d6c19b60e5b049d87f6c11760e3b26af82bd4baae0b370bb485a242e2a17450fd885ec458ba0e510560837448e36427aa6afd9f6c177d755fb4ad90abaaabf098906a99e1bc2f8a1fc50fa4833243fa6169f350f9297c133e67db22ed827ccd4be1f850622839141bde32fb04b75a97e198a7dcea52fc2bd43f1a08370bb48300419c2449f0fc285c54112a17450462837bc12de0a832dcf82a04f93e16af0f4c9ca7c10760a3b04ad87d6c1cb6093b0f439f60cc57a17f0adcfc30048b3e17b106e887e041cb60d5b04ad82d6c2e761ec7069d87c24575a17f0a2cfc300410760a3b04ad87d6c1cb6093b06c38311c3f8e1f27045d87a1c3f020cf50f8499d94c57a27c32e2897194f43d729f8fd88d6141422747b06175f27e703249d12e3285f0c10760d5904ad859ea893f631f054a85de4e13e5fa30b445c27e180216890b9d87cec1176095b05ad87d6c1cb61fdb051d8371c18ba0b1d2ee187e041ca20dd104d858c7e18027d4904f98e4043eb60a3b0fd885ec41ba23433060082574158216890b9d832ec12b60cdb072d87f1c130e67653d0d835d43f7a0d3510fd5e87e12ba0c2336585a87e11e6645704c982a0c1a8a0b69223782bd4baae73cf2a48820dc19c266ef0b8a822542e8a0def2ef785abc70321fd1041d828ec1c76095b0fad8336c1cb6167b047d8361c188e1fc70f4382f1c19ea0c5d3c3e9010abbdf0801214182c8c3d321ea5048d8346c163617f304058282c1b96082b063585bac3d560e6b0b659c3bc2eb20c413e3259bbec8ae6b6f0bbc82de4185e16af22018d1641646091b068d82c6c2fe6080b05058372c10560c6b0f55839ac2d9640ef3877d915c1c1a08f538b7503be10021e89322b8310419220c8106a48f02c17820ba52e8085d62d6df64572b3790a0c1646091b068d82c6c2fe6080b0505831ac3d560e6b0b658383411ea716f05089ada2e2df0801072e87bd41c820c8104a682f043eaa0dbd0bac559be2d5e0c011c0c87f44b8ca083b051d8256c3eb60e5b06c38311c11760cf5054498dac2e425dc30fc0511bed3b6099ebc37c23ccb0df0b69386b99f04b115706f8600825743ffe0855062a82954193e0ddf0bef85a043fba08df05b49915ca55e5d57056f9502ca4424ee1055087d6c11760a7b0bfd87a1c134e456b04ba827cc198a0e032de890ac4d6c209c705ad82eece06a5a3510748292c906e35b9209d8282c2fd27075060595b92a55f4fa5051b58abe6802333ea157c26241aa6176d0fb69e56a995f095d06a98290c1286086f24e8822dab15f0989051d87aec1362255d0be4582be1802095d0fff827a41bd209e704db82e3c2e9e08cf0f6785f3ce65e57972f155ccbea85e1f850b8a87c54112a0815048a83314131208f32bcb82a0c189e5c572eab87b5c118a174506708323c2d1e399d2e3287c3c3d326959040987b1c178e5abd04ad8336ceb7a16bb071d85d642f621fe90be882c3c7cba17c8aa17d00bc152a169504f995e5c189e1e792e2b9755cfc3a1ed6a017c264caf2e0c4f3de79715cbaae1ed70bb4833849c497bcf863c825e4e7ae17690f6b5cf3ec8ae5d60a9e7c30041312097106445f73e15420c0104c487ffcb19e17e10ff08304413921ee7044b8315c13e651cf867082da43ece5d5704cb9e784d6c21f5b04138fc0cb7ca095d06a99533c999e0abd073182b5418fa0e3304069ebac174d4ccf86a9829ccf19d54cf84ae82cd42ffa0a8cbc67c31cc2d1958cf86a987ffcbe9e09f30b79833cc3f3e7bcb071957d3efa9e774f04c799202ee9f674f044f9cf6ace9f64811b6d8338416d20e5b041b8256cbaae1ec71cc08267afa9f1fff322b87d3c3f3e0bdf2f278d46413360b9b0bf98282c19960c0b04f5961dc1c3e22593ad25793e3ffe645727478db6c19c258770701889641cb60d5b0bad82b6c790668150b9b8387c2dd61eeb04f5837ac12b60b5b0fad85b6c3dc617f304058282c1c160d070b5387eec3cf60cfb052385b1c154e0d670f5d87e9c144e0ccb0be5832ac1296172b052582f2c17360e2b07299402c41d26fd7281b833bc2f5e16d92a6a82cbc1af209892f8785f2412ca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xc140d0a0c264dfc81c14184c995d5dfc831fff75208265412ee089f0f6f82f7c107e093f4d2085da5b4821eb51fcd8ee6c2f1a0cdf3bf49792bb4839c410faf66907f3020c36f520d5e5da4821fff0bef828fdcb0208dee920f89042efecd80f120c7ffcc8aeac4106fb8203c2eee75eb4e20c21b5d8830ce13fbf6b1063ffe64575a2098d9c197db44184ae8354c3ffe16cd75c0834f418860a4307218250c14661eff043682da520820ce11b6daa604116d9041b0d3ae605d802ae815bc087cbc2e2a08150ba282314995e0d1f0b778204c85f5b78186008c0e441a65dc31c80963ec3f021f5b054a83744578658aef5c0e0e0412ba0d5306d6b3a04fefe16a304d1833846db6d981055b60e063ffe0dff0fcf82a0c175a7f7f055093a3b9b030aff5ac0822fbeb039e01045f6d606172e0af706cfb8603cb030995064b835dc167e9500fcc0d915ccb55b9818fc6ba403b3030e5b04ad9755c93c5a981872d8256cbaae1787100e821fba303086d33e09fdfbc3031fff0f7ba78043cfd818184f987eb4c2fdbe81900e9a36c71921786f740c2da484c1ae818bbcae0039d03706f296f63a063ffe9681065f6da061aaed280eb40f9a052d0308bf654079a06f1b28681059bb2a030d03097904269204cc8ae0c61269698fcb55035797054f72a06af2e0abf322b823cce42dd2818600826243ffe098106c085b842fc21fe104088304413920ce7058b8315c12ae1f57046bb1204af2e09ad0b4b712063cf2ed012bcb85a5cc8fe0aa16780827cd5e026a5f0fc283914188a0c17070b83384a2c21f670fad87e341b8e1fa719068265b5e031f1528e773c0611e60d456a809915cb5d620e906258292c827648371adc85fcc14160c170ff385fa419960c0b04f582364d69656e50b4c82f9c1c2e0d790692831941472316106dc7b406af2e16973fbf82a84c8ae70516a80c33843ecd950184d69c1bbca030b7704d69fdfc16d263750bad87d6c3f4e62aef480c2624c8ae08f3708087b24101e17770436bf003c20364574080822fce42d8101e500bb8042efe0aff4f00c21b4a5bdee0186d6a9005f4020b6973009755dd80278ff33ff79806c8ae0aa1067095cb4116dfa01b22b9e1bcfefe0aa1067095cb4156dca0184c49915c1b920d57046b821b49cfe0aa1067095cb43ecdfc01bfbf82a84ae5a0ce1056b7b00798025d57045b73006a5be7f7f04df7d0063ffe1eff06ff879fc9cfe0cbed200c7ffc3f3e0e5f0baf9b4fb7003098954008ba1416922168d400c300458ba083b061d8256c16b616bb062385decdc620e15058a8d5141a721f8106c8971444e1167ff981c9cf3c95fe0a9505bc85de410de1f2f322b82a0c1a8a48e11c8082c8c68b277d70fad8246c1a360b1b06e385fcc10160a0b052e831741b96082b0635825ac1cd616cb05768387481de35932dbe823d295ff0a8306a28e4043eb65cff267f821bab9ff0a3b0f5d89a9299ff72592ef787d6c1a3e08bb26105e3fe3f0a1715040a85d141a3e) (ReplayFast.packedGroup 4 0x1edf06ef82dfc19feadc10b41bd6035f8308016be082204199e09cf4ee075f061cba9bc10b6e82d7c1a7ebbc12bcb87afb77831eb5134ea3b033783080145e082c0414ae9dc0c5e0c3975fb820cdd052f830fc16d2579768c082afb0783168356e07f7061002edc10f80a77061506adc0f6e0c2a0de981adc18600826243ffeab4169a0b87042f0208710f648239c3d6e0df704078243c15aec9c12bcb85ddb93831eb55cc0823dc10da59db04f9bba03c3831fff5b608263c2f1e0d4f0fa782b3c1b9e57970427821b51d837f7f05b499f036d83095d06a987ffdd9820d3d059e8310c1c860c3305198395c2fee1eff045ba8b05ad0216bf0b968213416d269f2d160c7ad57302087f0436823cdee8209f35f407b3063ffeb4c1042b827dde9830d4575a06d30731820b97057b8377c15fed8c10b96b5a043d6acd80ec60d5e5ca5bd98c1f860821dc3cee0a0f2bcbb9403e1839b415ba095e5c12ba0d530479b3a051d021f3d0b518268c10660ab75cc0829fd0302f74186a2bf9036e830d170f8b85d5c902617670fc6821343d2e0a9726f59515b3683579749a07ad0611e6a140d5a0c300413121e8106e487b9d6d01d3418479b8d03268309ad474078d061aa683410619a750306839d4106a78377caf2ecd80cea0c35143ffee5416ca085e3c3e9e0acf2bcba7104109de5418fff87c5c10ae0e572bcba710481add941f4a0879dd4281e9418fffac5058282a14104d6827db6283a1410bfb95e5dd882))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf521c110821b4af2e0abf0541b5a034a43095d5a10ba4842e7ab9218bc1820fc2ffea120f490f24842e9ed820e490ec48512431f8f05e7ba0836243c12104bb87fdc1c1ea1218f3ca770382431fff6b1085bfc13fe0bdf0befba8842e6eb8210fffbd00419c20cbeeb10e28855442fa21049f830dc12f29020fd10fe0842e460bff055bba88612f29dc0d510c225d94430a836940628861802c22106c08225da50216834e2085a5b8443fc214110c24fdf041fc2184aebe0843e7a172305ff879e55b8216834e20826fb68431fff0b708239c2dce0857072b85d5df0431e7948106e0863cf283c0ec10c5dfc3cf2c820f410c79e42d9e60aee410c7ffc3f2e1ef70f3f82bfd2043afc105cb82bdc1a9e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe8a18fffbdc84158a0917058b831dc1b1e171f0f8f8367c2f3e0c5f06afaaa043d6a08f305418351410da0b6924b57dc874a42172d739085b9d1241e72186008262536421e8106e48225c1aaeca20cd90c7ffd0642097706fb87fdc1c1e086d0bbb85a0d5b8278d904bc82b5b06431fff5c90bb4842e46f82104ff7b4863ffef5210b7f82f7d4241) (ReplayFast.packedGroup 1 0x7ffda9421f690f7387adc3d1e1f4f05678373df041d4a18f4487ffdd142087106248339c2d6e09f70bfb8283df041))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 32 ||| neg 43 ||| pos 54 ||| neg 56 ||| neg 60 ||| pos 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| neg 43 ||| pos 54 ||| neg 56 ||| neg 60 ||| pos 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| neg 43 ||| pos 54 ||| neg 56 ||| neg 60 ||| pos 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106)) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b54 : f 54 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b74 : f 74 = false) (b76 : f 76 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 87, 108, 113, 121, 148, 153, 168, 193, 207, 208, 213] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| neg 43 ||| pos 54 ||| neg 56 ||| neg 60 ||| pos 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 65 ||| 2 ^ 87 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 148 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h148 : (2 ^ 148 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h65, h87, h108, h113, h121, h148, h153, h168, h193, h207, h208, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 148/2=74 by decide, show 148%2=0 by decide] at ek; simp [b74] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b54 b56 b60 b74 b76 b84 b96 b103 b104 b106


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
