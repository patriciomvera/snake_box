import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
        Bool.false_eq_true,ite_false] <;> omega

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
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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
  rw [hg]; split <;> simp

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  simpa only [List.countP_eq_length_filter] using
    (List.filter_sublist (l := badCols)).sublist.length_le.trans (by
      have := List.take_sublist (i + 1) badCols
      exact (this.filter _).length_le)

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

theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    rw [h2] at tk; contradiction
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
  · apply right; apply posOk; rw [ext_hole p w i hi]; simp [hw]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : !w.contains (badCols.getD 0 0) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by simp [prefCount, badCols, h0]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount; cases h : !w.contains (badCols.getD 0 0) <;> simp [badCols, h]
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 92919001325703) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 1155085) (leaf 42333143932933)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000834017446539126980612)) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 96217938911367)))) (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 117108525670533) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 48929945346069) (leaf 18143619768329)) (.fork (leaf 18143619751945) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959644179) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 51129505521691) (.fork (leaf 33537051025429) (leaf 51129237069845))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 35736342749209) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528088969221) (leaf 55528894275589)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479)))) (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 127005875298439)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 130303739125925)))) (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446953) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 29140480991253)))) (.fork (.fork (leaf 64324987412501) (leaf 64325524299797)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 1499191) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (leaf 30239992635415)) (.fork (leaf 65424633258007) (.fork (leaf 34638307581975) (leaf 65425170161703)))))) (.fork (.fork (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 106115288719529) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (leaf 4362575921))) (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55530236715013) (leaf 55530505150469)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175)))) (.fork (.fork (leaf 47834057990151) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 128107132035269) (leaf 128107132035209)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 59928551710733) (leaf 51132727140421))) (.fork (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 130306155323589) (leaf 114912724033677)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139035177109789777520525452) (leaf 52232238784527)))) (.fork (.fork (leaf 61028197556295) (leaf 61029271330891)) (.fork (leaf 61028197556239) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 140244250453817950360633488) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 121510330785989) (leaf 134705007206611)))) (.fork (.fork (leaf 134704470319301) (leaf 134705007206597)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (.fork (leaf 1761367) (leaf 52232775720983)) (.fork (leaf 48934106488855) (.fork (leaf 103367511432038939215052822) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 135804653068499) (leaf 122609976631447)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385)))) (.fork (.fork (leaf 103972048137830297584074776) (leaf 123709622509781)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 138003542139035) (leaf 138003676356763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))) (.fork (.fork (leaf 141302345474265) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7718330435) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 15504023779) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 108807751456828358694338600)))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004481728715) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 149311710749391465442033838)))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 70926084202605) (.fork (leaf 62129856946225) (leaf 62129856913457)))))) (.fork (.fork (.fork (.fork (leaf 62129722695761) (leaf 62129722695729)) (.fork (leaf 62129722499121) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 68727329300533) (leaf 112434676557187077582389332))) (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) (.fork (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213253971786519593014) (leaf 113038991888536552793096246)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (.fork (leaf 66528306077785) (leaf 66528305946681)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8523833459) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816755)))) (.fork (.fork (leaf 16846315739) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4227337) (leaf 4309257)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (leaf 4342045)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))))) (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4358447)))) (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (leaf 4260151))) (.fork (.fork (leaf 4276535) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4342095) (leaf 4260183)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4243813))) (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))))) (.fork (.fork (.fork (leaf 4358525) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4325759) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))))) (.fork (.fork (.fork (leaf 4505997) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473255) (leaf 4424105)) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (leaf 4440525))) (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461)))))) (.fork (.fork (.fork (.fork (leaf 4538845) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))) (.fork (.fork (leaf 4473317) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4506093) (leaf 4407791))) (.fork (.fork (leaf 4456943) (leaf 4489711)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))) (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 12080021515) (leaf 12214255627)))) (.fork (.fork (leaf 1531915) (leaf 548875)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (.fork (leaf 1794059) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1990667) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) (.fork (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))) (.fork (.fork (leaf 10200743955) (leaf 1204259)) (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 12080021523))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 548883)) (.fork (leaf 1597459) (leaf 1204291))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 14228283476) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 942099)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 116558433779736)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (leaf 1925155))) (.fork (.fork (leaf 1335403) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 112161729380396)))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 136350985551916) (leaf 100067235512366)))))) (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 112161863598126)) (.fork (leaf 116559910174766) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 12080537652)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (leaf 12214362166))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646))))) (.fork (.fork (.fork (leaf 12214689846) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1531971)))) (.fork (.fork (leaf 13422362683) (leaf 13690830907)) (.fork (leaf 14227767355) (.fork (leaf 14362001467) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (leaf 876603) (leaf 1532011)) (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (leaf 117661971955796)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14698594390)))))) (.fork (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 15034179680) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3b5c0ed2077007ff949450b2052a5479781e859cc8079964d20d7987a7c3ffca542875e28c5076587ff94a650f060f0f68dd01e15934835e51e2d0eee0773014750b72864c47ff23ffca4b0527e42e1018600c32061a061b01f480b7807f96912a13700a52052302931490c1f8eb98f02ce0323c3fec8b050ee40771293b22a98a4b4859a03f75205a93994895a38c1f920a3a8529029001498a3080ffe43f101f90a3448c1f0f8ea7c191afc86c04360a33980cec0cee068f834fc0d9c0da7069f01ee9967746aa934807fe930f0fff07db01fe1a4a4c9a41afb87fca8de0fc6875701de41ddc076c03b503abc0ee40ef6077301dc4a488d24328d30ee7a9208ed68553126924c3c1dc80a3a8ffe6916226dc09b8076c03bc83bb81ffe0eef43b503abc1dcc522e4553126900ee20ef6930f0ee7477b50b383b601de41dec076a07ff83bbd1d5e0eee076b81de81d5c051e42dcb48250b82078803e883edca41e0790449b9484193480ff7433881678141c3e079c5151a70fc5520b03f1346e50b394406154c49a49c5507712901a2a980ee449a4077349878200211d9a3be8817044f0227c0f040403040701e11a3aed1f403be216749121460e0a3c897e28f2233981afc1f0603c5219c40b38050628c1adcc51b7cb08506df81bda725c33d80d0651e042c85147821b306e8773147600fa8513f68ec87c728c5c19028d741dca8e0c3abc0ed40ed703bc88b051ddc076928e383ab8a390c9a4077ba3bd80ee20ee6a3050ef6a3470590a38b059ca37351c3455351a58773b4700f8dd46168dcc19000ee449a403bcd1bb82cc87ec83b551b982cc8f0e87ff946c50ec80f3e03ec01fd11fdc51a80fc30ed71160a3ab81dec0ee6289fb46a68c9467b83f054611160d3cfa8a04167410ef460e45828ef6a3450ee6a2810ee764d203b980ee2076c075701de41ddc5196028f2ff510a6143faa32087cc64d20e3347d343b9d93483bde1dcec9a403b603b9892740fa79ce1518764d20d7b43b443afd0b321d8a0b3945020b321dd61ded45fa0a3c8506028f2190287e41da80a3a8ffe47ff94540a2d089b604db813700a4c077a03b803bbd1d5e0ed703b903ab80ed2077103bc1459ca1223b5a0ee145960a3c8937a2c50fff0777a3abe8a3c14790a0a4b43480521d391d3c8e9f43a8a1b700dbc0dbf06e301bc00e020dff06df01ce41bdefeea1d5e0771028f28b050ce2050628a1226d881ec0ed703b903ab80ed2077aa2814e4367241064877701dc40a3a8ee76896227dc7d84051d5005a14790c8006712899224de86ad44000a3c8506272ea14790a6539a2a252897e2891ce60a8910147912fc5123076b2141686b543fe84bc14790a620a66080521d391d3c8e9f43a821d450db806de06df81b841b8c06f00380837fc1b7c073906f79442112fc39df1b988e5bca1f742ce73be3731245082639131ec78e20000f1784bf142cd09a343ee0a3c8ef74338ce6383bd03bb80ef007712842943d1a168147a0ee8d0d1028f21dc4a1c68532083221bd91bdc8dbf0370836f80e7237311cef861398f1c1db60a3a851e686e143550a0647d74b87cad0828f2dcc51b7c8dbf074f840282e1f390e0a3c8ef7433885c3e7144147913ee05300283014100ee25085028ea3ff90ef00ede476fb41e50a24373146dba36f99e7a06dc06df81cd01d3e4f4542ba116a10c1038ca22d93393436542bbe449414750a3cd09744fb814980a00050303dc9428d0fa407f607b3a1ff509ba0671284e4e4383de83dbc0a3c8ef743389427073db38a20a3c8532083221bd99112c3721dcc077a03b893ec80ef00eee028f341c0a10485300299041910de886f6436e036fc0e020dbe8079051d47ff219b6737cc330a0f24e4343b7233582014c793474fa17a1cb8c14750a3c8ffe4283014101dee866d23ebb3cf476fc14751ffc89b60294014a40a40052327fcb3ff88f2685e806130307c0c22051e47ff2f5680edc876d43ba321fc9f669f0642f482f5c94d08d7e46bfa1b010d8286c242960141019cc0674033b033b80cf00ede476fa33d80cf80683068f834fc1aae06b5036701b5819fc06a30357035bc0db4068906d3834f819de5000259d81dd9a0628dbf9e8d04004200a11d911dc8dbe03721405008e088a7022a811580eea88f642200103514fc048a0567a20fc73a685a10208216b0129e054405b7220f90e688442220f0401423b223b9116e08be022e82258086c854d047b22b99082239ba423e816b0082085a105b732215112e44220c88064391f5051e429804191226ec8860edb051e43b721db590fe4ff2429812218832410010802851e47ff31e4d7ab405e806130307c0c22077467d9a7c190bd20bd72534235f91afe86c04361214b00a080ce6033a019d80cf00ede476fa1a0c1a2e0d3f067f01a8c0d5c0d6f0344833bc6f62cb7a03220190c9ea48dbf06df01c089f7c846c022b013d5081a8957041fc9548200a23797d6884ea445f010440942054d020821315085539729ede147a10bc30cc1b98a36dd0dba8dbe437021b890db806de06df81b841b8c0734073b01d481c3e073e037b03a7c0e1c073a1cef93d150ae80aef27be81de09f288eee20c90eee028ea14791ffc900a2721a14100a0c0ef7433681dd19f0c8edf679eb8ca876f23b7d9e7a3fd45c5a32648164c0d8f493cc985828ea14790a50052902900148c226e877803ba21db51ddc1064080513db41dee85069c7d051e42dca16e90c9acc3e4296014b80a0804e0076f23b7d9ea41f061fea22c980eec8775610c1096885364459432aa30f80c42219242e1a2ffd7f6435f91afe86c05bd8a33980ce80676059301b580db40da703bb316ac3bad3d0820144e440eeb08ee4326a2cf8167f22560b321faa08ec851e47ff33b650b200ef745ef07c190bd20bd70593019100c860d7e46bfa1b010d828ce6033a019d819dc0683069f81aa00dac06920351835bc0d7c068906d3834f8231a4ee42785222f808ba174e047b33c347a8a0779077b03b981dce877445779223244fc1475147c0a162ee30400428eb3c05147c09e7427aac4a0096c842211bd0400423b214750c988fff052b2289c144c065245af023d99de48455046f2d95df5a4100108ec8ffe44df08755096cc7900211010a011bc88ff065b218400c1a2b9a0a3a8512028ea7c191afc8ce60354029590a3a8ffe43044ab88200211d90a3a8ffe477ba7c1917ae0d7e46bfa1b010d8286c24673019d00cec0cee033c01a0c1a2e06a806cb01b380dac06a306b781af80d120d6706d3834f819de118d2754222f808ba040d447b33ac014acce8902864e74828ea1931147c0a27027806ae10ca48caf191f0400423b214750c988ffe47ff811c908e088260206a108808404e8a451f0289c144c0652447b2115411fe09be10eaa317c0c820b5e065b2f5140c20060d23b485728b87211d90a3a864c4f83235f91afe86c04673019d00cec0683035401b380d46068906d382959202c0a16032927c1047b419310ca4862403168c8fa4c387e5866b03bdd0ef20ef6028f214181dcd398e20c88f1e43c71392986e416643ce43abc92940eaf9cbf48fc0a3d051e4b87ce409d5fce438200211d9081a8456046f222dc08ba08f6444b011f410fe04834573216840b59221619dc0a1630f710649c811064644486f686f7ac3711b8c07516e9f382860994c4b432001de81dae0772028ea3ff99c5089b7077301dc09c684e2e03b612ec8773c2afc9c5c076c0773a1db90beb387a154c4e2a2714a1d664a441e924c3c1db24a141dc01dcc076c262b138850ae83ad11dcf0ee7475701da6700c100511dc864d663d89ecc4e98bae706df8e2a9192e8e9f2627931998b4cb2c54637823dc1cde8655585821b704de6058a038081c681c7c0ab744c7a1078547d37f90a3acc94695d4c8d42689327d99c6077825d9214750b728ffe455f817d40c104ddf429501490231a892f18ada343d0d14b2a80673033b81b1e0d2f030b217f00bfa04c802e1a1764bf2534d49ba23fd466e909d318ad08dbf0b5623a7c0da48ce606c7934788574fb21b98c14750b728ffe66ac135c10bf805fd2421a17640bb04d7c0f51a33980d0606a8052b214289b7a868a498117e4823b223b90a3a851e432633664099009a7434ca1a691a6c8d37433a019d819dc0678034e836980d480db6035c0194961940665447b216b408fa0a1603bb226f88f9e47cd04f30e29908f885181dbf0400423b214750c9886964697234bd95de8674033b033b80892044a034101a8c0db40675034f01b50081a88f6432921150142c0665446f226f80b5a09e608c5051d4326228f80a2a0652436923b7919cc0d3f03540363c1b2d236e0a3a8ffe430b2363d0d908ce6033a019c81a1e0695034c035f80da4067a06d7013209a8885110289101b11dbe8c3e1cd38dcc627f414750a4416ac4369236991b4e86d4436aa33980ce806760677019e00cf20699033a81b001a5e0d1602640100108ec85b9426aa5a50134e844a0206a176411ec845402e1a21fc0b9405c90833051d442f09d3161b80dbf06e781c140e10071603a083a7c09944d1b429105ab11b4c86d4433a033b80d320d2f02640269d12ae098e662a8775823b223b90a3a851e63c9ae741091408f7267ca33981a1e0691034a81a600d3806d2047b333f50d9086ca433a033b80d400d561e6383b7d0a300ede450b11408f62c16e51ffc8616664b4b7387ff2347c1a7e06a806c78185917ec05fd03b6b33b06e18850a15bd2688828ea1479798e0edf428c03b7931548a16065fc8ca83bc05bb499ac4cd003ba22bbc604c3ace5805836fc75aca21366498775828ea14a80a48092f262facaa0b784100108ec851d432623ff90c104c9e0b56132312de08d7e46bfa1b010d848ce6033a019d80cf00679034181aa01b1e0682034c835bc1a5c0cef030b217f4099006524beda1454095804ad04bf829596328840d4240023bc11fc0419446f2e2490ac0046242c28161856fd325076b41b491b4e8ce6033b0363c0d8016f01b7990ae82ec817f4f51421ddbde416e9189c05a602a002e390bcb197a99121dba75e4498e23eec5729d68a17d415de4c7b13d989d3176020dbf1c552325d1d3e4c4f263331f103b6c23b90a3c864d5b98b1f3c1b6e86dd46df2d718443a86dc036f036fc8b4c8e2e039a01cc81d3e08f7155d8904887b49d314e9227b306df839980e6c0e9f98bd45a7916b08ee428f3169975ce08f7064b2aaec934e14d2154d261e0e028703436e01b841cde074c663f064d598fa18986e011eba9686885e03b601dc01dee851d47ff219b41dae077a03bc130f80ee52cf60a3a8ffe65db213700a5005200291814981dcc113765d921db50ed207720757021dc75a2b731476b215d00ab20db7436ea36f90dc086e2436e01b781b7e06e106e301cd01cec0752070f81cf80dec0e9f038701ce898109f0646bf21b010d848ce6033b019e00d060689067792de80eeccbc30eeb05b947ff2ff51164c077543bb32f0c97c80edf427092f7d0da48da646d3a1b551dbc8ce6033a019d80cf00d1706c7836580d9c06d606b781af80cea0d1620a58dc5c97ca445960b521884ba941882432c147909700a2f243ea18f0c3e414790c98864d47ff23b7d1dbccbc8467301b64789a45ab4329236b90cac05fd0310019d00caac3a906cf02d7c146c426f184f064d46c781b5883e641d80cab0d7e46bfa1b0119cc0674033b01b580db40da725db83b7d8b563b7a87f721f61dcc0eae03b492ec00ee88aef75a3051d65d62140c10ee3b5a1ffc877204bf021dc75a2b731476b215d01b6e86dd46df21b700dbc0dbf0373038381cfe0715038283a7c96cc85e90f83235f91afe86c04361233980ce80676033c01a0c0d500d8f036b01a480d320d4f036d01a241a5c0da706778463496e684d103b6b2de80eeccb780eeb0b261c3b08e6832632d151dbcc5bb1c1b4b3c828ea14790c98864d47ff21db909940608030b217f40eda865242644afb87ff2ff5171943af20fe0904547168c98e059301dd51b1e86c8436521dd919cc0674067701a440d2a069806a701b480d6c0dae06ab12d200edc860820449047476f41344968ac9851dbd051e655a0edf83b603b5c96644b3503b912cdd93483b9e789a194a0c989f190329216b647541f952f8921a20a6a07d564d20fbea55b92b7c1dcc077003b903bdd1d5c113703bc014751ffc866d257901de81dac851d428f219310c9a8ffe597f217a00bd21f0643b72ddb81afc8d7f436031df50eda87744673019d00cec057423c4a363c0d24069906970369c0c100dbf030b213201b9e0705038401c580e820e9f02fe813280ca48cbf0beda14540caa98aa4b4a02878924089d612dd051d47ff2140a556c19311ffc8695434b234b91a5e8ce6033a019d819dc0d8f034c81b000da8061664712171877ba14751ffc866d028183ab81dcc077003b911e4d0bd0376e03bd044dc0ef0051d432623ff93e0c8d7e4360233980cec06a806c781a241b4e477d43b721da40ee8857408c6818200c2c85fd03292145414acbcc3632904d103b801da6559c28be01dc3b980ef04a3203bd03ab895583b5a17bd1f5e0ee404764477214750a3c864c4326a3ff994e60ef743368140c8fae9f0642f4035f91afe86c05bb7033980ce80676035401b581a9e06da03448369c231a397043ba236fc0dec0718074f81db5950208f64245011f10a1c05344288ca47823b223b90a3a851e4477811f408f88ede428d0285831548a56465f916ec517414751ffc85280294814800a46052623c9a17a00c220ef7423b223b90a3c864c4326a7c191afc8d7f4360233980ce80676068b81b580db4068906d38e5c10eda8dbf037b01c141c2e0718039b01d141d3e4a42047b2122808f8850e029a228bc146c0edf432aaf135cb3423b90a3c864c423e811f11dbc851a0fd48115431548b6e465f816840ca48483431010dc846b03bd80ed80ee625020cbf90bd04a28250da15d243ac100108180f4e64d201e616edc397046df81bd80e300e5e039b128183c9528516e46379143ea2e5c10eda8abf94254a055bb74a0d86df81bd80e300e5e039b4a069cb8236fc0dec0718072f01cd80edac7838fad49a51dcf49e9076b927cc0ee449fe642caff68200b2520618a27b319a09268d08ea847442318104108b23efe11dc88f715ba217a08ecc49ea24de11db11b7f26aa08b126f611dcc7d0586c1272493c688f755cf08ee64e3ac17593a60475423a3274508c6047c437b237bd1b7e0dc6039c8eb590ea2cafe0de0c8a28eaf0401422c810411b6eb6ee036e01bc05ce811d2502e300b8ecd45a646df836f80de4073922c5a11d508e8b00b23e6a25da3ab8475847721479143e0485023aa1bc10de286f246f3a1b700dbc0dbf06e301d381d1c073603a68aaed51a414791ccc48ba451b0b3b58585253d154d2466080288ee423e3266d0dec881e040f836fe3b6423b908f886f4437aa1b700dbc06f006ef011a9bfb43459822a8678036a96ac86bf21b0119cc067606c78369c2d58e2d20a3cbd5b929f38b458031223c6e3e0d8f436421b2919cc0674067701a380d5a06b206bf01b640d180690035001b0c1b5c0d5624ae125b10a3ac9520c990476428ea193114acbd4545130289c11ecc83d4329211540b4404ec03110120d8f24273a0a3a85b947ff218144d7c85c3450b81889ea2c1041129e1316147c0a17188a8652877ba147992908a671160a41916daa1dd60a3ca2c1433883ab80ef0077a03b483ff90aec492b249d83b590b3d23ba9272859a0eeb3fd44b6da35f90d8086c24673019d80cf006830344833bc231a116724910ede82c81248d0b24077543bb2d79190b20dbf8b6d476a1dad051d428035f6847721935194c051c447b89a210b5121120a3a8ffe4336817b81dae077a03bc124381ddc0fff247f8eef828ea140c164e0769075701dc07218851d47ff23ffc136e05280777a1dc070c6e56a0a3c8ee7647da24dc76b41dc647bc10017a103658081b0ed6475781da81dec0eae077305f1091d8859003baa1db23b141de42f5aff520c988d7f4360219d00cec06da06d3846f8329416e51ffc8c0f0809a18590bb205c80b87051d42dca19311ffc8a56430b214540b9005fd03292369d0daa8676033c01a781a2c06233d8b0400428ea16e50c988ffe452b218590b9005fd1b862194908aa0da7433b01a783dfe403a0a3c86f6038c03a7c8ef8e5b62174118d028ea19311ffcb9da244b830bd185c904d03031229520a2065a22cc04b3c52b419310ca4bdc6536321bc6017051e426eb96883b89226d0a3c8532701f48991be9b7fd828f22999c07c1aa1735a1aaa0a3c85b6453385b5a4469221dbfec21dc3be41a0d8ec21a160a3cb74b45338e0a11b7e0dbe6e6305327003487e0ded08ee45b721cd10db806f406fb3aeaa24f051e86dfaf27828f228bc90ee8dbf074f84028c55436f86e63011a0802bace5feb036fc0de40700038101ce472e037f6423aa2639808f1db60eeac85e23b18ed68326a3ff90cac05fd032aa32d90b429a4e1ffc88d6238203ab88b54ff528fbc8dbf037b01cd80e8a0e9f0753920150e948e9643a621b700dbc06e106db839581cde073d037e81ca40e0720fe0cbaadea0b7285c345efadc086bf41dc4906b20aa08ec8d8f4364a33980cec0d0f03429202447b4100511dc864d422881148114c0f0e641622d7e34acdc4518de163a080288ee428f216e90c9a8ffe43060415c0eeac6975a210169890100b6e42d802d7c6ec8847c432aa2ff80ad00b8e5af422bfd0c72045a05878104112ac04bc026222f3d09ba305e08aa237a0c9a85a60313180d83b5019358fc8905742f8839bd0e7086dc036f01ca00e3a0e5703b881dd58fda06555bbc8dc458d2e8b4e0325216206ec8856815ff0c6f05af8192916dcc69b457b899010b1884680aa30c96464ba18e418de07711bbc87759af207758693233980da416ac069331d84693d12cdfea51f4808eab5f423bc35df837831e346f34dbf828f417d4760cdcc60de886f646f7a1b701b7e0dc603a501ce40ea2cb2a11dc851e4326a17d40a0c32fc23c18eb9c5e4e90641c55236fc8b4c8c6f074f823dc616086555965216284de631aa1cdf0401428f239bd0e708739436e01b781b7e0e3e039a01d281bee071d074f8e2a9192eb768234dadc4516dc8a370637015f4156e855242160215824b51641fea41001082a129a080084252e9d3fb40b7506dc0370839bc0e071dc208028dbe037901c08309c9f826fed0db7437121b701b8c0701039d47709bdf3ad18477214790930049a08f9281723b821c050e0686dc0370836dc1bcc8a8a0b74a8780f5e098f8817b906828f21375c43d1d8c3bac16e50c988bef0abd2911140b8c47196543ab80ee31d7a19cc06760364bae983bc91b887fbe051e638191d21141d1d420de08de7436e037181cde074e03a6b2c89ae30db546dee8dbf074f91be45f8c46898df7051e47ff31d051fee85ee02828f81997f414790a0a36fc239aa14791ffcc6aa43fea17b865e08a5e026ec72e828f31c1465fc8a5e026e91cb88d131a4a5222281722d9a878c0de086f1437921b700dbc0dbf037281ba40de806f9071b01ca41d1c0ea603928c1318d2e84014477216e90c9a85a605b7216c016be047c42270195508b0291b4b5b8c2dc0b120b0f020822e39097810ba1ffc85ee1def07a203d2814798de8079d634491ae1141c36d5234c36f783782379d0db80dc60737c6e787ff31bbd0bdc0f4e4f9ec6ec828f31b99141c2911140b916cd1bce8dc603a6b31f828f23d390a0a16e165e146c0636fb1a00805414790a0a46da0c1c31a606df4169830708db746df21b701b7e073405b7216c016be08ee4326a1bd80df40e9f1b93a11f10caa845822e2215a430708db7436e01bc00e50c2120a3cc6b043d101e940f3ac6b8433882839b80c14791ffc8f4e42f7016447198079a634fc689828f214140a3cc6a72350b1a941ffc87fd62e7c68e828f31a910ce2dc061ffc8ff762e7468e828f31a7519bc06708d0f46891b80c692847721bd80e6d17161b7e0ffe430635b3832aa2d9c0c4c16061ffcc68d03f331a0c3f4417b9fea43ff91dee85ee22eb36c6855f8169a33fd1a140ee2ff7e0ee246810c9b05ee02c8bfd4832aac2e474fc23b90b74864d47ff318190bd0466142e2817180ca80ecf0653917bd0bdc07fe4f9e87dc50e948e9743a6a1b701b7e0dc606db81cc40e6c0de70c1c02db961ca11d21d5e07790773465c857785acc2ad519508cae46585be987e1a3010ee783ccaec8010eeddd61ffc85ee0f9e81db08c30464243ae01e581f2e07d103e905b6d1afe86c0433a019d81ade0d678c5b0ef75b6a8dc046dee8dbf039b03a7c16dcb76843a523a590e9a86dc036f037180e4c072906f3815e88b9a461a6fed077103bb23bdd0abc36d51ae3015243070462346dfb6f787ff21cd81d3e0b6e42d60dda115bebb010304076e823aa11622d7c23b90c9a8b3f07f7a2db90e688735439b21b700dbc0dbf06db839bc0dfa06f2038103a5c3070f7b61d5c0eee075781dc62fc42bbc0b708734439b21b701b7e0db7073781c806058dcf6080285ba62ef917948bde45e8429c014e47ebe1f560b74864d461b818740fc8b7514577c5b083b603b9d6e5af56a0b74864d42fc817e81f8c8aef71310aa603bc83b5c0ee40ef6077301db07fa8c5d50bd88ef7828f228380a3cb5c60c1c05c3e2e64bf283fecbf207fbc1164fb9c23b956e832fe59a08db5408e8adfe08f9168616dd08ee428f21935194c0b4e1b88a16c008f88a1f7217051d432621484144e38360ca506f6039b03a7dc3cc878d7e343ff90aeaca7271281ca6080288ee46db81bd182943a7e0f1c3b59164e3bde7fd63ffa8b3a16e611dc86f603828385c0e300e5e039b01d148ae611f20ce4a11b4ba523398176e5c420b728d264693a33980cec0d7e036485a482e1c2a988966077a03bc01dc22b7410050b748dbe0379038dc0e3c0720039c8eb5944268475423a2c02c8af20410421602add0ba82a3e080285ba420701074156e85e50aa52c840a3d3d680261213057fce3b7a1ffc897e225a8f5680ee88575028f22afc8a9284dd22752f56c11dc851e4326a3bdd0bea274c53a48c3704f663b0106df8e741192e8705070b838981cbc073603a283a7c11ee051a1e13814d10cb8144208008476428ea3ff98a56889e02280100c08f00efe44db842e80c1038b446c7a1b2119cc0674034a81a600d2006a0028eaa6d4099004d54f66a3bfd147c309d610d0ffe6274219580bfa30d7028ea14791ffc876e44db842fc217438b446c7a1b210d948ce6033a033b80d2a069806bf01ad81b5c0d5622752e32881124501077ba3b7d4e98b0dc06df8e7414d72a671428c016840a140cb6461f44fe828f214180a081f2a1dee8edf43b6a17d44e988c9753d9836fc0e94874c4c5521b700dc206380386038781cde070302700973827cc7cf47d603b5a0eda851d428f2137889c0852015fe214543b743ffc226e332a208a8a9187168abfc535f0363d0d9086ca4673019d019dc0691034a81a601afc06b606ab0132089881f3d02ca2fac061be30de602d878c828f2e3288970876e477ba142881120506186e0e2991dbe851873a1051d489b8afd1c5a414790ce23bde0a3a851e47ff21900824289b6026e014a00a40052320911047915de0774489ba1db50ef0076903b801de889368531080525abd793c1479893040b61dad0b2603bb21dd587f48db7436ea36f90dc086e2436e01b781b7e06e106e301c041c7c0734073b01d481c3e073e03aa81bd81d3e070e039d0e77c882c0ede428f2138088da8d7e436030c5019cc0676076fa1b581b4e0504051790760c55414790b7285ba4326b1165187c062102e1a2ebc171c854302540263d175c852c028202ffc1dbe8655610c429b84772193588504441465f819556e2285ac02d8011f108fa444743672367d19cc0676036901b260f9c1479191cc2e0062b03b7d0a08e2f20c988ffe432930d200da48da646d3a1b5519cc0674033b019e01a2e0d1f069f8363c1b2c06ce06b7819d40d3c0d160613b05a80bf8bfb60b7285ba432623ff90c060c0e0302819490b8686d245c783398171c86ce02a7012e8191c8c56179f08ee428f219310c9a8ffe4327019580bfa065545af828d816dc8b4f023e30ffc1dbc8620027010ef41dbe8504025c011a44f7c35f919cc0d8f0367413ea0ec0ede82002100508ec851e432623ff983a0852c0297014101dbc8edf6197a1d391d3c8e9f43a8a1b700dbc0dbf06e301c041c7c0734070b01cf80e720def1cef90e350c9c05fd031010ef51afc8d7f436021b0919cc0674033b019e01b1e06d6068f01af80d120cef0613a32d96e2e060302d1023d908ba049144470112009b4840d425c9ee782dca16e91ffcc3a90613a180c0c0a05c345c782e390a9c04ba055ba1315179e853a025083158173c934d191d0400423b216e51b1e86c84364abf5119cc0674033b016880ce40d0f034701af40d860d9f047b2dc5c191c845d0248a3178089005c34206a14f4094a2e7a08ec864c47ff30dbd0d9c8d9e46cfa33980ce806760687835f80da406d9034601b24868606524607018b44cce06654613a23d90b5805fc022a82db97d6485a173bd04004200a11d911dc8ffe6185a16b016dc85a105a7811f1091443484607018b4191c8c3e21a1a35f90d8086c24673019d80cf00d1706c781a2419de0c27447b22fd808aa42764241a153810fe0ab74206a1510be1c19310ca4b71746d3219d035f416e50b748ffe461f019080c4205c345d781814171cc27642a1812a017ec0ab74262a309d0a900957173c0d8f8477216e50c9a8ffe610c109688536065545a710b0d0b5805b02185a36fc0dec0ea7023e211f485c08c3e03109053117ec431402e1a181466789b621afc8d7f4360233980ce80676036b01b681b4f078e0b7285ba432621c080e7239df21798323985c0862d062f011540ca486d246d3a33980cec0d3f0360013a90b8684a105c785f00262c16e50c988ffe461f019080c4242ea460701814be4c16e50c988ffe536c233981b1e0c2745fb109d9175ee53208ec85b9432623ff91ffe0c8e5ba2018b418bc065243692369d0daa8ce6033b019e00cf806b506bb81b001a2c05a502e1a23d90bf8045d0613acae50adcac22080285ba5b88a2db91b7e0734439aa1c080e40072c039c81b700dbc39df038503a988548414c45ff82e390a9c04ba055ba13150a8809970208226b9135e842905e30b1f82dd230f8189e0c8e45c7231580a9c058c42be0ab782dca19311ffc8cbf05af819490da48da646d3a1b5519cc0674033b019e01a2e0d8f06cb035bc0d7c067503600345884de0c2745fb017f00b868baf062f03239187c427646df81bd80e6c0ea71b8bc16a82dd21ce40e7839df05c72150c09502eba0b7285ba47ff2180c0c0a05c345c781884191c8c56033521d550eac86de06df81ce01cfc39df05c72153809742f3e0b7285ba4326a3ff90cac05fd031001955191c8b5f062b03178847e860303048309d1b1e86c84673019d01afc06d2036c836b80b86c1e345c7b018823b223b90b728ffe4306019a933d88755436e01b781c1c0734073f81bd416dc85a105a7832d908f886d646d7a1b6109140ce6033b019e01a1e0d7e035081a3411ec85c3422a82e3c3d5a848343008128410fc13420b7285ba4326219351ffc86ce46cf2367d19cc0674033b035f80da406d906d701b2483c68dbf039c81cf073be41f3032aa32fc16be41d8432921cd10bfa06dc0613a1d500c06060503352170d18eebcb20b7285ba432623ff90cac065246070309d17ec05fc02e1a2ebc171c854302540313c5d7419310c9a8ffe439b107600caab711432b016b00ca48c0e3d77064c47ff232fc16be065245b7217f40c405f720c98864d47ff2bc9d1b7e06f6037e01c600e6c0e9f075381d5883560edf6098106bd0d9c8d9e4673019d00da406d906d70f1340ca4865602fe81955184e8b5f030282db938f45f720c98c199609f1052c9154100511dc851e425c028bc31548534431e0143808f884691ccda27d9112e0e1e420821b70129e62be08ec88ee42dca19311ffc8fff2098104f8829606524369236991b4e8ce6033a019d80cf80d17035a835dc1b2c0d6f035f019d40d80371720b52180c0c0a0c1e02e1b05c0623a85b0023e211f411ec85a5022e8cae50adcd9860a3c8b5f051b019a918ac2f2b1dbd0400423b223b90b72864d47ff2309d17ec05fc02e1a3178191c8c3e0312305300caa8b5f05b721684169e047c4245023d908aa0483443f81588081a857242130adf9975851e828f219351ffc8cbf0607018b4623a98aa432aa309d191c8b67052b9819828f219351ffc865602fe81955184e8b5f051b0180c0cd48ede462b01880647419310c9a8d8f467301b480db23c4d0329219580caa8b5f05b7216845fa83b7a0ae9047e12fc40fa822737fd2d6338218221051d4264101910c8406201366aaff1142c44d20c98bebc1ffd051e608825c3dc10c23b9820c8dbf037b01cd81d3e100a182602dbd6ee0bff6080285ba46df01c800e7239df1c09815710abaaffd42a181511b99415d015de4019186bc0f59b62851e832621de80ee8c0ef432881e22076c1da40ee103b20ef040ba46dba1b751b7c86e2436e01b781b7e0dc60380837dc0e743fe5205ea2c981ffc87765c5a2e32873be0d8f436421b2919cc067406770343c0d2a0698034e035f80da406a0035b036b81aac402a04c7b03090c10408920368edf82dd21db950f00b8e4254076d828f300ad0a0a3b5a0ee89f281ff281dc205ac141597f4e2d11b1e86c84365233980ce80cee068781a440d2a0698034e035381afc06d2036c81a800d6c0d9706d703558805407692015a2c987194077643bab01d18112409520483744828ea1931811e8a2703292e0d876f414750c988a56432c019494d7cc43208008476428ea16e51ffc860802890295909901694026aa269d081a844a0259023d90b8684820240017f00a7a2b3e1ffc8edf602121820808c8dbf037e1016076f411d90a3a864c451f014500a2a08f65b828652823b214750c988ffe46473016d147c0514028abd3e82dca5a507196269e08ec851d4264101403d8a8a3e050b094a026ac19310c42062003292e0b13d9a8cbf02d60223985dcc59c4c7c1c080e72184e5cefb167828f21db9145e403b46df81c080e72fdae11dc851d428f21bd80e300736074f814d13024050a023e22959091405b00517232fdb88ccb6876b414790a0a050403b4814750c988ede476fa3b59719438361ba2219490c840a271366a285852b414790a620a66080521d391d3e8750436e036fc0dc2070106df01ce40ef03fff20040ffec3ba43ff950ee8d9f5cef819d872d006c908300f679fdb047582dd23d59309cb9df7f69051d47ff2e2d11b1e8ce6034a81a607ed686080c272e77c131c895717fd83b7d0a2440de185e904d02fe017f54d8c1001602e16e60ce48cef4673019e01b1e06c27a99051e4298840290e9c8e9f43a8a1b701b7e0dc66d950dbe5b5bbdfe828f2fd9519ac05310533040290ce2074e474fa1d450db80dbf06e301bc00e020dbe039c837bc7f768574077301db07f78b7312df337be2df3077a7f6b39df023aae5a0131c902f721307697f65094f02542b8783bc014751ffcbf9a44db814a00a4c0ee61fce03b9d0ee0076c077bae18c7f40885e0c1c0e4b876b43b7973b839591b4a8ed683b60dcc5fb5c1dc01dcc076c1fc7221786e620ee7477bafe4030703b5a0a3a850371c93695076b23bdd0a3a85031c710e9a0305237301c4d0fdfd22ce3061108a285c90ec4fdf43f82e7321ffcbf675c0f8e0500c9086494617a875c1b1e86c84673019d00d300d6e035e81ad80d7839ca0c272e77c131cb6460edd37be457787749ee2223580ef43de0077301db1fae43eb910ee0aef6fbb3e2343bc01001080288ee428ea14790c9a8ffe5f61a26d809b80529029001498226e877003b481db50a0a3ec703ba22bbc1dcebf23442f0cbf956e827b3197e0cd0408ea84745cbf0c3146582a749023e214d11dbe8dbf0231828781c2e18aa420828af90ccc0411062b0d90d2f7e84200351ad5410ce80d660abd064c47ff2fc111afc86c04361233980cec067806af01b181b1e06ce06b3833bc0aac855e19a4815246a9c8776444702b78184e85fe432b032b843a0864906df8cb0477bcfb9c1deeb2c146df81bd81c2e0e66039b0fb2011dc864d4c1c0add066820475423a2e5f808f8a25d1bd408a393154846303bb28af90ccc0549062b0fab82ab416e57d9e8ce6033901ac81adc06bd1dc0a15780d6086b15aa7219d819dc06c90368019216602847647ff818b818ae2892448f8b5e82dca35780d9c0aae42ab219250a94c02a6b8c1dd6157e3eb0443b8e330773cfabdf60c27fc76f414791dce85050577821ddf5ac343d1a2cb0e40673019e01b1e06d53e9d30d77d610d1f069f97c7834801a80be3cd78997f42a99f5645efd2246357a0a3a851e47ff21dc00ed23e2902828e18c0ee8a1231f4d8eca90cd816ac539b8369d227eee060800851d42dca3ff910bc3e76433685ab11dee86d246d32369d0da88ce6033a019d819dc0cf606b781b000d68055e1f3e0170d171e3e301b21a2a580840354e5f1885718200215286600855442100105021ac14757cdc32fe477baf7b1619889fe051fb9838200a23b91ffcbe4346730363c185c91b4186601db96582a7b315ba09c0c61b80dbf1862811f16fec84755cbf01bf00e0a0e17073301cd80e8a1fa9076fa5f0808ca041043bb2dea0082222be5b21af8e118ac056d02af2e0b9236a359a080085b94359035f80abc3e38420a015510a9405c345c7be30820023ff96c868a96021007fa96a9c8608619905ba4208814f00aa8854903bb2a05d57bcf8912ee68672467303579c82ce60028ecf79c7c368778043b83b9d719807745ba51838828f214140a3cbe0843e80f845157e3ae1596e8db1596d41f356fce8dbf0379011d50f9c85a61867a6aec2dc4f809f02c147909bc1eba1dceb2dd186bb2da855301de07bf0bdf6401908ee46dba5e55275a86dc0493a90d83b48f7b170c6077458130df9d1b7e06f2037f01c081d2e3dd208eb051d47ff23bdd0cda20b471c9051e44db044dd0a0a3ace5cd9836fdeed415d073e88dbf06df01c800e72f7623070274c65fd0ffe477301db02df096b01b9d87748200a14790b74b13e426f0415c6f468c9642e201798098c841c12ad0da7433b32d89eaca27dc0ef40400428ea14791ffcbda4426e014a00a52052003b801da41dac87780282014181dbe8ef7476f2edac73b81e945cac8e1cd73c284210211011c173d004e60c933d7e42ba0e7d11b7e0dbe039001ce41dac877803b4814790ee00ee603b60f5807b140504028303b7d1dee8ede5c710e154731607745b9d8ee7842f014790a080506076fa3bdd1dbcb8e21c2a8459c0ee8b7fd1dcf077803b8014790ed20ee603b603b597ac01f3a077bae3886e60118d028203b7d1dbcbb7b5c2a8e56410bc07745ead0ee7842f010d060128ee7599501dd16edc8aef7ab9051d428f23ff90cdaf56e604cc02e0a0c3bde15dedff675b085741de2a21780ed2077803b8014757a9c852803bd3d3b83bd0f52876b416e53e403ffa7a76b8c60773a2bbc71941dd208ec851d432623ff914ac8a260513823d90ca485a25d570400428ea14791ffc8ee603b603b5979e0866d029101494149e05290b562e5b01deeb8c60369236991b4e8ee74673019d00cec05f50577834fc1b1e06a3034f01b000ee8bcff426e89d314e9227b306df8ec040e0a0e9f1c552325d18ac0c3e1e8383b7d7a1017275cf082099d3f4bcbc2004147909700a2f0f96018e00c7404c918c0b1278200216e51ffc876e4304018550bf805c3485722598096417275cf0826fc104cf0d60a3ab4ad1e598f2d41deeb8c6186b811d91dce8aef03ba2cb79714a0d8f436421b250d948ce6033a019d819dc274c586e09d241a1e069c035001a141aac0dbf1ce821c141c2e0e5e039b01d141d3e048a047b2f309796c051d43b72144814ac8a161dbd0400428f23b7d137e05181c53214281dbc84550238227390842e786784e1db63f82385f1dbd051d428f23ff9136c09b7026e014800a46113743b6af03022ce0ee745778bc9d0ee88dbf037b01c141c2e0718072f039980e6c0745074f8f09c1deebc854341a1a151a1cbb6b0673019d80cf00edf436901b240da20a2f0324219253154b30e065f9c7a823b223b90a3cbc62076fa28bc0a6898aa476f228780a1c0cbf023e2dca5091405a11b45a1b491b4e86d54673019d80cf00d17068f834fc0d9c069e068b01925137e08f64310811543570431e0c98864d47ff2f10519cc06d2036c8f1240c928d9e433a036b8789a0652432b017f4196c865542d082db96fd0dca61ffc8cbf031683039b64419311dbc86200310819493dd20cbf1b63a6d88200234fc0d9c06484324a31780c5a3c3442108235c09dc39e104e70ede82002193108e088260206a1088785606524d630ede82dca30fc0c40170e0b87051e432009ecc73a085f5028d0eb7875ce18aa45b72d73571548c974637831b80afa331f4737a1ce10db806de0380838f80e3a098e455ba12e42a9411d911dc851e43392339d0cea8ce6033a019d80d060d8f036701b5819fc0d6706d38ef9d154c3863021801dd10abc3550444b2e5680914048d077ba11c14e98b0dc0453836fc08f886fa02d481439a21c14790c988ee745778bc9d0ee88dbf037b01c141c2e0718072f01cd80e8a0e9f07538ef1c1dee85f51b770e74175ce051a1d6f0325d31548b6e5ae6a30f8197e05a11abb14cc83262ee707ff414750c988ffe5d9ea26d8136e052802948148c0a4c113743b801da41dcc076c076b21de80ef0076d5dca219c90cea8cef4673019d80cf00cff0341835781aee0d8f036701b581b4e06c21dcc83b9d15de07745db303bdd678a864942fe346182dca2a98719805565a1ca1158200211d977008aa61d6e8e330732a8ce6033f01ac80abc35505dc0a1ac519dc0686023921090091a225a71de16e61dce8aef03ba2ed9874d23bde080084765db58239908e488be022e8103508a808f64687a33980d9c06484324a3178e2f434390cf006d103242e9f4324c14790c98864002fa8dbb86e623ae71d6facbf04e9238aa464ba36fc73a08c3e03828385c1cbc073603a283a7c1d4e051a1d6f07cb01dbc98aa45b72d7351dbeb9eb065f831bc0b4206525abb01dd9196c846006d7261282394100108ecbb2d444f0227c08f4078803c481df1610e307303c22c1b915de06855975078683bc01de875a4ec7a0ee88aef0773ae55c0aac854a18660858115bc056c6969079945778f3682dca3ff90ee00ed65d7f8848c76288cef508dace69c7fcec001dce8aef03ba2ec1519cc0d0f036905ab065bc86c9433b01a146bec3b7a73a888761b1e38b44b562e7ac76f4c32dd73ccd25cb5c14750a54118d58ada343d0d128d164673019d80cf00d8f036001b54fc3c19c90cea8cef508da33980cec067806c7a126824b047c87ff2dfc861741d290e9886dc0370839bc0e06e5a20f98b6db0f9b37315e4f35d20a3d0d7e4361233980cf00cef732b076c03b83ad4839c83a5d826c1da47586bac41dad3ace46df836f9d60c1c600e6c10e545b7a23b90a3c864d5b7fa44190cd260aa695a14760ef40778758137316e1b3abe1dad04de1e2f3a91442f014751ffc8ee61d5103bdd0cda3aae44db01db56fde370d0773a459d73b83b7a71c411670773aea8d1b7e0720039c8ea696102b9df02a2855d982607759cf50c35c73e0274c4773a36fc70c637e70ee9040146df01c080e40073919740104173be38a7098d051d5d3e226d80a500529089bae6cc1dcc3a69077bae7c01dceb8cc03ba2c0986fce8dbf074b8dd4c3bac13a876f43178e9b4e9800a3a85b9432623ff91dee866d1d34a46351a1e8689468b233980cec067806c781b380d8006d5356f38731dbd0683468727aa419cc06780368819253d4271ea0a3a8ee61d12a14a80a42052408c6a343d0d10868943452345919cc0674033b033b80cf00683069f8363c0d32069e0360034bc0daa3a3c1d1f2428973e88dbf1cf501c8073e6b731605330cc1cf53a399cf50e8dc619839f01c460ee788512e7d11b7e0739074b8415c192e8c3e076f2115808e284ea4274212943d6084c80844013b44d3c11d90a3a864c47ff2e7a81dbcb97b1bd88e7ac2d5839f64341a1a110d0a8ce6033a019d81a1e0695034e01b640d4006c91cfd2428973e88dbf039c83a5c20ae0c97464b230f818ac1ec5451f02858142e08f6432921320181e1ef83d9b0ffe58660e7c071103b9e08e4b9f20eeb37e72d6338ed1dcf304c46dfb5b184772dcc465c8dc3609bc04dd0f51386b0da506e24ba81720836721b4519cc067803510343873ba8686080088272e4f26bb0b75087f090709c708e106754868b95886c7a1b2519cc067606bf0349cb7bc18e5baec10010840042315cd08ee423e211f4641eca7e0c92a6d20f750400428ea3ff91ffe167d43040e6dc7374172742100108808461013026b22b990a282d7a0800841402090acf8326232bc57f8a0302601051e46df236fc6dfe9106451b18328673019d80ce40d7e06938c024b7bc36dd1b7c86e2436e036fc1b8c074a074f81ce820ae0c9758018c968477214790a689812023e216c024b410010d060d5e047322ab970fe46921b3c8674034801a817a64e17872b2864948c6a49a80c4011f84f6f918987ff246d10c10e55a72628a4f72e908ee423a2add1c4b41aa10d548ce6033b019c81a1e06856bed0ffe42bb0848dcaf436fc1b7c0702039cb9689ba785349c59851d87ff215d84246e596131cb646131f06560ca5040042dca1559155cb8ed42a5020bdc49ce414728a8556456f387a9ca1b92e88b3b8739c8a064c9062b8fd86c7a33980d220695034c01ac80abc215142a50132086cc170d1afe86c0433a019d80db40da7253339051c3e33b782180459d19ce86754677a19d00cec0678067f035bc1ace06c202af011d90b728ffe42bb0cd8dc8c414751ffc84dc71ed0400423b216e51ffc857619b18e20519cc067e0359035b81afc055e02e1acdd55124854a048f81559112c86b1421216df82e1acdd55124891f112d06724677a33980cf006ce0361019253dfc4b8671bce42a08b0122671ca3ffa08028474531b8215c25f416e51ffc977359ce033bd42368678030296e282dca3ff90c1010bf10b02cd242f905ab20b728ffe42bb0848c67380556596b211582ab2cd2508ac10010b728ffe42bb0848c716e337a197e855682bb0e1d471a285ba71ba05b94677a4a60b71c5f1105a416e50ce48cef4673019e01b1e06ce0361019210c929ab005cb125182dca2dd80a9436c40aad059a0f9d0abf711505dd12dd051d4295046352d96e2d222ce8672433aa33bd19cc0676033c0363c1b4e06c2717704b871730ffe42bb37bd828f228bc27c43ff90aec212370ff38991ffd052a0b5621b491b4e8ce6033b01a0c1a4c06756ded051e42fa8141864b410b42ae4e25c28f43ff90aea332a196f2363d0d928ce6033b0343c0d0a0d2708c6b6f682bab2de9c4a9ef08283274a8493047c8391a42602dc4170d1afc86c04673019d80d060689263b17c40fc3b15b87ff22bb9b6bc15d9835c36f80e0407390fa6a415c6c8c263a0d060d5e66cf0ffe42bb02a582ab415590ad8054a42c108ee4326a2cbce5ccd71023943ff90aec7f060c98b85e1bd88192532c60620032927ae91b4e86d54673019d80cf00683033a83459afb43ff9157e0aee075736c693690649828ea1b390da298704673019e0125c067206871ef6832626b1835748476428ea19310d9c8d9e46cfa1b4519cc0674033b019e01a1e069c0351036b80d540d0e08c68e0d80ca48a27031682959142c08f6422e811c16250279e08ec851d47ff21880142e05fd065b2168923bc11840a982c3a0a3a864c4369044a536c423b90c9a86f6039b04191167c0b3f0b6b051e4282b7f382dca19311ffc86ce46cfa33980cec0d7e036901b24663a30ba6c883ffa080285ba42aeac0d42ae423b90a3c864d5c00a2cf8167e38051be9a16d90a62dfc20a3c8a6702980dfc02dac14796ffa85301beb1064828f216e96fa8b7e64298817c80be8c09e0a3c8937028284749bdf32da86bf01b48fc3cdc3839b436fc0e300e66039b044196dfe8b6f45afb5d1874fb7d79bb72dd282014874e474fa1b701b7e0e3e039cb738855b238f90e4086dc06df81d382014dc9e0de8b77c0ded374a6f8708ee4326a2cf8167e0f3f03fa83fb81f9c8b6e457781cd10e6c86dc06df836dc1cdedefe6f7c37275813036fc0e40dcee6f00147a3f0e846e6582a749186e0cd044f660dbf023a211d51cbc0e66039b225986bf21b010d848ce6033b019e00d0606890677b5f6847721935194c05a818728b6e8200a14790b7486f2038001c080e720e97189f2870908e88b8e464ba13740baa04c6442b827b825f414791ffc8fff079783e5c0fb28fb603ee81f590fbc878d42f7014140fa88aef043b8ddb914cc100a43a723a7d0db80dbf071f370882dd21935189c06262d8d05a602a0016e10aba96a30e6d0b5f02d832cb85778c0986e4eb74a06df81c81b9c41935192e8c964313169984772193516be05b0032aa11f10c4c7bae1b6e8dbe4371289fd0db80dbf06e301d281d3e073a659305a618bbb31f82d30150057fc14790c9a8cdf033706559b98a36f9275a8dbf037b03a7c60be43960c988d8f4364a33980cec06d206cfaef082a005ead0ddc16e96e6226bb0200a16e90aba855c42a08150860a02e3a6e0810061a1e98954673188b981622bbc1b7c8dbf6e4f08ee437b32f1837b01cd81d3e32d921cb0ffe43ef217b865b4cbc20c988ffe46b7235bd19cc067406c783699b83c23b91ffe05ac05af22db909145a1a0c9a8736074f97cc86df81c81b84414750c988a564a2111299974184e8617286c8617c168865b410e010ec104219cc1b166b8c60e218de19566252441a126e172f60870734439b21b701b7e06f4037936179804813056dc0130a0b728ffe425701820204e170e1b6e8dbe437121b701b7e0dc603a503a7c0e74300b110ea325d657e32c56bbf0400423922399109c082e081b0fff03ca83e586d8c3e7e0ee40ed76d9906f4437b237bd0db80dbf06e301d280e720751663f0fff1b630eef8378037bdb0bc19950b58c4760ee0dada09bc3d5a0b728ffe46af21ac10d628ce6033b033b81afc06c903680170d250830ba2d5e402a0ed2051e5b1f221780ee2170f028ea14791ffc876a03bc83bd81ddc0eaf077301db06d280ef743368da241dac893702828d5892014874e474fa1d450db80dbf06e301bc01bde36170eeb051e42830da3c1dac89376cad051d48b3acca90a52da1e0c98af581ffd051d4281b640828ea16e50c988ffe48b3a10c010cc06724673a19d519deb32a4673019d00cec067804db819f01abc06b506c7833f81ade0da703610d93914ec0aa702e1a1814184e85fd02b2015800ca4b33b456fa16b844b411d91ffcab0846070309d1b1e8ce6068781a38ff0c2098104e13aa0a3c867102cf0cb054e9230dc13d983bb9abcc15510b728ffe42a50170d0bf8356842b60c278200ac4ac2dd417f1796c1001086a9724081b116759b1b3c5828ea14791ffcb57b44db026dc0a50052902930d6586c2c8531066f019c40ce0362d5b080fa78326ad83c0ed40779077b03bb81d5e0ee603b603b590caa874e474fa1d450db80dbf06e301bc01b7c0def03baa60e0166ccb720a3cb5ff4282814186c1e07915ab0b3309b0001f056c08b33046af21ac519cc0cee03390343c0d0cd7d608e497180343244f19844d585ab04ccc10d62b561067701a181ddc0ef603bcb5ef82cd07ec82392d7b04734100511dc8474423aa88f996341dc41d5ed7060b341d8a08008476422a81158945c2d380c4c160e0b341e720b343c3a0e721057655d32c153d98c371abd423b90a3c86f603828385c0e300e5e073301cd80e8a35cd5ae8811f10a347ea611dc851e447b814397c5c14790c9ab11d45b723298146c321b16af0dbe4b57b5568200211d9117e49ba1ffc860c03b501db90eda8ee603b603bdd6b4c847243baa16686b628dbf0392815e182641ce41d2e1057064b2325d655c0c4e031301dd92d9404601dbf0ffe430603b590b3c32c146df81bd80e300725072f039980e6c05781aaead31117ce5c820a3c89370533814c00ed40779077b01dc41ddc0eaf077301db01dac9064437a21bd91bde86dc06df837180e94073903a88d5f56ac2d5f26ac034111def21236661274906df839780e6cd5760a3c864c4326a3ff917ec05fd0329232fc3154b11d432aa295c16ce0626197d047647ff217f0208a90d5424084409a050ed6998d05b985572cc2114eccf16080288ee4c1c0cd0456e80474511f305286dba1b890db80dc603a501ce998fc25f80ed20400428ea14791ffc876a1a9ba27dc0a0a0506076b23bdd0cda33630f4a2cd0167700ce608b38355c1abc0aae59980106053fc14751ffc860c1a8822afc0af087244392a1b701b7e0e6f03a703a5c68220ef743368d4791abc86b04358a848d19cc06760677014999a3414756660885e10a9214a00a4c3512076b2cbc10b300ede57a5077699842cd8d9dc410010a3ab4b446af2357d0d6086b15091a33980ce806760677014a00a5205230293044dd0ce40d0f06b701af46680867d034601b240d0c06d003b6acc00171e308f077bad37522ce08e642392d3a1152c040d422b0ede8200211d90c988fff02b8215c50cc6091e047b22d7908a85b7208ec88ee476b21678658290c606df81bd81ccc34c40c1c0cd0456e80475423a211f1114e048a04938118c11ec8b6e53fe2168408224b320a3c85ba46dba1b890db80dc603a501ce820ae0b8e464b231b80c7218aa588ea1469676c1475693e852610b9a147569580ed642800ede82cf0cb051b7e06f6074f8d0600a3ab34113d9811d508e8a28e427e0ede828ea16e51ffc87745a3fa19b00cda05290b5623bdd67d60da646d3a19d00cec0d6f03600cc000b86b37a19a4a3b5910bc059e186e0d0fc668227b30f9a811d508e8a25d0eed051d42dca19311ffcb3ee42940148c226e876d5a16219c919ce867559dc233980ce8067605c7833fc0d060d7706c781b380dac0d6f06d38d17c1dee864945cb030fc3dc0309e68a20ed642cf0431865828dbf037b03a7c1d4e33ce02ab215240eeab4420eed3439442f0cbf0687e055442a481dd9165e274c46df81cd81d3e0ea71a210775822204898477219350b4ccad6154e077542b8216980b3405ac61fd047642dca19311ffc8aae4473214f0172e05cd0613a30380ca492c6267704005a07ad08122ce33760557215596680930b0673010350d0667361dac859e1960a36fc0dec0736074f8d04130708db7437121b701b8c074a039d0cc7c3baccf3047743bdd66ea0ed65a04a21782f5acbc211dc8aae42ab2cd240a74054919a021dd919cc0598036701dd565e0864942d3060e1187c0db746df21b701b7e0728039a01bd80b068b6e422c161499cc8cfac67d485ce6734cee20b72864c4326a3ff91dac859e1960a36fc0dec0736074f81d58679c055659a4815280a9205c350b021dd90d8086030304030380cec076e46d38cbbd122423b910bc334115ba011d108f8892705b7216983bac16e50ce486754677a33980cec067806c781b381b4e06c203242cc382e1ccdb42dcc10010a3a85b947ff213f4673833404673034981b1e0c2e48da018140b868d7f4361219d00cf00692067785dcc155c8556454b0103512de04180981339a0bb9b34999bc0ffe823b216e50c988ffe59bd0cd0119cc068303540355c1b1e0c2f461721814181c05c3436021b090cec067803448369c19de118d03292459c11cc8472432d07ab0234623da1ffcb376539ba2fdd096c459d9a4c16e566c63340467301a0c1abc336748b3a339d19de8674033c035bc0d84ccf6080088e64557220bc98b416e50c988ffe45bb0cd4919cc0d5e06c781b380c928c3f05cb01734184e8aae4607071ec8b3c19c822ce3349435821ac50cec0cee036481b41847c1001155ca1060aad0d6e19a021b240da03300611f059e4e0705b946b7035f86600170e2658309e0b728ffe43392339d19de8ce6033a019e00d6a0d6f036133208200216e5155c8556453b029dd97fc3ff9425a85fd032623ff90ceaa7fe508da19d80c0885be6600c59a0b34105765910c2f42fe017f4fe4c35790d6086b14673019d819dc0d7e036901b240da006485980a16e50c988ffe42ed0315c42e2309e0800916705572155914ec0a770985840d984785c399700ffe854b32fd95ba2ff082a5103582dd21bd10dec86dc06df81c040e7210570fa6a263909505f024d7211f256e8bfae0a3c8b5f051b031bc33542d39092419d80d92cb7a0b74b08142fa017582aec36fc220c88f7192531298302815282b8cbf5c7ff4cb6c28f4c33c23ac28398214add17954c17c5b7c349c2d1444c208008d7e4361233980cf00d2606af033bc09828556515697019894847c864b2cb1464bc3259657e325e08b0c14a0b74864d4637818e57ffc36f830709d320b74864d462701898171c8c6e0cab040042b2a2b39082c110216dc85b005af811f10caa98120313112282dd21ce41d2e0c96464ba18e482c411d90a3a8d7e4360233980cec06a8034484634a054193564348ca6652b047647ff242e8185c88f646c7a112887ac23b90a3c8ffe43bc01dc00ef40ee7475701da46440324a42ba02bbc0ee8b25042fe8ca084e9205f564ef051e4326a295c146c0ccf1109a36fc0e0a070803a083a7d917c14d10a14050e0244014750c9a8ffe53d989d311b7e0dd603828385c0e6c0e9f02648aaec16dc8c96433401d290e98aa40036e01b840edc8e6f0381818203e9a898e430b2bfec1b1e86ca476fa339819dc051225ef064c432921b550cf00d1608c6b23e8477214792ecc302946df81c601ccc07360872a2dbd09100b5f5f17051e457789d244e988dbf06eb01c140e100e17039b01d041d3e322c452b828d8459084ca1374076d8477214790c9a853442850143809101442026482db90edc86685481051e489ba1db54e920a36028705348326a3b9d4e9227b313a62c8100bea0dbf064ba3a7c628219560c988c9e064f81940197e064e18c20c6250ae80ee6075731ff83a521d310db806e10737b16b87ff23b5c0ee40ee743b482bbc0ee88c0e18c10193563aa317c428f216a8143e31d1029a211d90a3c8ffe42fa8c6f513ac0a2f10d8a44dc0edc8dbf06172c3904d9a8e66039b090491b1e88f642c2033981adc06cc036c8c32831ac19350bd0317b18df065582dd238b91c5e8718438ca1b700dbc0dbf06e301cc41cde0ea6074b8884d1cdc27d105b722e390c722d9a634605ba53a489ecc628026f3064b2325d627c862606df839980e6c30b05209216280c720b8e4737a1db50db80701038d038f8131e8ab744a78a8f90d8a9d244f660dbf073301cd848248c76064b21d290e9886dc0370839bc0e06c5a608ec8d7f4360219d00cec06990344834b811ec84c8022504d59894a36fc0e400ee618148ee787730c5e50a22051e4326a9d240a688a1f032aa1d3961b43a7e62ec274d625310c90b71057418b221d291d2e874c436e036fc0dc20db7073781c600e06105718a027d355ff6263a0b8685fc21ab07720326ac4f91b7e0e9f07538c2c10caa85ac62b3051d58ab0ffe876b849ac62a6c5320a50118d4b658c2e82f405b6d192c8d7f462b019d00db41996628c8ce6036c8199518ac31410c950ffe46c78309d17ec1eeb4313077583a528b0189ec1c09868410050a3c85ba4326a1d290e9886dc037081c501cde074e038181955131c898f450f814d10a3884b9025d2ff78c1a064d827109be8477214791ffc860c037b0385c0e8a047c4305014684d7cc3ec28f41d290e9a86dc06e3036dc0de80de745470476428ea285811ec85ae132aa117461ac863161f30476428ea16e50c5a0c8e5333823d9142c09be03122c2a5302e8b76045f04b685b721cd14e8e1cda6160851a31550400428ea3ff9231a045d052b212450890040d5849a129408ac09c6046f221980828054d05cf22b7d0bf8157a124e2d9a1ffc8d0f5861a33980bf860d60c640ffe460727c2837a21bd90db80dbf61a50aef608516cd0edb05b946bf0170d0c62a01a0e02074a039ca6fa847727db008b011f20edc84dd0a3d05b942d709955089405dc15cd2703184b047482dca3ff91a1e86894673019d81b1e06c03f15051e4b4030b086df836f8c1c423b9169c0b6e42d8011f108b02b68512f08ee4326a1bd80e6c0e9f023e25a605b7414750b728ffe43168289c13ce86a246730363c0d9c0c2f45cb0c8e828ea4145142e06c84bf6816e56120273a11dc84640890a1b1834881a88096c13ca0b9c13a20b72864c47ff219210c928b960e3d21980613cc1bc28ec1298de84c20828f416010b12239e09bc1dfa080285ba46df01c080e40073905c725e9d0be4055c454f82f380820841e098d051d43be2c1b960d68a4f6063051d446fa2938238c3ff90d0686854343233980cec0cee06bf01b240d629ba60a3a8503609f08ee580d864d8200a23b944862213510e836fc08e88475437b0116008b2047c42318410854f8410898e083f49a4cc02c64bc23b90c9a86f6039b03a7c21ca8b6f45a702d3d80ccc0b011dc97700bb30c0a508ea847446df81bd80e6c10e545b7a1218124e11f20a9c0a9e05c721514208414750a5416ac436924c10f7cc100510de043a08210739074bb01385c7223b90c9a8e6f439ca1b701b7e0734037b03a7c21ca8b6f42d4816a021cc11f22d862e3a094404a30206a12c02e1c16e960162213464ba15710aba85e502ea0b8e8b7d85ba82e685c382002217c086410361ffca73742fea12d82dd219350c74063805c72189432ac3c7d164c1fa6080285ba44bb825d846e62e3a3ede110646df81bc808ea9f7f3eb72f2a0b7c8bfac77bc7ac17a5c2ebc5c7414751ffc866d03baabf901dae17b15f8b08ee50f18bf190de086f2436e036fc0de80725039b0441908f885b03f5f0c2f4617217f535f419311ffc8d8f4364233980ce806d206d7019490bfaa68a1f8e85910fe507e242c887f188248401828ea3ff90ef42f5517d1a13705f6e077017dd21e2042e61f8a5e9e0784152407ba8200216e50c988ffe429b029b81f2c07da03ea21551417c8d5e435821ac519cc0676067701b480d9206d0303b040042dca3b9d5f188536053703e580fb4055446af21ac519cc0cee06b701b480da006494324219310f7086201439a198432941dc17c54b3b429a4bd3d0a3a8ffe44db8148011dc913743b6abddc08f89f6c4fd0836fc0e0a0e17039281cd80e8a1fad220d040142dd21bd10dec86dc06df81bc00e020dbe039c811d508e88459045b810412040083f04670215c1dbe87764261a5ed518be04a8036722e3919cc0baf034881a88fdc419490bfa062029a9051d4293014041edc26ba43dc0100142e6840354750f7f5794040097a4215257a1419310c9286484f85a18800c584cc2080085b947ff21b390da08ce60677035f819ee06b102aa2155914ee0a76021aa170d0844062e0302931582108108827ac17f535ac2e3c5c74188464741da40ef4bc8a3e1a273e0b748702039c8613950f07af25e00110646df836f80dda0ddf037901c780e400475423a2bc2d080288ee422c87db00820847c421601bd1156c86dc02bf1eee845b21005081c041d0bd382ad90aa4846504678897535765e22080288ee42ba02bbc59d80475423a222dc5ddc84650467011f10dec8dbf06df08d2c208419490c5a323a5c2aae7457550bb3c3e902ed30200a23b90a3c864d575c2249808c626825349214d10cba0e2e4717a1b700dbc0db706e701bb008209f4c020e04d084772147908c80a2f25cd051e452b8100511dcaebc175c2249c08c62ead436e036dc0de80410420e061391b7e0718072f01cd911f423b908c804b80c30847c8200a23b908f886f4437aa1b700dbc0dd706ef022d9081c11aa0e5a0734590305fd196d0401422c8ba5508c62dfe4208215f81b6e86dd437121b700dbc0dc60380838f80e3a073a02dd2a1e0171c855250c9040144772147908f886f4437aa1bd91bdc8def436e01b781b7e06e106e301c041c5c073406ef038580e640dbe081001c180ea20410532a010a45cec113a0a690ce603620bbe828f2b988326c23b90a3c864d57302b83858b2047c437a21bd51bde86dc036f037181c5c0734039901d440a688a36167697cc8477216e90c9a8ffe43060b8ed124e092602490b9195a7a0b6e439a21cd50db806de038201c280e8607120264826b90a2084d942f203298305414790b74864d47ff218300a68a6824717232980db807043e6104014477214791ffc860c023e21bd10dea8dee436e01b780dc20701071701cb40e6806ea06ef038580e2a073203a201c1809922e1b029a228bc146c046a421489ad150f0182a0a3c864d452b8b06c548096a416dd051e489b81dc81dae2d37452b8b7ed6b1c19355c0e9f6c56ff236fc0cbc0e260a2108ee423e21bd10dea86dc036f01c440e6807325aa508ee44938867cfb6423b90a3c8a1e16d2211645bb82df1023e27db11b7e9ae6080285ba437a21bd91bdc86dc06df81b841c7c072803a3036f81c9c07390208215e808582b8b055ba2bfd0ba018a2080288ee4326a2d9c0afc2dbf023e21bd10dea86f646f7a1b700dbc0dbf06e3038f80e88074903aa836f82040075102082195508582daa055ba19a9223c31fa080285ba42320118c3ed8841046df836dd0dba874503ab062a90db806de071f01d245b54066a463f21794223c2ade0b748ffe430603059223c0bc7156f04014477216e91ffc860c16c32b06d0e5a872e472f2397d0db806de06df81b840de80704038e038fc0dda06e8038481d0808f884ca045b27d3008c6041c020ead6c8200a23b90b748ffe43060b5a1124e0463135ca2db91b7e0734439aa36f80e3c0720036e01b7808208704070781d000834041c020e81328133c860142e202e7d606c23b908f886f4436e0375d35e423b90c9aad4e023e21bd10dea86dc036f01c440e5a073403990b54858360b6e45b323298288419350a208ca605a716c284772249c08c62d454fb6236fc1c4c07360be585108200ab4f416dc8734439b21b701b7e0db75a53064d432f0b06d0a20873046e30e278200a23b90a3c9f481694014d11c5c8718436e036fc1b6e06f4023e2118c4640104211dc864d42888249808f886f4437aa37b91bde86dc036f01b841b8c06e606eb81cd01cfe0732038301d4409942ced05b72168456ec07ae07ab09af1169c06554b09032fc1ebc851d47ff219b4549aacfe56800aff07abc1475142e1ea61ffc877455fe217f4185e8d8f4364233980ce8069c0351036b8196c86450310019083a8c1eda4494193611dc86f04378a1bc91bcc86dc036f036fc0dc20db7037481bd01bec0704038501c301c3c071c0393039581cde074303a401d380ea80dce070781c480e52072e073b81d001d1c0718039b01c0c0e42047c566203b5d644c10050b74864d4232816c016dcac94562ca2d382fb0065550f5ab2912f840410422c8151059580b8e4ff0244d4088cacaa42e8098f888f0153855bc16e9171c9fe04255013300be82eba080285ba426501135081c22fe454f0111418ee058d45c722bd8156e85d105cf82678288414790c9a857913252b06c16ae858d429a232980a9c05180c7d051e42bd0b13c58c62c80428d07ea40a68ac1b16dd051e4326a13280ee42c701341214d14d248518032e8ade80f5c2c43428ea3d7913fc1eaa0a3c8a57160d82db90b6204e00bdd01de00a3aac4356132140413fc1eda0a3a851e43b90b16514ae2c5743e803e99576c85011edd268245a72692828f2142814ae0778028eab10d149e2c1a1def051e4326a44dd0eda851a0fd485f083154853445b7232985852b06e0802851e42dd21935570c850a052b8aed858462c26432f02d9c583686555614a118c092c8f5e442b0ae2c156e84e0088f0af1c171c85d00b050401420821165609c14794d728a1e1ebd051d428f23ff90cda2c1a160d89ae5143c1eb2446419360c9aabf315fb819554d728cbf02d0ac0c82a2016090c5085ba42e2017400aa42ade0ee885ba47ff2aff10bfa0c2f46c7a1b2119cc067406d7032d9187c1c7a42c122ebd440c19311ffc8652436928678fdbc19350cb8065e0b0314020d95040142dd2193508b204e002082118c578e05104653019580cb8065e0bdd02db915fe85ac0fd48150c171c8baf15ed8af3057a21f9a0a3a864c55ea27edc0ca48a27028a8f5f828ea1f150a241ec61ffcabcc03e2a1ec518bea47a0c989fb7032927bb44d7c994a0802851e47ff21830143c18aa4c24a9ae50b620897042b010a80afc0ab744f78447818fc915a08028476428ea19311ffc8a0f028483e991f3c87cd433687ca00f9c8f564c552ae710b62045902082118c092c888e044b85b5c0f6091b8185d051e450f0ae2c080285ba42c1230f80c508c8e42e20174018ac0c5f055ba1f090aa4842c4bc905ba42a2015600a86278c171d08ee428f219354d0485345349212542fb0051a032e813280f588401537821339106c11164de097a4088b08ee428ea3ff911ee2a74466b819b00cda052505278aa1956c83bde11dc848502440243957fcabd00ef02b6007572b3a820022058102e0789082a23bfd0da48da74673019d81a7e06c00477216e50b749bd04f5ba30f80b9c05c345d782e39568c04754457812153ba41bc10de286f246f3a1b700dbc0dbf06e301d381d4c073603a6ab38959789cec23ac16e90c9aa7c1032522e39557610b2140607bac32ac23b90b7488a704578121808b0048513ba02e39175e07ce0326219350fda065243692369d19cc0676069f819d40d800f775588a30f821c4a7c146df88b21194c9996080085b94275212701f5e05c3425281035107e9ff208ec864c4329236990daa8674033c034781a2c7f8608ea86f1437921b781b7e06f9039b06048244ca0a4171c8639453108ee428f219351cde8738540b81b700dbc06f0071701cd00e64224e08eb0aef156a239bd0e708739439d21b700dbc0dbf06e301bc01c5c072d039a01cc80dec06e2023aa896423a41479555a86f04378a1bc91bcc8de75121a1b700dbc0dbf0370837180e62074e037c838d80e300736039081d34557605345542222bd55ac23b90a3c864d42440287c2d322dba11dc864d42430121416dca2c846670a06d209423b90b748475423a222bc090c0458024289dd0171c85f0154da1b700e340e3e03a502a3c4de2325a0802864d46db81bd00e62225d02082215c08582a8d05b722d990cd00cce4e470735439b21b781b7e0e36039002a3c55bc3ffc4e7a3fda0802851e42dd2193514ae0ccf032aa9bcc171ca7c142f2817c00c4c0cb7055ba9bd0244c23b90a3c864d5519212140910050e050f811d50de086f14379237991bce86dc036f036fc0dc20dc60393039bc0e9c06f9071b01ca41d1c0736038181d340caaaa434326aa91d30240b6e42bd0333844862a240f59077e07af21ea50a3a85010fe0a6d087ff87ad87ff21ae93f7c35da1ffe2a3f4c0907ad8fcd840187ff815e80f5aa6a8551987ac83c401e290a3a8784477fa14050cd47d442dd49be948dc9fe4544222c143baa1160169e0475437821bc90db80dbf039881cd848248b220b00858142a18628828f2a05c5222298c44670233c53e229f6029a28b050c9aa9fb4457811d50de286f2436f036fc0df20729039b0a7fd540c85aa05a781955199ea7a60802848945b7220dc162e058902c029e98326aa6b5531c0ccf0cab064d54310a3890caa85aa520d07185430236fc115e06f208eb07244392a1b701b7e0db7037a01bc844ba11d630188aef14e5819351ffc860c032aaa3890b5408af023aa1bc50de48de6436f036fc0dc206f903a003a381d4c073603908122516dc8442058b0a1a40c040629197d051e4326a3298146c28624457811d50de086f246f321b701b7e06e106ff01c981cac22c8438185ae90a9c0aaf025f098e83b4811d92800888f11ed064c47ff21949266861ce0c9aa9a146530a189115e04754379236fc4582a2c845a7877583100cb68326a3ffc0caaa8e24457811d50de286f246f321b781b7e06e1037c81ca41d4c072503818a63852343f5a4d6085aa2d6f051e4326a3ff90c180474437821bc50de48de6436e01b781b7e06e1037481c100e14070c038a01c981cac0748037c838d80e520e8e075301c600e4a0736038181c840a6885111160a9ac10ae8294414af8195551c485aa045781225088629590af1064d4653019a44590858e45a785798200a16e90c9a86555471216a8081c08af022601225106e0442041b01324528a2869055ba2e390bc40bbf51370aaf131f040142dd219351ffc860c062b0333c0caa865602d502db90b58058802c50a4b9115e04894221820dc0af08ab7543498719486016e9523607ce07eb81fb451ca851d428f216e91ffc85c4031f228bc0f6489b70304019314d823ffa08b07e56080285ba4326a195551c48b560244aa25c106c5a1e0e9ca210436e023380de011d20b5428f01483011d10de29ef152070401446702c5d3e0410050b7486f04378a37994d6086dc036f01b8415de0db7071b01c8408208a9e143482e39151e05e0156f05ba422c011d50de28de6436f01b840e520ea603818a25c171c85e002f3098e8200a193550f80474437821bc50de48de6436e01b781b7e06e106db81b940dd20704038501c300e280722072b01cc40e86074e037c81bf40e460729075301c940e0607210208219550b748fff14478a2d41fac845805ab0a25c171c855002d90b1f82dd23ff90c1805aa13582a2a009128458141121540171c913e143185788200a23b91ffc860c02420a2540992289814112154010ac042d0305013600a3884e048b51f98489f0313c2c1c3ff90c1804440af10ffe43028152856fc2a7850448b1f45ab0a2090a3c8a2f1160a16e950d20b8e4227012f42174a20028e4150c5c7416e90b64a869143c0b8e8200a23380820a1e30eeb04ba205105b94326218640c34323a080085b9432623ff914dc0a6f07cb01f680fb81ee015bf05ba489f02add0ba00b9f3dd705f4156f0bfe2dab064d4667a85d8200a38b9204c1c620a3c864d5425811d10de086f2436e036fc0e4c0e56038c01cd80a68866902c7215e545828b4f16dd0401447723ffc119c041046dba878c0db8283c437801cd0162c0475424302db87eb410050a3c864d541121b700de00e2e023a214d1119c0669020821b750dc0a1e3036f01b841cae0e4f2d71040143a521d350db80dc606db8379c811410051b6e0726072b010410af208ce163d05ba431c89cbc501c2e3a1cde8739439d21b701b7e0dc6037801bd80dc48a8e0c4a276c0c95051e4326a1bc9450c8dbf066790f882dca19310d4406d2036c813d50ca48bb70ccb05b94b9d0ffe8200a104144009d124e7c851e53e6222bc08ea86f04378a1bc91bce86dc036f036fc1b8c0731073781d380df20ea6038c01c940e6c074d029a29ac14fae864d465309d7518dc22c85121816a41ffc860c0af105ba4326a19550b5427d113e78b8e8312842c865f490490c7222432d6f064d53ba09f19194c275d463726a593c3a9e9d4f5a85aa4f7b05ad4ca510de0b75041045b7243206dbc9ed5119c10c602f889e3116dc86e107338b668200a10411b6e86e2436e037180e02074a4e7f064d538f2195508b0074e50d304758200a193508e886f043792379d0db80dbf06e3036dc0e4c0e56039881d380e6c074d0208219550b540b6e45b3218e44f1c864a43130579831c8154058f410050dc007030208212f04c7416e9171ca7144737a1ce10e72873a42d501b700dbc0dbf06e301bc00e680732037b01b8808eaa65608e905ba42e209d744e28862502d509db04cca192a4e5e10b2065f25b040ea48ea64753a1b700dbc0dbf037a01d200de22637139884758477214790c9a8ca61336a333c199c0534438c21c651b7e0dc60379039b808ea848616dd0dbf038101ce539a414d11c5c8718436e036fc1cde9cd61b6e86e2436e037180e02073a4df50fff1382211607eb437991bce86e106e326fc832629ccc7ff41c081d2e9bea0ceaa0da42370474512e8c7f8200a1d290e9a86dc06e3036dc0e900de70208211d1119c046618ff05f0064b22f3d0e9486dc0e7b05ba4326a19554e28874e474fa17100db80dbf03a317b28200a19350caa874e474f23a7d0db806de06df81bc00e920dbe08100870908e8a1d418ff04754378237991bce86dc0370837181cde070303a6816e920ae21a5064b226390bcc2e3a106e2a3e0c4a0be6192f05e5156f05ba4326a3ff90c18099f4266a1974bc5c84b8617c23b90b748ffe4306016a8121e26e04bc584cd8477214790c9a85aa048781955133e8a36099505b94326235f80da406d9094705c383100188535ac19250c9086214c9d0476432623ff94d7c0c2e46c7a33981a1e06d2036c823d94cce194a185ca65209d28d8f832627fb07ff48d2c45b417d0b21c90e828ec19350e6c0e9f08730b6e903821d88200a119810ae04d80a39064d437821bc920be86dc06df819a40e9c60ce11dc84850244178a847729a611b7e22c8424302d3c08ea86f146f3a1b781b8c0e8e03a69f2d837903a3c1d2e0475531e864a85af8b6e8477214794d108dbf0379011d1124c0927029a25ebc5b7423b90a3c8718039b014d1092a2dba11dc851e4878099c51b7e06f20fb6011d1124c05344717a1c650dbc0dc60397039b816ae2dba0a3c864d438c03a7cc4c423b94384a28606df811d5090c8b220a3a85164cab08ee43a523a5d0e9a86dc06df837181b6e06f4039881cd81bce0475423a2121844ba5b0a0b5c19960802885708d50ffe4617219952d50363e18ac1f83111401de531e423b908e886f0436e01bd00e4c0e56023e215e40b60163a0b60058e457b8b6e822c062a828f295bd0a5a0a5f12c1a635823aa97cc23a423b90a3c864d47ff8987d167e05a003fa293400ce20fef51dd03e394c44862e07efa233c08e8a1a70b1d051d50ec214043dec10050a3c85ba47ff8983d127e04a003d0a19c420148f4f474f28ee80dbc0794470f84f8828f2972c4bde8671066f040290e9c8e9e474fa1d450db806de06df837180de00e1f03a4836f80e1a0def023aa11d144ba25f3077ba8ee84be4862e0f8d25d111dd051d50ec214052c5c14751ffe25df07fb28ee81f1ea45347ff818b80fe088cf023a21bc10db8070c070f13b2828f2193519be066e032aa1d391d3e86dc06df81bc00e020dbe039c8974023a4899c81043ffc0f5a84014fa6a415cfc143ffc4b8a24de428f219c4166c3f7a0a3c85b9432008ee84b5285da02ee018b8417c25aa466f040290b3a0598074f23a7d0fc0876303e321b781b7e0556470f81d241b7c070d10a7258a87ffa4d9828ea16e50c988ffe47ff8170d43b08d7e46bfa140419cc067406c781b34185c8660031b216100f7c851e466f040291d3c8e9f436f036fc1c3e074906df01c340f6c8401427001ea5314a97ba04bb05e8c208414790b74864d47ff818780ff4867103ff28ee80f92a57542cc03f9949641f024a98862e07f32233c08e8969609f305b942dd219310c9a8ffe47ff893890b8c061e032a03b380ff4a26c1272894694a9205c346bf233981b1e0c2f4617219800ca485fd07e7a2bbc4a9807fe4fb8a3a5d3ede8dbf02d481cd82dc4147543b085010f8104764477214790b728ffe42ed01774185c8d8f46730343c0d3025270fb881ff94774062e03e4a3f99119e0474437821b700de80e1e027ca14440a300a2f023e21ed108fa04d6422508f68200a23b90e94874d436e037181b6e06f406f3811d508e8a25d12820fe68200a23b90fc8a152432007dc50e94874c43a6a1b700dc20dc606db81bd00e060de7023aa11d1114e225d07f32940918cc23d60f930401428ea16e50c988ffe42e1a89e11afca2151133033980ca48d1f0693034fc1abc0d8f0617a30b9195c065a115881f0109f804ea425081299098684113f01059d02cf085cc3f2493251ffe24d7126e03fd9166e3f5a1ffe2455431701fc10b2c3f5a0b3a059802cf090e542e607e0525907ba87ff81fd10b30059e07efa3fbd49641ef611dc864d47ff892b9167c0b3f079f81fd116dc873646df81bc81d2e0474525803e39119e0fdf43dea92c81fdea27845d7a1c2828ea14050ebc8ee845483fbe080285ba432629161127e04a0040f091d40f28a3ba110a819490cac249c023a237990dc207032da908ee42dca19351ffca48502e1a87c91afc858406730363c185c86030b6a21c050db806ee03a701d5008d4865544930249c335423b918cc079e423285b510e028703436e01b840de80de6023e211d508b01e7211ec8a26202d051e43262193513ac245a446781e7948ba22784318019490cac2463027c214640caa874e436e1ef7870f21c410db80dbf037808d4023ac147543ae85011e4f04744b4b04fa917009145160c3058cf6414751ffe21d8428087be82dca19311ffca3b802e1a35f91afe86c14673019d019dc0d3f06c781b341a7c0c2e43018198048702439428ea85cc43b085010f7521730fcb051d43262193548200474437821bc90db80dbf037a01c301c3c073103a701d500e6c23bb113c218d90b08065250ec219580a02065543db223b90a3ca418028c811f10b62892611dc851e4326a23dc482423090cab064d465316ce84772193147a2a3e944eb08ee843e4865242c2089980cac07e8457788fec47f8047c44930249c33d890c816df04581fbd08ee428f23ff90dea8def488da1b781b8c0a5706ef038580eaa07510304089250f6a89270bf6046a828ea193144f089bf0329287610cac050111ea08f650de886f6436e036fc0e020739478d0401447721ed908c8046644b50dbe46df88d403db411d50de08de6436e01b841b6e0e6f038188eec44f089bf028ea16e90c98865250ec28bf00a020b8e42f90263912ee1eda1dee851d44ff21e48200a23b90b7285ba4326219351ffc8baf02ed030b91b1e86c84673019d00d3806a010b988d890c620c66062f019490fca8fe7432b08e1508ca08ce11b90884008ea8655437821bc50de48b5f036e01b781b7e0db7037a039bc1b8e07360208211f1171c8b6e425481514121e20fa080285ba4326a11d10de08de6436e01b841b6e0e56073781d380e060b8e432aa17d045fc098f425484108200a23b90c9a8465046708d2c44200410432aa36dd1b7c8b5f036e036fc0e6806f6462109bf0326285cc467607e543e528d2408ea84744467811901fce863003292195846a08dbf11a590208326a1bd80e300e9f118786558200a8ca4477410050b7486f046f321b700dc20db7073781c0c171c85f404c7a26390952403e0b74864c43170315c0ca486561179a8c214662230608e90401447728c7c464c07c64233011900820841c045784484c274100544ba88ce037b210411b7e041c309d08ee4326a36dd1b7c86dc06df838b80e6806f6074f81955461e07c645af811942e422dba11dc851e42320146408f884850a690519276505ba423aa1bc11bcc86dc0370836dc1cde0703117e0b8e85af82a7858fc10050be8098f44c721284095217e80208225d83db410050a3c864d43e221f81119e0474437821b701c3c071c072b01d380caa8b5f028c82c7d13ec842d0aa30640032628a5d442a0652432b08aa44542a2c1515f28b50453c11d2080288ee442b8118c08f88486024288b211b7e0702039c8415c4c7414790c9a8718039b03a7c0a6890f116dd0fff1ddf06dc073790578200a16e944000c964325217400be21057513f839bd082086dc03a3229f828ea13f42ee61fc742002219c155c8418098506f4437b21b701b7e074a115021c2823aa897423a48a7823ac17c464b4116431541bc11bce86dc06e3039bc0e9a1057192d227845d7887091b7e06f6113f88a1808ea84744200a8a2c4514104208cc3b7e11dc88af023e2119076fc16e90de08de7436e037181cde074d437f05ba46dba1b890db80dc603a501ce90dfc16e50c988ffe42e1a35f91afe8ce6033a0363c0d9a0c2e4330063482dca33bd4236867802ed16e28232220182dca19311ffca2150633019490b8685fd0b4b8d7e8200a23b9119c880e44021042080288ee428f21935443e8aef111f0104108c608ce023e21218090a0b6e429a219a45b3419310c9a86030330019a82180194a1bcea23146e3017c00e9a325a11dc851e4326a11d508e884590457811f1124c0927029a22db90cbc2d5e0b7486f046f3a1b701b8c0e6f03a682e3917cc325a0b728ffe43692369d19cc067606c781b002f9430ba11dc977043a705ba46dba1b890db80dc603a501ce82df6325a0c64063143e50e9710e1217c064b4100511dc874e474fa1d450db80dbf06e301bc01b7c0def023aa11d1082084650457847c8200a1d290e98874d436e01b841b8c0db7073781c0c1bce04104fa6a107023ac16e50c988ffe42e1a87a11afc866030e508ee437a05850868416e50b868c6749c10d7f862f21d88477236dd1b7c86dc06df81bc00dec0475423a2116008ca11f2433819320c5c062c42e121a90a3b08ce082104754872a1218883423b90a3c864d437b01bf00e300736074f81955146c0b5f0865014d1302411f20b748739074b82e39192c85d00c9506dc1cdf05a602a0016e10e688735436e01b780e44072325c10c0e42e305ba438101ce41d2e21a5082b82e390c74325a09ec8a3f09e90e56436e06f082dd27d3520ae05d5192f051d427f04f288738b6e86730363cfdcc85c10c9c85d60c98a19110b82193842ea9fc10324a188477fc2d3865f416e50c988ffe45bb081c142f885fd0657019251b3c8d9f4368219d00cec0cee035601b240d620c2e453f82ed82aa43ff9185e86c9433b0367c0c9286201dff05b950330ffe87572152909b214c82fe8652900b202086d3865287ff28581181c216602dca5a150aaca0fd40130549108a21475400ea13604ff20208200216e51ffca0be108d830b9155c855646c7a2a5819cc040d46bf014f02e1c1de108c410010aa884143fd5051d4280a0b482dca19311ffca142105f030b90aac86c84364a1771062416e50c988ffe45db017680c080556432921ac5195c0cee0368064687ff21b491b4e8ce6033b035781b1e06c00fe60c2e87ff219c90cea8ce6033b0363c2ea230be1b4e06c23f0f0a1e197d0d5e4358282f919cc067606bf01b480d927e1e1ffc8672506f0675905b0841442283bde0a94170e0800851d42dca3ff90cda0c2f4b42a4d251b1e8ce60339035f80a9405c3429e16a5828ea16e50c988ffe506c03bdd0cda20f642dca3ff917ee0b9705cb02ab93fee82fa0b868d7e4360233980cec0d5e06c7836580d9c0da702ab230b941ca864e0c45a27f80a92801e0a3a864c432927b7d0cc00501031206468673019d81b1e0da7416f067606d39ee082dca19311ffca0c64307018100bb40bb602ab235790d628ce6067701b480da0065246570191877bc82f80a94155a0ce8067606cb8367c0c8c9eb33fdb0ffe46af21ac119cc0676036901b242d5830ba40180ef74200214750b72864c47ff219b440dc8b76094c081c10c9c18890c45a33980d2a069806a7035b80d7a209045db017680c908d9e46cfa1b410ce80676067701ab00d9206b10617a15510bfa041414ff040042dca3ff9185c86c94365219d819dc06b006cf835580c9085dc03170177418bc0554420a0103508402076423b2132009a80a2e42480ae6823b214751ffe0a564573212305af43ff924f07cc60b72864c47ff280584040864e0c428818c0b869edf0c390d7e82dca4c7040bc8b960fe086498200219311ffc8c2f49288363d0d9086c9436525dcc19cc0674033b033b80cfc0691034a81a600d640d6e06bf01a980d6c06bc03580367c1aac1efe02aa21921084606600330818b4081a896e0209080b540600acf02af015c93d440476444b223bc286c11d91ffe04820b4b0476428ea3ffc14ac84c8086c880880ae4855e4567a11f82d2c11d9122e225a0b72864c43292622d19cc0d7e0e3d0170d0c92912720a305b947ff21b491b4e8ce6033b0363c0d9c06c008e28c2f828ea3bdd0a023b7a0b86912a1abd05b9432627ff00b868d7f4360219d00cec06cd06d3818d8ff7416e51ffc8bf705cb04e18323419311abc86b14673033b80da406d0032921980323445f0323432b831241814181c7f3608008ffe46172363d19cc067206b701035084015c6092223da0802851e42dd211d50de086f1437921b700dbc0dbf06db839bc1b8e0712038c01041171c8534489a883e8fdb865282dca2ab92dbc155a0b8686040ca505b945572155914fe8bb608958d5787ff21b391b3e8ce6033b035f80da406c93f110605185d04b609eb05b947ff21b491b4e8ce6033b0363c0d80442e1ffc860c3f550ffe430607ea43f382dba11dc85ba47ff218300b6204940c5501324c3fc23b90a3c84950bec214687b3416982bc41365135e842a089905ba45c722558899c10050b74858142c0217503f180489441b815a4547419350cb818a20b868604185d0c2e42dca19311ffc8c0e2f8d05050a3d098e44a78215c208423b93ed8047c437a237bd0db80dc6039a01d440b708b6f4f9c864d82d3015182c0416e93ecc193611dc874a4fb211078200a36f80de40474423aa118c823430dc0c38192a11dc8e9743a6a36fc1b8c073606f382dbd124e11d20802910646df81bb40de40702039c811d5116c841c3e9b064a464b2174031547ccc3294415c4c7c1005083408b642d304458477214791c1c8e0f436e01b780de806f10717811f12f5811d20a3c9f3a028287918283051e85a702bf80caa8cce0c9505490f9917fc82fe8c2f8b6805548f6f8c2e826481c280e8661fe0c54192a0a3c864d4517818e0c53416e51ffc86ce46cfa33980cec0d7e0364830bd185c85fc2ea507e542cd0fbf82cc816707ef410010a3a8ffe450b818800c928c8f45ef02f5c18be09bf0bf4213a1105c129a0b729f060324a19210c42449a0b729efb1ffd062d022e8323d08e084e413cf0827094d05b947ff2658d17ae05e90b871dd10ef9091f0ccb07012da904004995a11c930e084562d4f06de1d4d054002d3056a839a05b88316018b43e341479143e62c60c989ee61ffd041108211edf4310819250d9c8ce6036903038329416e50c989ed4032921b491b4e8ce6033b01b380d8017ca0c9105b9432623ff90c08066002e1a7ac4324414750c988ffe434c01b480ca48c0f028a84d5823b21475231a0a56428901450137e08f6422a84e882540b8e831686658326235f80da46af208008476444f01140274414750a021922224835fa08ec864c428409bf831004ea823b21475122c4a320b728d0e48cc219e00bb406d10c9106950264187682dca19311ffc86834342a343919cc0676033c035f80d9206d10d5986488200214750a3c85b94326214b035bc9e1143ae81e040fb404050204016f416fe1e684290814900a50092f0497046351a1e86884344a345919cc0674033b019e00d9c0692034f01b540c9286484f36218b40ca486200f7107b844b7a26fc30f4590a0a3c9e65028207c3828ea19311ffc9e1f0f23019250d9c8d9e46cfa1b4119cc0674033b033b80d2206d206c701aa80d920cf704bf012d90a24143643dc240580ca48c0f0826a10d9312c185212fc051d432623ff90f7086200f13214483c5e06484367236791b3e8ce6033a019d80da40d8e036481949181e104d4c590614828ea19310c5a04f1032921b4919cc068303541ba48326212d9373206924324219d00c5a46ca0a3a864c47ff226dc09b804b64dcc81a490c928648433a01ee10c5a0da625c3051d42dca3ff93a8206494367236791b3e86d04368a33980ce806760677019e00ce4067e068781a440d2a069c0359035b80d7a0d7e036901b640d1806a0035e01b0c1b1c06aa0364833dc1a1c1de543b301e2016fc169248c6826dc09b86e660a3c9dc70ee687744137e1dde0d5e9dda828ea3ff9136e04dc362f04004ee906d99362e97f0422b057110844103639f8744208008476444f0227c238414750a481dc94de80eff84df84a688c6c16e51ffc9d450ebb22dd8176e095f02ef012c812ce1da7030a230b93b708eae231b0400428ea19311ffc9dac0206a7621104c047044ef029590cb459fa1ffc8eb64b3f2405913ae5ffe0800851d42940148c3b3a8402075b2273d09da1b4008e50400423b219311ffc8fff0206a7621104c0470422e8118011ec88960d5c276280ca48b5e032c85a34613c19310c9c761208ec932b4239211509684100108ec8ffe47ff8209808e0845d047b22258357085a342ba8309d0ac215c60a3a85b947ff2170d3adc89b7026e014a0dccc10010a3a864c47ff225f83aac118d0dcca12c4283a85120ae221050104c0b9e423822fdc099004f1032924769181e104d456b86658200211d90a3a864c421e010f4080c0eb6425b247680a24167d432924059142e046e09d509be13cf0400423b2227808a06b2208008476461f06e8838d69d22444f0227c08a007880e980eff8341a343919cc06780e3d21b44c58414750c9886200d78027390a4804704341a343919cc067806bf01b480da26af208009cd30e8da5a4938ec86c9421116898200273cc1d6c1cfc0e88246350d129759433b0108808645ab608009d0b4211021382dc0130a08009d02467303498203484320bba010352e9825be0800867203488103512de84322bf3040042dca1774253004b00324210350da084322e61040043100188435a2101a4211010c839d292980757040d8200211d90a3a85b943262170d1afe86c04361219d00cec067803490369c19de096f43292103526680515021e010f48e84257812be1c760e66a18800c426f3a0a3a9cb64290824bc125c1cc2467303498203484320757109d834e01a8838f489be03168192113ce86d04236973085b7a16e10b605c4a08008476428ea16e50c989c934201011e4394206484278818b413be1c7a467301a0c0d500470452b24cf80cb05f260a3a864c4367236791b3e8ce6033a019d838f486a6035501938144e050d14ad04004e45019210d9c86d04673033b80ce4069438db0400428ea193109e2062d04ef871e919cc06830354011c914ac8432032c010352d98194a0b72864c46bf01b48ce0c10010ecc169246c7a1b2519cc067603390349c081a843220351c28075b06d991dfe0f7e02dca7175231a8d0f467301b380c9085dd031699c98200216e5388a85dd0278818b438a2919e0258857e5283a882608e1040042dca193136e28c3f05cb01949248a8da64211019d00d2412da0a3a85b9432623ff90c9086ce46cf2367d19cc0674033b01b481b2e06aa0364870bd144e0512032926e65195c0bb70c29051d4326229590cb006524da8247503124100108ec851d42dca19311ffc8620031086ee435e01bce0df686fd9176e05dd093c04624250691980617219210d9c8d9e46cfa1b41362e8ce6033a019d819dc0966036901b641b1c06aa067b819490a2a0a564332a285809ca05fe4473211c115dc089f048f010d9080423da080085b942e1a35fd0ce80692025aa25b9084454fa0800851d42dca14840a481bd00deca33980d9c064842ee8170d1afe86c0433a019d80d24068904b7210188c6c100108ec8d0f0348846350878043d020304cbc25a41001377611da0b72864c47ff26b180ca4862d032421b391b3c8d9f4673019d00cec0d7e06c701b240b868bb70c599283844f011404e7414750a3c876603c405a490a080d8f4364a1b290f908ce6033b033b81a1e068506cf83558231a064844ef813c414ac84e508e1051d47ff226dc09b8052802900148c35d0077837230400436721b4519cc0678034883438361e12da0800847642dca193136ca8620061f832bc1d6c1b664db8819210d9c8d9e4368a33980ce8067803390343c0d3806a206bf01a301a1c09be02e1a279d12ce045d0206a6ae047b410010b7285dd02788170d1afc8d7f4673019d00d06069236a51b620a3d051e4d9c06d840a081eda080085b9432626d400ca486d246d3233980ce80683036701a480c9085dd0278812d9084411ca0b72862d032421b391b3c8ce6033a01a440d3806a206cb826f813ce88be025b22dd83124100108ec8ffe4206a10d90878043e02bb0571832626bc0364e06524d94218b40c9086d1433c03438365684ed0272047084e72229c08ac6c7e363a16e60b728da64d63019d0362e069203242177425ac16e5361a1b1703242658d0bba0d7f4ba584b5820021b390da28ce6033c01a441a1c04b44211021382394100108ec85b947ff218b40c9086ce4cc923398176e096702ef019c80d440d6e0206a279d0878043e03b0a11800ae2876342bb015d40ae80595075f250103b0419311a7e86a04673019d01afc06d206cf1abc8200211d9113c089f0228011c10d088eff433a01a804e74100108ec9ac7440b811400f10051e4d6483bfd0a0807804caf06b1882a419311a4c86944673033b81afc06d203681abc8bff8eff8bf80eff87571aaa82dca1b491b4e8ce6033b01b380d8006494c66064882820eb78cb18652886406f48324a675832446730200419250c909ab003292198018ae11c40c2905b9432623ff9195c0c3f0be50614828f216e50c98897e0282067550ef01a9203db21ee0137c869c434f234f919cc0676067701b381b4e06c10324a192118bc062d33830476428ea678c231a1a8044e301388142c0649447b21b390da28ce6033c01a701a1c09bf422e8470823b2147534888cbf0d26218b433d28a270324233981b3c86720351035f80db20674027aa1a300d4008b7022e822f808c008f64c382115409d4862103b9010010b728ffe4206a459c0b86841205d78181009068665498aa16840b58054803bb267b816dc8734436e039580e90063e163f07c304dfa1a711a7c8ce6067701b380d82658e0c989a3a04dfa1a710d3c8ce6033b01b381b4e12e10c930400423b214750b72864c47ff267a519cc0672034701a881afc06d20329219580c40064946cf2367d0da086d1433a019d819dc0678034001a800d780dae035501b2419ee06b10687013a908aa0456047b2289808ba1016427aa11c918ac0c5f062f068110a6c0a6e0204010d90aa88aee0309133b8200216e51ffc840d48b38170d08400bf709a7a124529a8933b42d6016840ac60c274301867b10db8073405b721dd90b2a0b2e1f7f064d43a701d50c25c1a0c0d9c064943242139009dc11c20c988d0f4344a345919cc0676033c01b380d3c06d50324a1921137e86203027051d4cb6214a00a40052303bc066bc33803b7a105e239a08a80483420908e682dca19310d128d16433b019e00d8006d508a005c3823b219312ffe06524369236990daa8ce6033a019e01a7e06a3068b0273908aa08f64bae0edf8200211d90c98864e0caf01f0c0f6c998943308315c3324196346bf235fd0d8086c24673019d00cec06780341834fc1a3c068906778273908aa04560cb388f682dca1b391b3c8ce6033a035f80d4005c3431089cf8200211d90b728ffe432421b391b3c86d14673019d00cf006720687835f80d8806a006870273d139c8621022a811580b8688f64206a181008b80bbe42118472832626568329c864e0caf0edf8206a117008e48420092305b94324a19210c420c570b87051d4513818b42062605e0a3a969243e423df91b1e86c84673019d0315c86a0050b011544e7410010a3a85b9432623ff932288ce603390343c0d440d7e0369046340ca497ff03db21ee0315c850c0c928170d18bc0648427a236791b3e86d1445f019d00cec06780206a1a300d920d0e022a0239908240483432c8181430a4100108ec8ffe461f82fdc0c92934f4a6a2367926388563047f819d0265686ac08b38105029f414750b72864c47ff21a0c1a7e06a803630363c0d9c06494324230f831d88c3f0bff8196031168cae03db21ee01eee8574094485ed40b8687bc4360216540cec068908c68295909e0047042bb015d4114e07ba4a020f76823b214750c98865246d32369d0da886d5433a019d819dc0678034c81a8c0d3c06c0069783458231a18bc047b263440f6c98bf450b01154201c295a319c04c809a098ca828ea1448c654188418bc170e08ec851d4c5e023d9317e98c0052b213c008e084551dbd18a31dbd051d4c35a28583db416e51ffc975c03e181ed90c4205c34944a1768185c967e1ffd05aa197d062d0c91070109870476468781a882eb823da0a3c864d438c03a7c307a14d20e1a071030f90476428ea28f8142c1817447b2339808ba068303670567023841955146e14d215dc17fa0c988ffe4687a345919cc067806c781b380daa1247185d064c4c1e0ffe832623ff90cb406582631064c47ff219880cc8064848938c2e826ca26b90bc8182a09c013e21aac295a231a846e0687a5fa44e7419310d3006d22fbb06d249960c2e82f00b8e823b21b3926568ce6022a9722828ea19310ca486d246d3233980ce806a806a7828b852b416e90de886f5437b21b700dbc0dbf0380838581c3e070d039c8130d09c004a804cb013e1171c8bc6135f05ba438101ce4b41c19a832ac19d0342414790c9a86f0437921b701b7e0df603a701c60092c853442d88287832ac363c0d9c0c2f465706498200a10e410dc10421b1e30be1d3e169821cb08ee428f236dd1b7c86dc06df838b821ca84880a69064c47ff234991a4e86944673019d819dc06d2036481b40185c8c2f4324a19210cc045f217ec0c3e197d064c435101b4813cc862d0ca508ee428f2193509100a1f0b4f0b6e8200a19350b30177e0208222bc08ea978a43782417d0b5406dc05af96ae831005fa12fdc19260c988ffe42a4815511abc86b04673019d80da406c90329230386174192509d28d9e433a06a08200a215c0852136a19cc34fe0a3a850103100285c4e7c19310d108d16433a019e00d3206d50bed865282d08cb6828ea3ff9181e42be11dc851e4326a2498146e0474437821bc90db80dbf03a701cd80caa8b4e16dd05da0b870652486905c3825304ea832924144ba9415d87ff420fc2084118c112e125a09742e3a11dc88b70249013d512ae136a0b748464027ca27bd0bcc18f60a3a89fe062f8648831510e28773a16443bb439b91b8c1c66166c1dd6124c14d20b74855d4bd382e7c5c7416e9156c85e10abb17800803100a447721d390ea286dc06e301bc00df00def023e21108115e048942da04758477236dd1b7c86dc06df81bc00e6806f6023aa5c842dc42e9c300c11d5223e43960802859d023aa11d116de841d023522c5855b410680838133611dc864d46df24eb51b7e0b5f037b03a7c21ca969808f916a2080104004433972884df09e6837821bc91bce86dc06df837181cde074e039b01d34b80438f90e408721436e036fc0dc20e6f03a701cd80e985c020a3a845d051304f28687a1a2519cc0676069301b002de0130a0c0a170e1b4e5ab21b8c073a20af05b942ec84b68673a19d0349416e51ffc8672433aa33bd19cc0676033c034981b1e0da70361013092d5805c342e60c2f8339219d519de8ce6033b019e01b1e0da7036105ab0885c4494261416e90dc4972046e302f980be0073a171d0431081b04004206a10d90ce48ce619ed0d0f11ed048608f90db746df24eb50db80dbf03a503a7c2d3a43960ce486754673019d80d060689251f047c45af9698869304c1826f076d8200235fd0d8286c2433a033b80cf006a3069f033bc081a89be045f04f28214040d82dd216700b708b6f4b4ea17c017cc2e3a1ffc85761dcf04c14200216e5095c109902e1a5a28206c16e51ffc8bd62d65040042dca3ff910be04320206a500119de8bd602f6819e00d84170e09bc1e4a0d2896a608e50b9705db05c3845f840d82dca3ff90bd805ea0b870ffe430407b0855f0ad68200a16e9127c093f098716ac493c8d5e82d516c2826f051e884d8da789960d0f82dd219350c70063a032aa2e391d3e8dbf0e730b6616dd064d46dba36f90db80dbf03a903a7ca26c2d3c16ce05790b190ffe430601225088615e22d4643960bda170e0ee885751ffd0dbf1d3f074e0cab0675081b051d432623ff919ae422619cc1b6608b8103619dc1a1a152c10360cd02d9a1b7e1c820864085f0a0ea4a60206c2d7c32ac1935192e8c96465b8333832ac16a832ac4cb0617c1bc10db8387a0800930309ab05b9432623ff90bec0bee0c290ffe4573a15d42af41290261413090cec349e22662e3a169e11f21ffc910e185f098f4899817d05c74146008d2125a0aea17fa08008476428ea16e50c988ffe4b0021484125e092e0b04859090814043c021e81d980804040608cf0597d2cca8b7605cb02fdc9d3c1931265e8ce6036701925195c4cda0b728ffe4b2304cbd19cc0cff068f834981b1e06ce0944818510c90864942e1a4cd10c400d7f4457025380ce80471426101a480d324b4a0b728ffe45bb133f82f90b8e82dca46351a1e86884344a1a291a2c8ce6033a019d819dc06780341834981b1e06ce034101a480d3206c0069781b540c9086494b1422ddc8ea410010b72864c4b09a17d8195c0652462b818b40c5805c342028102008c40471426404d0512dc84c24273100882d8047c89d88ffe8477214790c9a8518028c811f10caa8def46e307518200216e51ffc849d024f01d60231a8608086a06888200216e52bf284040407816f80b8054660b72864c47ff257282bb015e40ae222fb80bf00b7705bf018512b008d8f4364a33980cec068502392239908a8554a0800847647ff210f0087a076602010101827dc15194303044a095fc100108ec85b9432623ff90bec15c4421e010f40804040609f7054650c0c4b16080085b94202810200b7a0b7f286d040047ff2467808e488e64ad62115027dc1580430304a60081a884e0212056c12b5e064c436701925195c502225128ce6034c04b8826a414752b3295a50ad38555497144bb025e813220c98959b432d013210d2a8ce6035281b380a1a84e50c9314420971959187ff255d52b1414420ac8a33982aa48bf72aff051d432621aa00d9c0a564324a14548be416e50c98865a0abfa33981b2c06ce0324a1394172c18922a7c507608ec85b943262343c0da41552447b2194916ec048d23b50400423b216e52aba92df047b21170091a045d022f046f42ac68ce6033905549081a8b76041793a4832621b38251206484324a19609c3414750c9894420980019492a948c3f0aa9233980d50128926dd0476428ea343c0d300d7e047b242200a2849be0a3a86494367236791b3e8ce6033a019d81a1e0dae035504b2c52b410010b72864c47ff2203c0810152a42fb02fb8193e061446c7a1b2519cc0676036601a141b3e0472498706488200216e50b86919e06bf235fd08e48ce6033a02138117e08be021201b380d3206cd0809930d8200216e5299685360a8705075093a049e03d1051ed290854260800847642dca1931081250c20800851d42dca1931283a849d024f01e8828f69489428a853b929f0064946570194924f250220c988ffe43672367919cc0674036901ab00ca485fd14ff064c47ff25388185e8d8f4364a33980cec06d206cf81949291819260c9894af0995823990c9286834342233980ce806d2035601949195e148b14fd064c4324a1b391b3c8ce6033a01b481b5c0cb60ca50400423b214750b728fff0a1b21274093c075803ad01df40f2c0f2e079f01e810f4407a303d3051ed11de14840a44a14540a2414ae467301a0c11cc84551e4d0476432623ff90d0206d20329252300c928d9e4368a4cad0ce806780453823fc1b5c0d0e079ba32d908e485fd023121e690b0805a60a4884ff80f308aef291d05740a4704d143cc416640a804d9a0c403c9a1ffc8aee259d051d452b21aa119cc069826830476428ea19311ffc8a3e047f0143011cc94520d070476428ea51b00c9286ce4368a33980cf00d0f034c0343811ec8472428a012344d3411d90a3a864c47ff2516811cc86834342a33980cec0d0f034c01b480d5408f6428a0269d25a8295a0a3a864c47ff250e828988a3e02728513919cc06980369045484d3c1a94286c32f832ac14750c988ffe4a21019490a2a0c0f052b2269d236c1aa208ec851d436921b5519cc0678035403458a05419310cb006200a0908ae8200211d90b72864c4a0f210280878043d03b3011e40b86919e08ed035f90d8088e64673019d819fe06ce06d3819250ca48620115d07720200216e50c988ffe4206a19c922c88ce602fb02fb81b1e185208ec851d467fa1a0119cc0674068781aa411ec851414ad068306cb0239908aa18920a8005a626b30a5646770d568200242fc206c16e50c988aae49a4a35790d6086b142fb033980cec0cee036901b240da0104d08be064982dca2dd816ee05bc02de816f8264a117b08b2011c911cc93ca4200211d9080c08bf045f04ec111fc13d00324a1b391b3c8d9f4673019d00cec06d206d701aa88b9416e5187e0b9609aa84c00270c1922080084764206a10f0087a047908ed04ef50c4211c3445721b4919cc33fe0c988ffe4324a1b391b3e8ce6033b01b480d92065245fb93b1827004f98304061482002101808b84d2e1b6e8dbe436e036fc0e680e9f20b3064948ed127b893c8652823b214750b728ffe49c084db1187e05ce08bd8491526aa08e64324211502696851402468117408bc13864607818511b1e86c94673019d80d2206980693813088eb419310ca4863646d3219d0366c14750b728ffe45cb02fdc0c928d9e46cfa1b450ce80676033c01a980d540d0e04732115008ac050d052b214509a5c10010c92934f4368a20b80cf04d1a26c010640872a36fc1c9c072a26b506f4437b21b701b7e07280727015e82c04160d26228728481b106483672367d19cc0676036901b248ea41925173c8d9e433a06c3823b246c447b43ff9155c910d185f0d0e11cd0ffe42bb046d1221a2aba1ffc8608134f060823a10cff036704744324c14751ffe08ae42d20285c65b44cd0257e47420c988ffe46078422121a4194a0d300d7e084404d586730d8f836721b4519cc067806878343898ec100108ec8816044f0227c08f4078803c4929088c688e682dca3ff90b9a0b970324a449c617c355c53fc1921177c86ce467306c48872a160d1b7e1caa117c4c320c6c1922117e18da080085b9454b8213c0b86847246bf23398341c10944d3c33b81a5e13220a3a8ffe428a8303c0c288d8f43652339819dc0d0f06ab0463452b419311ffc86954697a339819dc0d8f036a11538326219600c9284c843672339834ac11f10a6890e80de90ce6034a84c883100652855f056a832623ff91a1e8d164673019e01b1e06ce036a818510c928c0f032c065284d3213c44b74117447b41348260c19f40d18044109070476428ea1450147c08f6447f8cb6895fa1b3919cc0698026a212b8959416e50c9886484324a177418ae04d4434c21a6519cc06740944a36988be414750c988ffe4367236791b3e8ce6033a019d80d30069c036901a400d4006c9026aa18510a2a0a3e028901949137e0cae02530273c75b41994329419310ce486754673019d80d9c128946d3917f88cf047188c6847283292315c332c123852b4103508b823da0b728ffe46c781b380c2885da0c9105b9432623ff924f0061442ed018100c908652436723398369419311b1e86c94673019d80da40d9f03292315c3244123426ac103508bc045411ed0c0e1ffd040042dca19311ffc8c3f05cb017340b9c062109288459c248a92270206a213c0aaa8d5e435821ac519cc0676067701b480d9206d02491064c47ff219c90cea8ce6033b0363c0d9c0da7030a219210cc0194a0c988ffe491a233981a1e06d208c68194908e486854687219d80cf006c90368818510cc019220c988ffe43418363c0d9c0472430a21921231a8660068b219490cf01b561ffc9208090c0488519cc0d5e22d10476428ea3ff91a1e118d047b2123814ac919b0d55051d432623ff9125e0454047321a0d0d0a8ce6033b01b480d5406c90329229590cc8185208ec851d4292047f911fc04800473210650d0886740cf50ffe48fd815d8617c1b210ce806a60a1b0476428ea16e50c9885c346bf21b010d848ce6033b019e00d0606a806ab835781b2c06ce0344833bc0c92918d08b3811c911cc91a3047b2123814ac865802728624828ea3ff90a2a0c0f23a110114316896e82dca193122aa3ffa0c4222ba0b728ffe426aa1a610d328ce6033a0363c0d9c0d7f030a21925172c170e0b72864c45cb030fc237a194a0c5819960a3a8ffe428a8303c0c2884d546c7a339834c419d035cc3ff90c1046661b4c194a0b72864c47ff2343d0d128d164673019d80cf00d8f036701b000daa455e105e1036080084540206a29fc109e15561ffc917b43031198833b01ac08b4415d8617419311ffc86834342a343919cc0676033c01b480d9206d123010476428ea24bc125c23da0c988ffe4687a345919cc067806c781b380daa061443242192518ae0cae0ca505b94341a44ad0b728d0e48a8a19e0172c06d10c930476428ea19311ffc88fe047f829590a2a0652461f90f782bb0aae8200210c010cc10360b72864c47ff219c90cea8cef4673019d80cf00d8f03670369c0d84064942e1a2e58187e06144607865282dca19311ffc86834342a343919cc0676033c035f80da406c903688170d0c2886494607830fc329419d8360416e9174c44ee19dc1ac60ba832fa098689ae44cb04c9828ea44b07ff412a82884145452b416e9131e85e209870400433a8349c21321036136e1dba0b868ce61afd05150ca5061448848d9f831705c386770694867306ce867306a283000cbe86df81bd823e436fc379416e90bc00bbf0cd5051e4326a1bd11bde86dc06e3038b80e680751029a216e116de85a821e305564364a19d83584170d0bf830be0cec1b260e68903608f908ee428f219350dec0718039b03a7c21ca847c45b7a12540b620534432f0655838c053485fb8cb688790534867301a540d30426a146c19560cd2195611dc851e4326a16c4092a0655429a21d390db838ba1b7e1cda0b6219560e6c0e9f080505b882dd21ce41d2e0b8e43252178064bc11d909000481196d0ffe430402a5812dc269e14ec159a0ce80699134f06c0433b0da78477214790c9a86f406fb01d38850c427c28f41d390db81cd2094c273a08028734482221b7010dc0439212f06560cab05b9432623ff90ce490b5210905b9432623ff91a1e90774673017d817dc406e0b748b9f02e90c97828a89a7828ea3ff9209a0c2e4848214881b4c86d4433a033b80d320d2f206f104d212d047c432aa1194146e125a0800900508ed06760ceb04c809ab04ad098306de0e6b0db7082105b943262424117dc108848288652828ea16e50c988ffe430aa30b90bec066c0ca505b9432623ff917dc41960a3a85b9432623ff90ce486754677a33980cec067806c78369c0d8441aa0a3a85b9432623ff91a1e8689468b233980cec067806c781b000daa104d0329219b020a20c2e430305c38477214790932093608f90608185d06f0437921b701b7e074e039b040285b7c31385c7416e917ce05f1171d04764326211e8329414751ffc866c05fb8c2f828ea3ff919ae0c0f185d0474423aa233808b2104220523ffa0b748734439b21b701b7e0db7073781bc80e040b8e423aa17c4205e263a0990269e0db81bd20b86840d4361219e0677c33980d9c1922080285ba425e017880820841c131f05fc0acb05f2131d05fc0c2b06dc06df836dc0de40410446704748200a36f80de404104233047486c78615828ea3ff90a040bde0985051d450b813f052b414750a2a0ffe460784d684bb0410828ea1448147e09bf139d051e4802064d8200211d90f701002081b0cde03380655833aa19d80d1223da

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17075 21170 == pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17075 21170 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b72 : f 72 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 79, 84, 90, 144, 169, 180, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end C5Leaf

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b72 b84 b90 b103
