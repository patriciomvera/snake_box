import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 13087318147) (.fork (leaf 13087334531) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 110511187370119)) (.fork (leaf 110511187370117) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452888604806)))) (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893927177464438922)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 18143619768329) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 101715094462601) (leaf 101715094446217)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 3959676955) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 18144022454295) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 123708011454623))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805778268291) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274414894044026257412)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 56628540137479) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 1400875) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 59927477723179)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125901) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 61027123585063)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 29140480991253)) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))) (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680279)) (.fork (leaf 65425170161715) (.fork (leaf 34638307581975) (leaf 65425170161703)))) (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 135802505322675)) (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042021381) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 47834057990151) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (leaf 99135754527527676485877828)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128107132035209)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 130306155323589))))) (.fork (.fork (.fork (leaf 114912724033677) (leaf 130306155323533)) (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 61028197556295) (leaf 61028197523471)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 1712209) (leaf 62127843434569)) (.fork (leaf 123709085556937) (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088))))) (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 134705007206611))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117112149942421) (leaf 134704470319253)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 65426915254343) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 122609976631495) (leaf 135804653068499)))) (.fork (.fork (leaf 122609976631447) (leaf 135804116164759)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081)))) (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556701)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 52232641437727) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15772475619)))) (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004))))) (.fork (.fork (.fork (leaf 148707174052606756504830124) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8523833451)))) (.fork (.fork (leaf 8523833403) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003)))))) (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728959) (leaf 69827243663455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227361) (leaf 4325665)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4325721)))))) (.fork (.fork (.fork (.fork (leaf 4342105) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4309349) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))))) (.fork (.fork (.fork (leaf 4538781) (leaf 4407711)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4555191) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4440531)))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4538839) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))))) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 12080021515) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307)))))) (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11677319187)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (leaf 117657945423896)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11677319203) (leaf 12080021539)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1597475))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 14227767331) (leaf 14362001443)))) (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 11543273516) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 11543666732) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 11677884462) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080472116) (leaf 12080537652)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12214362166)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 1532011) (leaf 1532019)))) (.fork (.fork (leaf 16643981371) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 16643981379)) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 14698512460)))) (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (leaf 136353669906516)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xa4a8fff2681225180e8c0edf03cb01e790f4007a2992108fe4292a3ffc99ee844c048383a1c1dbc0efe43c081e1264841d809968859403ae01d080eb4052547ff932fc99d68615264807f98292a3ffc99a60fef075303e9c137e4c5b25fa21f750bec175d47fb21ad5168e05a802d6019c81fbc87ea478f219f8140c11b68e1f0525664d1331c999c876898b7052548a0930f50fc0879142d512f087ff42d5c16ac4cc103ef01f8022b32ce28fbc0ffe99330fff05fb01f580ff807f84292a26fc97e8cc5b07df216aa386d32600ed24cb043cecc5983ae014991ffe4c9e477783bfd0f040785264781db509444c5b03bca450497e885f60787a19b59d843ffc1d9e8742076b4c9983ec4c9088a0cc3d8292a3ffc087a0e8603a283a990eaa0eaf04dfcc3d8200a23fd98ac84fe03ae131890820090f03c103c1811fc85254293226fc97e88bee02fb017c82eba87794787a359d0d6886b546b732c41141c0508066f019c00ce40675043301dd11dcc86790687834dc1a5e067e06c7019d08ef411b60b7c4ac283a101da40a4aa1cc662b83b58228330960a4a89bf9845052543fa026fe621445040eb8076825fa2c05d0ed24c42076b01d681ffe4c4307f781f5097e88bee0292a3ffc0fba8a0696230742987b0fff03a901df81fcc87f62618a1d441df6079c03e903e981fce07f525fa22fb80a4acbec0fb90eb703b501001984a840a074b01d5097e88bee03a632fd80bec1d620ed04c2143b102fba5fa4100198328817077701de197e885f625fb0f0e876312fe9981007cd2564a16509812852548aca5d750b440b4e050301ad51f6ec70e1f6d16fb22b14bfc2564b2c580b2805a605ab130000bec1e4a97fc4ba31daf05254334cb86a56f216a980c52fd10f9acbf503eca16aa56f52fb8292c1d080eb40eb703b483ffc97da3b3e140f2eea1d9d2faa96b2866997710759029332f100e824b8742ae11f781dae866d076b12ce197ba876194cd0761029323b18978c0eb664fd0142497a4857423ed11f6dec7c149597923d835ec80c45413fe47b8533f21655e06d0edc0ecc857593ef173b021c3cd482ca01d065e0c19a65d1d2efd0ab92dee96a085aa05ab0780496fe85254334cbb483ee32e95962c4ba396b3064203b111f780eb40ec765d631e500ed32ea24398876925d1919025c3c8731970e8b561d6d07f625c287dc8292a3ffc0a084b9543a881e701f4c0fe647f381fd80fb8caca42d312b203f4c17151ffe4b8d45cf01d501f2c0ff724cd8fef875b887310bec074125a4a16501dad2d4694d21fb60ea20efb03e483ffc0efc4b151fcd4b7942ae01d680eb221cc476b4b3883a083ffc0eb2075c25a832dc51dfe8f0696810ec603b483b5d0a4c864947ff92d810ca007fa4336816a89620cb4903c8a1424612ec9f26ea74b59258b12d240a4c8fff25ab2142478f43ffc1fcccb161fdd0ed747ff92c45962605aa1e3d0ec695950fff03eea1f381f7c07dc03bc81f8259843ffc6d220ecf476b12ce10ab84b40659d03b1a564c1d681dac0ed7476312ce10ab92c5a959047943a0b0525659781f381f7c07dc03cc81d30137e4b269593076103a081da41d9c4b261dcab27e90a4a8a066f01076008a083b1d8fbc076803ac81d041dae8b4e05ab83ad90eca85750292a10e0140d12aa0b552b2a0f1c8b569595055c02d6127c41dac0fff257112c210e92077603e531dc43e341da81ffe4b0143ab01e081fdec7710fcb05256579a29784398caf603ad12be51d2f2b8e0e84477103bd4acb83a303b7c8ee21e6a228207422573087310eb44771257501e681f3d2b9e0eea0f2e07c34aca83bd4ac587ff83a1890683a9a8ee23e7a1ffe4add477fa15d877b41d0a56c43ffc95b4c9ef1d4f21cc42bb4ad2875b81d880e82075903b501da2565445040f8c0762242501f940eb2076a03a083b380ec32b1e0bed1bfe94da252f253a2239c957a3b1e08ea84650467012154a151df60a4a8526450312ac095668a77029c129ad1b3c337e94eb4835076bb1d843b24219894f40526653aa19b493e28a0e028401d9111fc852543242cd6467c28d9e075fa3af91b6c0e160717927e492fe11b603b2a22b8950a975d42f90359d0d6a8cde0339019e41a4c0d3706c7011d589e684650311012150c9c8a1e66a70400447f2149590a837e65aa001a210d14867006738349e3a241499126e0a77029c126f48e961d9293f40ec764d5120d48eb80ed761a9078c8292a19a65334149914eed4ca2df0c8b463bf8d8e8292a33380a520a56029685be10d8a86c646c7233780ce006720687834980d4406ae0697819c40d6a0ed743b483b582eba4a24651f0c0a46f94314b1e1f813090982b21c251305ef81d8e8ec6075fa3af993e6993067a7119302932da4593faac1d1bf8813090982b7ca02cc02cd80ae8321c251305ef892e88a671a9923b181d7e876643b2a367818f7269a0800c3500b8b040042e2b285d93f41850160e8dfc4098484c14bb28c87092e8c3502f7d04004293217151ffe49fa1dcaa2cf9167eca024284814206fe087885d2b2cc7812fe84140256010310ba28c6e73e70ec60763a3ad993e2312e0ec918500260adfc643951f1c293419f96332c5ba772abd8f42cc1218475b441424ba4c3b06cb421980e8527ba0aec3a7a0a4c8fff24f5219b4767c873193568eb703b0810010a4a85c54b8f01d88939a8937052f846d992f0c96e067d219f9300a97be466f019c812ac04aa0687819c40d6a05d142062c069b4bd26f4302649c858172c2203b241d918676b08806cf01c240e6c1fbf5ce13248890bc39bc936310505a9921b911b3c06d2072701cd81cee302e24d10c6f4934e076543b323afd8e1e0b2e180d35f883b081d910aec47081d6d0e4e92ed05c6439b07d7963da323a0a4c853808282e7093f7e86e44b13b1b58292a17150c908bf702fe03eb8171e0b9603f2a3fe90cd247de02fb018490fbcbc6d06bba35e90aec4703466f019c80b280b560337033e819ec35341e3f040145b3015240b88c6591b64b21c0b5a5213d0ed525d27384b0203f7f0eb703b1045040ec00ec603ae49688292a14a8236c849d18d185d74bb8d22c8929885741cd5236780d9c0e16072701d041d8eb0aa075b214951d8eb08a5ce127efd605c492603ac81da00ecc88660503125340eca8b2e916d49220ec90ec743a081d649286852543b22e7fd140c33411d6d49276494a1da02ea8492f03b2215d8611048c11cd52c0b80ecc8d9e1ce127efd924448da03b2a5d74165cee560a4a8a5f029501274916ab1a32ebb0eb64b8f434c83b4491c9cd52604c1b3c0e4e917705c6462702d980a9205d542f73ffc8292b245d14be491659e611b6a47f823fd1d6c875e6419b0d316682309742b0836590d9c86d15cec07f251b2e0d9e036901c840e68073a07278323d636a48b879c148c203b3323b12df086c546c7233780ce40d0f033881ad46052175d216caf0fc1d7cb3d346cf05c79cd541d9173fe8576184402198735498131817036780e1239c24fdfb23687378175d075faf3ac78e8dfc61ace86b4435aa35b98e1e0cde0338019c80cea0765433c8343c1a5e067e033a01894189c0628181485c501d7c8ebf63bd011a023ac1d910aec3088184b0e6a9605c0d9e039b0e70990bc7efe090c2c538fc7178b772b3ceb8f4d05254296b60d82ae015d491360741244e2239c902488ff429331f6890c0433554960d45517be047002370b8600910b0144298920c0c33c2fba2a4c2bd890c2488743aa01e001e3e8bee1dcaa16601fbe843823ed0673073548d9e06f781bf00e28071a039b449f83a083ad90870075905f70ee5590e6c7da1cd5236781bde06fc038a01c680e6c31af643701495140c42d979a34871772b486f098505980ecd041a8fbb3c7d8b77052642e3231ec621eb7c742388f68d17ac06250314065f12c5e852162fd08e78fb70b0f231d43b782e32c6f50c78073842eaa365c0bc2072102b1216385c3c34dd0d3a8cde0339019b9bf9c1d801dae8525433483ade424c15d83cd5211c0ec520da0ab8040142e3320e90a80054107cfa15d88e16b9aa45ef836781c2c158a0ec4076442bb0c05e38351f78763d0d54292d1dc43a743b580eb80ec624158ca5517be47e459beb016847fa149990200eb7240881d889030481645878a4b08c743515580a211b80a62048851a021b85163e83260ae848150ec948141d8f3ac70a4d114123ed82fb9ec7cc05570c423fd8698b12e23f812029090cb1fe11fec7ee586231fe808fc88fb63fc211b009108dc64372236780da40e4e1ce1239dd8dac1b758f2b0b5e0802845e0208a365966360d97036e8bad047dc9c64605d0cd679c08d9e0367036f81c9c3c5a423f223ed605c434b40051159652b0526439011ead148c2e2261f5055c8fb308ff4246046285a7c3328587c63a8292a19a40bea0eb703b501da08fa00ece23e521cc8292a14100b38075903a081d81bbc414991d8ec7c642510eb683b0845041d6c874203ad03b580e82076003ac83b180aea47b642ca016680eca875c866107691dcaa2d3c8f62c7af0ecb3b9545a307668292a281c6dcc463b0a4b052646e30381c0e74433a6f2910a208db014950c90b7d8238881851184e903e060b91e61208206561e369392832421939749ca8323eaec0ba8f1005991ccb8e4146dd0064543222cc850c620c660687a3378ddf446d90b320cfa466f01b040c8a8644431883198ce3c19c80ce2c0a612fc8a1e04f305308200223f908aa08a7020621215096c18094272897e829331d948ed44768433691c990a710d3a0e900f868eb9474a03ec81d623ae43cb80f38476123a50f468293219b48e4cc33b429c3c3d8292a14998e8c076123a8213f8140e47534336c7498293278050944d1268e34052663a6214e239551d241daec7270a4b33c219bf2367a19dc5cec0ec31cea19ee04754467011940818848544ab828780a6084f1139f0526638d11ca90a70353246cf01b381c2c0e4e039b0c0d8669c8bdf076ba14950cd31c320a4ac726076ba19a6389423fd0c92b9fd42d6817110e428e4646cb836781b2c0725070b368482932333814ee066d238903fb867c08bdf868505f68e190d375be7869d859730268e81302682fb0ffb876701d881d6e07608e0f46cb0a4d0ec60c7101da80ec2114103ae11b3c0eb51bda166e39051b74010010a4ab0291bf00d9f48d8e10320a4c874121a9a24dc14ee0a67029c0128820a0b5324370a371d1b3c0d97036801bf01c2c0e4e070f01c38772e46db43c005afd1e3e8fd6459bb7b783ac83ad90ecabd94059b81d79720a36e81990ac0a46f603b3f1d7f086603a081da00eb31b2609443359612f46ab03ad46bf9c7ea1274093811b65b12833e924900cde22db0400429331ac1126e04a203b2a3ad9166e367d1c828dba008f08479420621151b12cee5566b24641075b22cdc3b2c2d980a92075a0200a14990c92c67b453b8299c0a7404a20250841416a648eb64370a1b891b8e86e45b63a36781b2e06cd036801b48083206ce06d7038780e4206f50387039dc0822888e42e0a2b3810ae042a0e7fa1814133c0651426c82de80ebc876642cc9ce3847fa171921ccbb9559ac836788c820e16071783ad90b320766632ca4045215e8738473b239dd16f60d97036801b480dca0e1e072b81c380dc80ace0244273fd15ae848c11ee2e961b944100511fe85c64324a17113eac87215b64a365c083206e1039c0104510ac042c02b122edc25e08b7b05bd012210ca2848c032c23dc984bc353a31ea2d58168c3ede1e2e85a10f1b0a076e31064203ac915011b3c06d906e3037380dd40ddf06f301c441c8c073a073d81d008b8c87344737a365c0da40d960707838980e30072503700c0540e8207610292a26fc0eb40ec743b001d88772a876803b51184973ac61428bf2a650447fa17190c92c5fc02bc915258b9c06514329018900b6a05d545c322dec0910c5ff423845a58200addcd49da64aa0c928b66031299318292a17190c92a65062f2115251d6c8b6605030f351170cbceb0b7c22de866e6ba560328a301c3d1605d542f145bb8200a23fd0b8c8649447390cc80af245ce0328a16d4170c8b7b0244264d839f88c0702b481755092288b61001093b4208c31d816f4454842c821649170c908f42ad3e1983a081d680ec00ec743b082fb80a4a89bf03b401da80ec516ba0d8a86c646c7233780ce006720687834380d6a04c24260a5d90868212e60c92c565075b30cc88b3e8c76063d819450ca4052543242e7581d7e985004ffc584847fa14950b8c86484324a32390c8c85dc22b4a17a817ac45700328a19480cb00659032d01898170c8b7b02442e7581d7c98500280916081d7eba560b7c43f38293211c08aee8a6604fda37dd1bf486cd03690389c1c6cdeca72fe04c603af2f3852df096f518c5075d847fa149916f4112e45c32291c4ca212220b8c861002eaa73602fcc14950b8c86494473810e0140c4549624f2cd1d0daa8d97038c01c94637ac54f032321894189c065142eaa2de844590eee0b8c863c063b01755665a909b66e745421d6d0401463b02de80b20859242180ab69dcaa2cd83b2c1b380dac0dbe06f781bf01c1c0714071781c681c9c0731039b045040b8cc4e445ef8c6bc191c8c8f431e031d818f6061c02eaa18900bc20c4f18c21148917dc3efe2f800401447fa14958a18889f022803a180eec077943be21dd11dccb7730b94a27f80eda8d6e459b022b80cea31856cbd057905f7014950f8a074c03e203ed90f788f6744ff113a42eba85f206b3a1ad519bc0672033c834980cfc44f3078bb0cd586de44130fb508fe4292a22b8236c0475423282338090aa50a050f09d6843310cd41e2e975d4819b02983a09130110cc0ec743b110c980ed408fe4292a192130a08438021a8337d0ce00678069781b00898839d642850285c0a180906032601e29877008d607bb227fc76100c6f13dd0401447fa227c08fc1db6080288ff4292a17198950889f0228011440eec0eef03c101e140ef2b77303b6a28188954077c58d7b00c80baa863c866d0b361b06b299a2340cd1c893e076203b50149589408a061d6d0760893d0f96891707610763af3ac772abd834b7c30b650d8a8d8e475b231ec19bc0672059b019191a1e06b503b2a18a1a95c14950b8a85ce03ef23c7d85c6bb95450302cd81aee8d7a47eb233780ce431af433701a24098484c1623a03df988da323a0f5304015be3a11c879a6041143d7210488a2c10011efcbc65025b073903dc4239c0ed007620200b112011f6847e57e08237c0af204115bb1820fc0838061003b08a9e84004c44a4370a371d1b2e06d0070f0395c0e1c0aee42da85c990c0add060c92a92c0ca30525620223e5c840643b81ba2815e41efec36f1bb1827fc6f780f5e43f3223fd0a4cc41342da910c00910c34b61e410f81145d08fa0802852642e330f10145e423e427001814088c441b02eaa18f0191c85ea05932215808f440465d2ba20d8882a373e0b8c86241324a323d0e7c85de03680379c4d3423fd0c928651439c239d91cee8d97036801b481c3c0721038701b900910c3c487c50ec761990dd140af2436f1bb181d840a4ac3b80bdf819211d7e87601d2b05be087e4865218c1864e847fa19250ca28738473b239dd1b2e06d00369038780e42070e0372012218788076442db10f045c3410050b8c8649430801b851b8e8d970368038780e20073c038702bb90b6a264902eaa438d0c7805ea032c02c992e4c8856020cc0468293217190c4c051578c30526445b81452143c23fd31582b054b9322c7c0918ddce0b8c863c02f50590823837c79edc3080c875a847006cf037bc0df80714038d01cd9be3c10050b8c864943080f6e133980d9e06db036f81bde06fa038a01c681c9c072a039881cd8138e05791bb190dbc86f4b19421c121c850e448d97036681ce00dcc0e7a18dea194516dc264902fca438d0c7805ea1edaa9c9108f40419092308ff42e222e1d16dc048e047d30a1c163eac1611fe864961ae01221637a86514370a365c0e4205c4465bc3698200a2dec08dc377342c8a1069bdec10050b8c864942e222e1d0cb210e3432321778163e04ee1bb9a1068463423fd0e708e7746cb81b480e4206e42c6d05f605038f0f1dcac14990cdaeb9e12ac04aa6071337e46cf3532999485268370a37190dc88d9706cf01b480e680e4e073bb1bd9e2fbb958200217150852096f02af217682e8cd4c99f0c23fd0a4c893e0250048882f50b26949609c6462b6c6f615ec074103b081da4856c3ba0218ea2fb80b8ac32545cf01e003c9f0b8e1d6e040043b5021bc086a076003ac8e758206414991d6e42d0432101424622ab32705f70ee550ed4052547ff90b85161e292c1ecb216790dba86de46df21ab91abc8d5f46cb81b341b3c0cde03390339c0dc20e7a03370359c0d8a0d7a034510b8c85e68ccf0334014b420890ba2184e8614430482ffc66e60b865886b04f116ce0c7617f119dd960e8dfc41d7c8ebf463d9f4d82e2acfc0324500b481e60610047da11f908b8045e13403d8c8b7c2e95875fc1b750dc08d97036901c940e700e6f637705256163a1e001ff4866902fa8ee550a4a8a077b050bee1dcab0b08857e402d0ec90525427f0fc49ec1cf6591b7c8d9e1859a1da81dae852543348281df624149910cc415d45879080c85228cce029a029b80a721011439c21ce50e748d970366836780dba0df70367037bc17dc42940e930271885260eb703b401da80eb242961ea40ed783d92f5d87bb422fa143c11c08510e91a0a4c8bee03b222d988476428043b4013f8141f09a208bc23ea08028dbe047d2215808e04046441b100f85b3108ec17dc424c05c321c850e448e464723a365c0d9a0d9e0368036580dc20e260373038b80e580dbe038901da084ca1d26211f03adc84b4ee56080288ff4293222f8754888fa4237021580910c046428a1716a120223f90c908fff1f8a224180c9807cc43d921e950b7884a906b324ab4810c16e816f60b7a2118a36781b7c0e2f2119222f83a4c423e03b403adc8474ee560b8a8648430b421384c73f7a8292b08517e2887cc43d921e950cd20620649741e2080308ff4324a37181b9c0e46039d039ec6676be4e024421945326c06521ee2a22180ad21f42430e03158080085c545f707498841c4213210a212941e4eb6cf7e754209772b05c54324218600f72b23f0f5505c5432422fe80f70b6cf0f5308fe43242fc510a1807b2591f87a58293219250cda050920dba2d9883bc8b7b05bd107c11b3c0dc606e701ce81cf63db859b9a19450ad2f716080288ff4324a36f81c5e073618d7b06180ca28e77436901b900910845c047d2163010ac1db2808d064945c321c850e448e4646cb81b341b3c06e1037481ce01c5c072c073d01cd8635ebe4e1ba0907240ca28c7682f50401447fa14990b8c86250fa12438d0c8cbf7b4e7e014c40bba058d0244224d965cc842a022f40468200a23fd0a4c85c64324b05fc81348d9e0367038bc0e6c31af60c9906500ca28b67031282e1921c687214391217741b2e06cd197321b840dd20e7a022e01178400426494244301190a62c3ae0c21041611fe8649430802dec830c0651439c239dd1b2e06d2038801b9015dcd95e0b8c8b6703128438d0c8c85dd058b8b078324a327818ec0b7a20790100511fe852642e321c680e6c31af5bb1a7d790c8c85e802f50160415fe0b2745c3211b810ac07214391301191b2e06cd020c81b8433ba86e60244214c4248c149982a6c1584336900b43cd414951e8c866903cd300b2016c1499829c85390284900b601a414998296866d802b08ff4324a1840805a403460691045482528c9e209e236788272845c024430394370c23fd1b8c0e467b8d0401429321b701b7c0714071781cd811f4857a042b10271806440464b8a01484106f02660802c0545996a11e810ac0d9e202321b700e280e2f041b901118138857a19730ce0918f40584604ca16d0b17c100511fe86494308103d508f40856049790119106e41041996a36781c5e32e60328b039439c4184081ca05c6471301c940e700e7f02bd102691b3c0e2f039b0c3f1806431b52e4140f11bb9a36f91b3d026a08028526430801178117c4046442b810a881c28a47049b21ba51b2e0710039082bb85c3c1925665a8d9e06f781bf01cce073604e30e96c81a6862505830194521562e1a4b6675aa080288ff4324a1840816e85be024d0126081348d9e06df037bc0df80e67039b023e908bc08be20232271810ae09f60ed521894160c0651604f8738847fa17190c928610204921994198c409a46cf01b701b7c07360faf232390c8c8bd60314065f0813808fa422e02c18091086e146cb81c400e4243220802885611cd0610659105c6436e01cd861f89f5e44732c7b0647410050c92c06a203c8ddcd10ac4046441b901110c4a0651439c21ce50e748e7746cb81b341b3c06d2038b036dc0e2806e40473215ea017c19250dba86de46df2365c0d9a0d9e071301ce01c5c30b342bd019450b8006250b0b08ff42e32117008bc08be024421b851b8c86e446cb836780da406da038281c580e680714073b8cddd0af4316742ee854e847fa1925809404884370a1b911b2e06d20390839dcc72416d008b80b864eb188fa8200ad7e843b4100511fe85264324a1064106e30fc46cf037181b9c073a1859accb50910865142e036ca87e3300487e7c1719189c2b3f0b0d08ff423d3dbc85b340108200217158038401544a3812900f2c0f2e079f81e841e6e8f465dd0217d4165e0866660d052547d781f450fb285f505978281d7d9c1d8422b23fb3772b05f50597bb959ff9a2f7c80188bee7fbd0401447fb00190882044205f73ff083b4810050b8cbffa42a0015041f0e0fa61ffe02fb83e7415d82dfc158a17dc075c1ffa21f71678405f61fdd3fec1d8f0741076701d09ff6c1d350a92057621e907617fc5057602e221c851c8c8d9706cf036580e4a0e16184bb3519fde0ff087fbc0ec67faf05c64324a1864186c07e059b0a15d9ec8cff51128c3fd10f31075c1fe6a1f350aec3341087323679b2c41495772a8ec742bb0531d75ce3341045f03b5d3a4c0669787505c64324a2fec0bfc0fbe42bb368382ae01da41d6e0762076b03b180eb83b955fd9062a876bc14950a4c85091fcd01d990eb2076003b501da01d7cb9d60f458154430a005010c032c6a479f696f84362a363919bc06720687ad38829321925117c324443140fdf91b3c0dce0390039180e740e7b05c32fe10667a8651428a01245198c05680323242a11ee414990a2a33870fa12ddcd159ec3ce0e280e2f02bd058599b610e39f2d0fc390dc28dc643722365c1b3c06d2036a81c840e7806ce073b81711170c857402bb02de87e9a114103b48fd880ed407627eaf05264324a3cbc0f44079857e0a194517dc04fe028481949f9d43b180a4cafc1427f014241dac115903b4014957e24fb1210cc3f1108a081da41dac05264324a19450ca40a2e0898a18940c380c5608ac874987e74076a1f98bf2a8292a17151e7e05ca198423d190d1086894334ba4b82002171514f6053e03e101f5466641f360ed007411d852fc841d8ebf1b5f8a211487b00f7ea11fc8525448381de11e1c86697c3d0ec7447f219217e288a1602860b4b03d9414957c3c86691daf040142070207843b4f9751b2e0d960374837780e180718039281ce01cfe0ec60200a23fd0a4c85c64324afacc66a42fc1427f029bc0a6405350284814181dac3ec205c321c891c8c86cd06cf01b981bae06f2070f839e87c3804884237024d908f8bd88422f021780894114102c8a16000b021131150c0fb5517f60bfe05d3012c8268414950b8c86495f5a82b380ca2915903b10bf281dae85d543348181015ac8574075b81da00e823d8376150401447fa2dec0910845c1f0e211f11b9c88df02c60367808228e2f3b650576184b348082932f97d14de0532029a81424141e08f7047b01da41dac0401447fa19257cf6be8f45bd82de80910865142230f8710c0a0dce46e7a1ba11b3c06d0036901bb01c5e0de7073f026995100083609650401447fa1925170cbdcc0391242dc0d9a0488470f838b80e6018b30208a1534159c056d4587219600c0818b60ed20401447fa13187cd60b86439121b340dcc06f21f0e01221126c842a0208a106487dc23fd0c928b7b05bd012210ca284461f0e2181409a48dcf43680de7876b01da5f27423fd0dca07217ca108ff436ea1b791b7c8d970366836780dc206e607230f8702c6a2e1a080288ff5f1f8f91c170c8b7b1f148488847fa1c891c8c86cd06cf01b981b7c3e1c7b750401447fa106808f4045c024422dec170c872143912365c0d9a0d96038c039e80822842c0215016457c3610bd42c091319f0e21b950dcc8dce46cb81b341b3c0d96036f038bc7bde23ea79d607597c31045c74b10526428b3dc7823708968200a14997b720ed74c5521d750b343d4a03b2a2d9879c23d470bdf01d791d7c88be05138f7e87bbc3ded45c3210a80e428e4646cb836781b5e0dbe044b211b847d410050dc28dc646cb836780dba0716039081b3811f48b86446f81631bb3cf778170c8721439121c911b2e06cd0369037b80dcc06f903820e960739a8c56217b08ff4324a2dec16f4048851eda1b950dcc8dce46cb81b341b3c0dee039c038180df40651462b39cd8200a23fd088c04450c5a0488851710bd8b5c8b86847fa14990c928c9e05b38ccb516f604884517b75d823685ae42c247e3447d4eb15ecac37181c8c073a6bfb05c64324a18400e28071a039501cd8191c85dc02fca2e9c0bd40b264593a15e516f40625057f9686847fa19190e68873646cb836780dc207380723012216bfa85c442da0fd78fcbafc18c283cf08292a19a4166e738e6cfc38ba75ce5dde0e820ec7533f3b958200a23fd1b2c06e1617304014367036f80822845e08f907591e6b81d81eb9c14990a120506050783dd90f64bd764c28219b919bccbbe6fcc868a4673afa083b503b1d0ed03cea1e9c219080b340b2f075b21d950ecc876442932192516cc3d4a194aa7e5c5258053617e0a1b750dbc8dbe46cb81b341b3c06e1037c81c181c5c0e7a07230c2cd170c857405bd0ade07a8e065158870ebe82932283c1d7c85750f458e75830a031a9030a2309d739cbcfb193a033780abc8d0f055309428261415d43d162b781ceb0614079c23cf00bdf03b5d1d6c852642848ca555c30075e43aea14990c92bd08133f22c3c52583d0d075f2c6a40c288c275ce72305819bc0d0f035d0130509849ce60603294290ca404b60328a3afd41660a465c43052645138c57162360c7662870fff057b01679161e055102af22a1879f6b1a9075f222f80c5030f308fd040042e2a1851184eb9ce45d78305819bc3c6d069f0f254261417150c90b7d218e50c999930cf1c82e2c14990a72066d1e710c5510f248b0f1dd02ad782cd3c189bec11d2847fa37181bbe06f6070381c741c8c0e5e1e21048883b50f35108703b1e0ec0f3460a4c8a3f6f7517770763a1715166c3cbb583a0f31d236cb1895e378cfa9a4f046d90b8a8cfa433f2601519bc0672068781ad40982bc910ba307681e3a01309098284004292a17150c90bc7d1a4f0f22d792205d146b3a1ad10d6a8cde0338019c80cf20d37069f01a881aee0d0e06c701851792c055e42148f2510818882e0306011d50c9c89e66fed0400420c05488200210a40c1c12e6080085c542ec01768095a1784666b040042e2ac63c184e9e5606bbadf4419bc068606b3812e50ba2842902ed055e8200217150bc80bce04b787a083cac055e420c040c8687a77c8344c19b93d0497fb466f01790b5ac17151a1e8689466f019c81ace0d7a0b5f85d18293217190c500a270871a17798a7415707878052650e285c79e20c10050b8c86ce06df038380e120e1607270e7093f7e847e447dac0b878900411421802b1d0bc22a7e080285c64206820fc158e85ee156f2e1f0a4d0ed75cfe876482612f008260c36799bf419082282076803b5014990eb23c16429c840450e70873a473b2365c1b3c06d00385038781c9c070e1e10a15d0159c07645dcb01d95166e3c196a670ace03b001d910aec3b9603b2a2cdc6a52a92c1d6d07655dd00eb69e0005c780ec03c081e0301d956a528764584b3506829323afd4166050614963515859b81d9561668d9e070b0d42c3b241001607417160ae804004200a14950a4c85c542e3219210ec007645aceacf8166b2308806cf038580e28071a1a40015e40eca8b3702cb0d4cd1d6cb4bc1dd121418141e05d5475f23afd0bac0bb702ee81884775c0ac642e8a15601ace86b4435aa1ad91adc8411466f019c00ce40ce7033a810481a1e0d26069b834f81aac06c10697819f81b1c06aa033a02a3c620885780206218c8096c064e4d4f213053f4c84a90423814a00eba84f542228139466b685b00afd05c642f10305812dc0c6702eaac4110bba06c14563233780aa0bad60802b52411ff0526429c840450e70873a473ba365c1b3c06d266030ace02a4b50782932ec49199c0534029c840450cda0738439ca1ce91cee8d970366836780da406dd06fb81b381c9c06e41d98a15d01d8c075908a081d7076d4886603b401da81dae87601db903ad9612e5dde0a4a85c5428205acc6dd0390503af2df81da4c1da81dae876003b40ed4c0a4a8eb654960883065da335203b323afd0eca8ebe44ff0dec0315eb7e20360ad7cc19bc0d676a5705254282017150ec036e81c828738c6fc0302903af2df9c1d7ebb3f48db233e9300a8cde068781b0474be13060b8cb997023c2cc850c88864544638343d18be0cde04fda1b1412ec2f466f3f076a03ac81da022820760076301d700a4abb1f44330ec8d612e0ed75d898eb68292a3b1d1dae8a0765893b1654960cd4865da0525476ba3af90eca85026a530eb6476ba14950a08e842748288e703b50ead41d8c075c1d8021da022823b044a5f096e027aa13d918dc235a0ec007591bad8de88292c14950b8a91411d73221980ed0076003ac8eba01d8ebae9429685be1639006c5466f0343c0d4404c2502701581157e85da738137a0653333410ec933960a4d05265d69a13f80a120a0f03b4014950ec00759076ba3af90cd236e803b22dec467c28ec746cf03859a8341d8075763acc43ef2ca3c6518b46b0fcb07590763aca3c6518b4640ec93014429899658337219c50ce89e93466f019c80cea0d7706c7035b99eb414950ed03ab6429681d65bd041d65bba415d06b3a8d9e03670369c1b7c0e16038a01c681c9c114103b001d641d8c075c03b40ea48bbbc10050a4c88be05b3023e910ac04114ed92dc9d08320836041b815e918ae335b4238044cd144e403e0a4a855c184b8ca3c1dae86691d260dba00802852642e321d9166fab35103b2a15e474c08b0f1a5e017550bac054a02ef02b190ab0041142090e9d01d7c8a0f2ef137a60310819150d8286c2466f019c00d2006a906b38349c1a7e0d5702bc0d670151e075d457da111408a410866be61d9a0c8a864442ec817982e8c149908da052013ed04461d2805268362a363919bc06720687819c5cc6c16d80a2c12461b1c8672639918e267d506700339035d81af40c060c2904014208a40a111bc085713ed39fb427f01da822823a1942ba0d6751b3c0e4e075b21da00eb20760076301d706d223a2102932e8981daeb6e80e542df806fce37ed075fa141475f41499141c0508075fade4c75f42198605284381b7403b1d1daeb02e19be876483b401d800eb20ec603ae03ad96d223a0c076badba03294390519a235348293228380a100ebf475f2c5b8236c3a0319c837f58433010e01d8e876459bea15d9cfe4cdf56110c0ba738885741cf821d640ed0076003b50e7c875b4bd90200445046d7e94be0a4a89bf0200223f973ca844d02270241c0f000f07186ba60683b401da873c2973b1d6d05c543b003ad93d1639d9433a27a096546dd5673ae94be6fb27f266540de2e0cdc8671433a27a0919bc0672033a835dcf46cd060613c23fd0a4c8a27029e21488147e048844e3811804ef41d700ec0e6d21c9c0736616905c542e8acbfd179c5ada080285c6463d031ec0baa85e102b1210b055bc1d640a4ab998452b814b42e760790078f83c58734077fe1c0e0e46087322e1d11fe85264324acca922128665329705255ccca27fc0a02078943c42df259e9cde8078bc1da9cc7c1b051b0e86c4466f0339c0cea066e0345342783b40e63075b41ad5bf8ce60110cc052547630e60c1dae866908a08dba1814c10e01d8eb59e66fd114172f50526451f827ed0a7890e91bed04004200a14950b8a86485c778e4b908040412076303b5d0cd216b31b3e8e4140ebc87655859a36780d9c06fc0208ae541236c8cfa433f233f919bc0672033a835dc0d7c06c1035a81b200c8a86444d08019393a14065e1b600c4782e2a192108f2847844530231c72708cfa433f233f919bc0672033a835dc0d7c06c1035a81b200c8a86444d08019392550865e6d8108fe42932121508ca0ebf451f812e813f68c5f1b2206448200214950b8a8648476ba19a42d6636e802062e414723091b6467d219f919fc8cde0339019d41aee06c1035a81b20d0bc23f90a4a8648423ca11e108c808ce1990ad8951a1e868943452122819bc06720673834d80d3a0d8732af0679433e272e819bc067503620191539686efa11fc85c5423ca11e108a804640242a33e919bc06c1096c019110ba28bc6236504004292a3b1871788a5f08db233e90cfc8cde03390343c0d440671035a8e3240818976502e2a1d7971b4386a1d7d04004293217150984b14b0260a3afd12de0429051f8174512ac05da03aea5ef8157c0a277013040042010da080984b14b1b2b01d9512ae0ebf4763ac2cd1d7c8d9e67a70400447f217196d22387c5b6085e346f2a8766423c2e2041d7cb8071c50a20b8114c04560c02812150eca84651859a18a01d7e8d9e0871a1749887c10010b8a91455b8a010310ce4177103372337d19ccb73f434d01a741b1c0cde03380339c6c7e0454033b01a101a1e0d56033c01aa80984b24942bc0257d144c85d902ed13a599c80d938115c17711b9fb2ec8200214990b8a875e5c2921390672037f5075fa28fc6c9c3867023c25ecc19ee840c467381a28098484c14256303782002231c70c0884f1b12a1305114e5e0e0800b040020621d950cdcb0b3466f036781a1e0def037e01305138c096613ed0400475f2e1110804368203b2ac2cd0c500d9e072701cd8191eb02e1bb88ec782e2ae0910cdc8cdf4bd9a33780ce03807033b019e40d080d0f069b8343808f284c24260a1148705204b945c70257d6c7e076443b2a2d980c50c90611fc85254bdd82798271c116a0800852642e2adf800818b807023c219e919eeb61e03380339c2f7c075d434281a280d480a270261213056296095f421483afd0bb40a3f055f014f12fd83b1e080088cf0427823386c4a87664260a3afd0d148c7b0673833dc08f2845403b2ac2cd0c50758a0cac14c262dc35406f1f0d6703448c5242e2c14990f128a0e0f25040042e2ade9812ae04ac181c04c19bd8314b8260a1309096c096e4a150671485f377f86b3a1ad519bc0672033c8343c0cfcd4d20c78cdae1aee8d7a466f019c81ace06892ecb31ca646b0d7746bd233780ce4066e06b381a2460525d961b3c33e10f1905c6463d8c43d0c8c8c8e42f509911164c89c643140579821604118292a1469bdc431ec6ecac43e12ce5f661aee8d7a466f019c80cdcda420af22c9a30a0de9e1a1e868a466f0339c1b0e064543222319c0c646efa6eec868a4dbaa339c187c62066ee2852d02bab78282e2a19211a1e8689466f019c81ace0d7a0d08073642e8cd979b33ccd7c29e4c5b86a8011b619c80c52d0d148ce7067bb2ec82ba87a2c080085c5455fa15816e5e85520417b65f8f458dd69bbf410e1bb8cddbc32442afd0aa41f27456f8dd686c20cb020a4a89bf6ecd1ce61b7fb75c9badb77182932142447d41495137edd4a0cdc8674466f019d40d820d6e0322a7428944476c8208cdb81b8dc191912ecc7ae0b8c8b7a063b01641191c85ea3ebd045c092337250c8b1e8b02e2a6141654c06744f41219d4182c5d2a3b5e3ffa0b8ab7154b7c21b151b1c8cde033901a880ce206b502ba82afd65407a02080285c6441b8ad0054f4426c2266438e11fc866e466fa33780ce006760687819e0098284c248400259c096a08d752850120022d410010b8a85750f458dad065483294157f0bbe2267046102a68b0e98d481880187c1cf70e7126dd40c248cde026121ae8e81c15d46be836d33e6936e81b76adc35b7fc15d594cc10011ace8d6e466f019d41a1e0674228504004543830fc0c8a86c146c3a337819ce0d67034501a906cac04c14bc20abe820021b051b0eb6f5066f0339c08188d67034501a91b2b417150d828d87466f0339c1ace068a1b4b85d18324219150c88b02d430f2f669b6f8db8c2e2c17156dc21850433a24948ba5cdb7cc28415d4f27417150cdc8674466f019d41aee06c106b7019110c8a9a1005d7121a82e2a2e380aa432fb157f05254287012a40984971c132d0a2f09230721495a07228370a371d1b2e06d0070f01c3889ccda59b5942eb83094464d0cdc8671433a233780ce4067506bb836381adc057567a905750f45b611847f214950b8a91454bc6819c80cfc069d06bd046d808f0847942330cb2d090a866e433a2122819bc067502982343c1adc04c14261212d4134e732212de13060a4ab64c42950127463465dd26d1a149619f40cf60344b534852f85be10d8a8d8e466f019c80cf20d0f0338b3219817334e9b3f9cff822b0d9786cced9ea1c3e907f0b89045609658d979b32cd9b5236c8cfa467da601562dc0cde03380343c1aac06ba06bb8343982d411e50cf28cf7466f0339c0cdcd9062f1a1771257705c54322a30fc0c3c05d14e7b92bd82e8a359d0d6a8cde0339019e40cfc4aee1c2cd20262fc1222080085c54b5d81309098285d1420c02f3855f4115412ae729a080088fe4bc6811e108f284660417022999c8c10012596882e3899306e4345314b8200223f90a4ab61e023ca11e108a817bb1b128c1b908189086466f019d109280d0f069b835dc0cea05304261235b80994051104ab0c7a83094100111fc884f023201305090a97231a1f040042e2a19e519ee8cde0673819b81ace068a02062130909828956606f05753f310abf456f01548f93c100111fc8525452f85be10d8a8d8e4364233780ce40675033c819c419fc04795afb0478847fa19250b447012082290230dab304e58b711b6822b0115091c415d4efa4d7c566b21d926b4c35b003b22cf8567c08d9e06df038581c9c0ebe43108bdad0d8286c246c3a33780ce00ce7033701a401ace0d2706ab81ac41aec068a1ae92100111fc844d044f357b8200214950b8a8fff1ace01d756b6a0ebf431a0d6f420429a9e44b7012d8663c85d1420622878143e0546022c173882002171512ae04ac020621745097005565ecb05264283040a16518b41667c7052645078ca3120228738473ba365c0da406dd037233528293229d814cc0536053781d646b2a8dbe46cf0cf843b2414950a1c04a91a9424085353cb31e09c50525423f223ed08a408c71ab80d5d80f68862117b5a1b050d848cde033801a401a5c0d670693835d86af684e2431a0d5f02f7c851a666d35360a4b05c54275213a5095823d80ba3045d045b8baed1b2e070503852ecb8200acf85611033a106cf036d80db80709070b0d56c1d7c901b19a9263f830908dc74218010b40da02ee25a4f8ac68200210050a4a8fff0272018845ed686c14361233780ce0066e06938355c0d622ec704632104509120422021801031158c895705430275947b22bfa0b8a866e433a233780cea0d0f06b701309098284ac3b7f050e025489d688db332182cb0766847fa19251b8c0e460828216b40b5c17061d8eac1d1d7d34220ecd0525431081438095213a252583515446f811b808229929024421b850dc48d97036681b741b6e07081763847e8324a23ed2d9486dd46df22de81b2e0d9e0328a1b8587541d64692a076103b035068c4b1cff829323ad91d9c335919f0acf816110348006cf01d951b4e06dc06df01c240e28071a02bc8d2d469e48a6f688d0526599ba1418141e0ebf475f2188469c88cde06b38d3080ecc85960fb9b12d8200a17190c908d3e06ab035dc0d8206145a050d0956208875d42cb01d99697834c242eaa1ad90bac054a02ef0339c50188ac64355019540ab005780208a1048088a0a8f0210a11482bf417150b8cb4bc02eaa17583312c4b6080285c64c42a17a80bd20a960fb88b268292a1499316234a1199ba1418141e0ebf475f2146812ce3104463381838184e8d7746bd233780ce41cd332b105264537b4528378115782e2a19b90ce88cde033a8343c1aee0d6e0bf704c29a42223fd0c9285ad05af81f240b88b47b0390a1c890fd28d970366815240e4a0e1f0c4b0ad69a3d214286900347b1f1f0b6602e221c851b2e072566a30b3768e9308819a88d1d81f1cd0d2166e07601a132cc0c668806c14362233780cea066e033e346683b481da80e82075903b4346488db02cdd990c3b380a4ab35919f0acf8161100d9e181701b701b7c0709070b0cd44688c98b1076ba19a431c434505a1307658200a3ad90eca88fb423f2d0950b2cd0ea0a4a8a0619f78792876ba14950cd234340c71010050eca97be475b223ed08fcb43917868766976c016580c2886020300a33b8292a1410684211b603b2ad099166e06c143622cc0c19bc06750337019f1990c2cdc0c8a861e061fa33b82cb2f47867d219f919fc8cde0339019d41aee06b503641dc686b381b14ee2c14990b8c861002700d005651885e8066b04045183e87394366872e83242309d0c28860203008a0d550180660091531048200a1499651888fb429a029b820228738439ca365c0d9a06f1037a8642408228a960222b3e885fb97e28292a281c1fdc33ea46cf33e1827f0832175ec1719310a189602eaa17784d34149914ec626e0e74cf5e66fab3590808a1ce10e748d9706cf01c281c9ccd3a2022ccee0c90b39a2b911dc53d0505c6472701cd83f7eb02e063d05de8647c33e90cfc8cfe466f019c80cea0d77035a81b202eba771a11fe85264324a16b40b5c075203bf01e741f4c07f403fb03f1d0f1c85760284817050e42b3951c8d0401447fa1499103e0410044f81140121c0f0603c303bd90eda857602848607447d41bd10dea8d97036681c840dc4073964ed05c54613a18510c145d7a0a12cca21b2e0d9e06cb0c25d9bf46014242c359d0d6a8d6e466f019c80cea0679033f019d1976423fd0c928c9e02da8c51c5c3417190c928c4e03129710870b308a82bb0c2206676b35906cf038599a741925191e8c8e431296db847fa192516f40b7b0328a12210c4a73f20a982c1e1b2c86ce4368a809d1b2e0d9e036901cd00e740e4f63790b6602a48b0782932192519ae066a0ca305c44861056e836724cfd1b3c0dc6039d0c318873428dc2984cd3c29341524312c7d5a141ec4ae080285c642b2a15910a940a96185b85d58200a10f1081a21de19f49976466f196d984ba15d80d9c8d9e667708ff46e3329386e3039180e74327521cd328c6525096709f1043805f704b6cc034192117dc18064351273e8f2b419251c8c073a31c93170221304a20bf0b0aa8390a39191b2e0d9e0370836f9976cc0a40982b30d0985040042120bdc183d436590d9c86d146cb836780da40734039d0393c605c1fc94647ac6d46372cb9208008478423ca213c105c10320800b1110b8b052544df813010a4a8a07329506dd037232ed8200217150cdc0d67658d05c543512351d0d488cde03390339c1ace0d7a06c3817452464309e1a0c0d37398f0b4f651d0478423ca100111fc88a7022a923885b381894587423fd0a4c8dc606ef81bd81c0e071d0390039181cbc32d2596b012210a4477ae11fe85264243014597cf414990c92b15d45c323278148c319a0b730400447f2233c90ec1c4415dcc2ce0ba285550819052543348ca2c65027dd20800852542e2a27fc654c329d466f0343c1aee0c2748e9030580ba286b446b7219c00cea0d0e033a061400ac08abf45530103109720418098132a30c2832a09950a91d90c007a4e2326040042b0279c855fc17151a9e0d67194885d1994581715650231c80ba32e185fcf0552206b233f09112e185fc30c1602a9057299468526988f047e8284b0a9970c2f0f82e2aca140c2892dc46bd2176898d41715175e05d80937856082e2ac9f5178e05e421f105c54613a79581af48abf433902f3889841711618c2e1e0b8a864842f201828178c04c14687a1a2919bc0ce703628361c0c9c8ca6190f06144613ac7d00c040cbf319708fe42e2a19216496848407570c9580c288c2758fa01808f30417151aee8d7a466f019c81a9e0d67034481745098285e46331321903b532368e9025ecd2f760b0f0e5e88d7831402d98117c10dc42a612fe8292a12a40a1c04c2575b04e8820021305098484b62e81323242e2a35dd63b244fe184e8c160200217150ba28d67435a21ad51adc8cde0338019c80cea0d0f0354035380ce804c1426121598095431cf081905264507014203d8c100111fc8648422702278120e0f0702030c7f11ace86b4435aa5d2419bc067003390343c1aee0d0e069783638098286144613ac7d00c0404b9482221979883417150ba2b1f446bba33780d4c0d4f02b3287c82e2a19210c288c274301017900c145c6a4b668bd60314197c847f214950b8a864842e8a18280bc804c14687a1a2519bc0672036281a740c9c8a16050b85308200235dd1af48cde0339019b80d1204c14261225bcba041001109c04290ae306890b5d9145830082558887410011ace8d6e466f019d41a1e06a2033a01305157ea04e2f090c8e58dc8c8f86472c6d4647c17190c928c76031e301c82e321925189c062502eaa18e8328c17191c9c073606472323d0c7841161aee8d7a466f019c81ace0689583b08fe4292a359d0d6a8cde0339034dc0cfc11b6282305160a7911612ebb0400447f221f808802b9a11fe85264324a28bc09205a1a0a4a89bf021c0309d3d04c60250fc134a0a4a852e08db25c5c613c19d08c9c2fb83e6c183048ec0c2746bd2c5bd895414990c9285b402e221c850e448d97036681ce01cf406514517818944c92438e329a19262d74c51a19f4867e466f019c81a1e0671035ab14b847fa1925091088c6437221b481cee0651431282d9c583cc5402934891911b41cd11cde8d970369036580dc206e0409507f247f701e495258404661f4852233030def037d0271c27741715605204c158a31dbf824c0b7f8200213052d76c1d60b8c8649538c8a4b0448c0651447da18980dba86de43702365c0d9a06d206f701be41cde09c70647a96cc319213ba0aecc2a60eca9df46209311f08fd05c546bba35e919bc067203370359c0d12185002e8a25b8260c874c47fc23fd3b46045c09110526451f8bae80a7888fb48978e079859a36781b7c0736616d09470252097f863d9f5e9881b0e58324aa4b03f2e2fc14328a36f916ce7d160a4a8a3713dd0621190f08ff45b382e1916f60488422e0b82144041c501c5ec3b611fe864946e3039180e7404884b670b86836ea1b791b2e06cd0713038b80af4161a1b2e1cd2085424da11fe96ca487322dec16dc122208028fff057b022f861668b67062b01675161c865c44efa157008400acf0a9d052543b62c349619e852d61390525423b214b0477c19e519ec8cf7466f019c819ce0d6706bd01a9120d423fd60fa1926080288ff4ff707efd3f920d9e047da11f91b8c045c022f0122108d810460ab2104608fc845c3b7d302e191f08ff4324a37181c8c073a087322e1d16ce05b460f73097047fa60743026308a423f223ed1b3c0dc6072304399170e848e024c04888292a297c2df086c549549d0698460401847fa1c291c2c8d9706cf01b841c8c10e645c3a16d8b1ac10e4087410461c9c0736606d08ff4324a1c951c9c8d9706cf01c841b8c073a087322e1d0b6c05b50873848882e2a25b8097c05d1462309d6825b040c8324219340ea807800b5fa5c5c8db410010cdc06860362810312df00456023ca72990cf48cf6467ba5e340ce0067206738355c1aec0d7a03450130508ac040042e2a10082d7604180255012e50bc806124f768c0682002171508d00478433ca33dd19bc0ce703370359c0d1404c1425b025b8bb041001115c04794e53219e512ae451e12ae04ac0206225bc2e8c1719605c1fbf4647a15910aca85ee02f085d58bbe05c682e2a19110c8a8c662d9f04004433810d8206410011adc9788433a8219c086c5eae0b8c8649463d031dc0baa86240ca30768075b975d82fb07d982fb0ed782fb0fcf85f70ec7847fa14993b5a110946cf01b381b6c0dbe0733811f911f69dbe17f2a100511fe8649517e2bfcd08dc18fe023681260118c8b87420e01c890d9a06fe17fa232780cb425b30c831d920a3108ff4324a12210dc286e246cb81b340e420e3f05c3a2c7c198c2dfe5e1e17775fc7053c4c53997797f08ed78c7d08ff8292a19a45ee48eb717e0223fd5fa404884370a37191b2e0d9e036e81b385f8262aa3b468d9e0388839182212afc417e322decef6c17190c7c066642f60b2783ed22cbc7e342d98170c8b7b3155103b0803052557c606388137e2fb303b00bedd0f001f400fbd2f9c17ce81de057423d9e080085c54324229ec0a7c07c203ea81f350aba9e5643512351d0d488cde03390339c0d8a0d7a06c3993f868381a78e63cb88829e41d64fa0423fd117c047e436ea36f91b2e0d9e037081c442212848857c7a2d9932841499467e85154553052542e2a1921173e0616061703ab81e0e0fbf464321b051b0e8cde0673819b80d1406a40503810010a4a89bf1027061400982840c42148abf83ac81da97b7c209c206463881d6e052544dfaf628324219150c889d10461f018c49684305895d4211c084813e2080085c5432421d805e8a2adb17a4a29ec0a7c07d503e6a1f410fa2855d4c6c01a890d488614466f0339c0d8a0d870322a1911194c654e561487680fb99f7582eb05d582002100511fe85c55793a365c0dba047e447da114808dc08df0244237191b3c06ce0208a11745e588a7b053f81f350fa08f6642cd23bf9795262a0763c7d001ece87de574308ff437081ba40910840142e3211b816f608fb511b21b751b2e0e0f071301c600e64057902c8a17b85e24885e156d0526449b242c171041d640ed4bc325d8e7dc6080288ff429325c7822128d9e0367036d80db80dbe070701c241c2c0e4e023f223ed5dae2ecc5763840a0082288c642360237c0860042d027201221158c86e246e3a449d0d9a06d0029881bd40de01157075b81d801dae98e20292a19a40ecc8765475fa1d790c680596028d0259cc2741658c6c4100511fe845e0ed181045091084300370a2b191b2e058239fb2ec70200a171908228430558b04014206820fc310a0ac6455ba11b808e020024d5098718292a27fc3e0c892447fc23fd0a4c846d051f928b8c850688835c8bcf847fa14990c92aea057208b86c091086e1437121b911b2e06cd036901c080e420e3f073b814f1148c2e2231c908ff42e3219250c202e7b424c024bc125c2e85572282e190e42872246cb81b341b2c0dde037a01cb40dfc18fe0262813650a3089b742f68327860fc14990b8c86494308014f145328702464f0365c1bbc7456080288ff4293217190c928610024421b850dc48dc646e3a1b911b2e06cd06cf01b400da406da06eb01be00e040e37039081b601b6e06f50380838fc0e5c0def0378039dc098a2e4b029e228fc148c2e22047321945170c840d021688cb10cb2112b460fa1748258c14990c928531170c8ad0d2dd22e1a5c50ae194c7f2408c71bc1925117c2e394ed1ab8c11b3c0cb706ff0518847fa12210dc286e246cb81b341bf60721071fae2d847fa12603e8a768e0c9288be028c2327816ce5c320c928cb7170ca14610e3c86d21bff1fef0c930c7e442b05200c8105220ef5814f15c322e1a45328b6745531fdd0c9308ff4292a121809122c014667819a00cd20529052b014b414bc0a5f1602887315c083b5e11fe848d02480247964fcb07958fe2c9703b40b69c5b662df716fc8b7d51d5c2d841f7f074416c2079883a50b6103e6c23f911fe85c542e3219215b680f6743e201d300c9c86c546c721b2119bc0672033a8343c1a4c0671034881ad419fc048556ea218705b20047e445b01170091a0fb65268031196e3423fd0b8a85c656e203edd52582a7f165ea1148116c048d04eb29340095805d542f105d1820022dd85b78adbd0206220b8104e130a08d2b6d6080084e944eb2138912ae046a02062112166341d056c241001102c08170783841110ee486c546c7233780ce40d26035aad9e845b811f90dba8dbe56c82365c1b3c07380388ad30847fa17150b8c9baf4e6fa18700bb205d142f1017555b20047e445b0123526841b750dbc8dbe43702365c0d9a0d9e036901ce01cf40e460737ad24966d0b46c08fc86dd436f236f90dc08d970366836780da40d96071301ce01c5c0e7a0388839181cde057a1692218705a60076a0200a17190c202d51457b016d00b088c4e02eaa178815dc876202a68104508442d401640a33780cec0d0f069303af90800a50a04eb21309104e11665a802d375640210010b8a86c546c7233780ce40d0f0351019c40d6a2c1d453d814f84cf81576080085c543242251c094c07960793ab20827441ad560ec19210f640f6603db21ed54d861d4e0c9d05264324a14500c4cb2a209d28d264693a33780ce0066e06b381a2160ec17190c92a5b303232175558a6109b1387073f0328c23fd0b8c8452045b022dc091c045c0246893400baa85e203b0019210c92acea032721b151b1c8cde03390343c1a4c0671034881ad459f4acf2430e0438d4b668d9e10352327913a417151e4e0f6603db21ed54d8605d145439d5c82002171513ac84e944a38730109e02c8a583b05c5432423ffc0c2c0c2f030c01ee50fd8a6b20274a1a510d2c8672033a81ac80d588ec211fe85c64324aa4b054fe2cbd445b022dc091c045c0246893404e5605d5431e096cd45b88658064f09ae9363c23f90c90864e436321b210ce006750341033f8f01414990c92847e436ea1b791b7c86e046cb81b341b3c06d206cb01b981cf407110723039bc326c053c5653a2db84cae19460802864945c3281a90cca264914ee87dc5363c11f90dbc8dbe4366836780dcc0e460c9b0491847fa14990c928725439329c641b2e06cd036e81c080e420e3f0ff9847e82002171514f6053e03e1099f00fa2a5181eef19590c9d06c503b016f882bb0b1b10e4a872647272393d1b2e06cd06cf01b480dba0702071b81c841c7e0dc60368811f93ffc23ee0a4cac45436ea1b791b7c8dbf437027fb91b2e06cd06cf01b400da40e3e039c01b980e0c0e0707230385c1cde2c53029e2b055116cb13611fe85264324a1240145e16db170d08ff4324a1238091a0b865035233184e3a832e11fe85c6423f223ed116c048e022e0123449a005d545f78b0cd1b2e0705038501cd0153e2443191d04014324a36580dc20e3e10010104510be0430161282e1916fe8664066324658391239190d9a0d9e038303858153e2b1e45e099d6080085c54e73061400ba284c14261225bce72410050a4c85c64324a14c4198e06515222817554b6685ee05f7818940cb20ac75223049182ba0873145e026751daf08ff4292a14990c92aadf4286814c4091a0490028a01458145e091e11a4011f90dba86de46df236fd0dc08d970366836780da006d206cb01b501b5e06f406f7037d80e180e26038c01c940e700da6037301c181c3e0e2e039801c441c8c0e170737827180ca2865d15a2a1570579889be0ebb0fff15e4215d045e03b3e57862bbf47ff81f294be88bc21ffe07f95178215d83f3419255740a2f04c9b02e190aec057a06630199056861fee03b10adc41d6e076815610ae950a4a8f0e477d21dc10ee287724efa05d240a0474421f9e87b44292a14083be88f7e1ffe0fef075303bf80f3c0fa707b7a10050a4a85c64324a3ffc159c1df415a803fd90a0423df55b701eb556ec8b0f15bc0167515ec062102bc8321d18be07e455a1a30780cc805d542c8215280ab0056d4208a1780210c1ab93be4357a1ffe057a07ef216580fd4858442c2a2a5c316c100111fc852542e2a1921212e10a2030701215184e851c0224835dd1af68cde0673834781a9e06c5034f026b90c9c8530461f02498190e8ae742f30162008522aba0b8c86100ff7218e80baa909b02fc0323d0bc2056d0577856595a1264d90e64778c200c15e8567c87320bc205dd191f05254324a8bc1170c857406630199056082b05156d826fc080088fe55950ac6508100409024203ab83e801d320800852542e2a29ec0ba007c203ea83ebc0fb287d143e6a1e991ecc98b50eae214080c04751a561487600200a778c1dae876a0292a3adc0ed007590f8d03d591f6c8f67428118e1879b83edd0f9007f0077d1f408eb885c68200a17190c2029324647280b90bd40bd6026d027dc15dc9141044b876c80822842202192231c0ec4074103b501d80080085c555732251c094804a603b7093ac3ca41da04a9007590763a1d75457a86014d47267953998aab055a6aafe55ae07f247dba16683f44ab500fc285950fdb0b2f31012ad0076baab183b3411700b68047e436ea36f91b2e0d9e071f03918419681aa0b2c1d960ac88ac642ee8a9f83f123f3d0b2c3f1a1ffe0ff647ef22cbc0b2c07dd43f52117008fc86dd436f2365c0d9a0e260717015e80fc8854905b78584829322c3c4e32292c14eda237c08e02a7a153f814f10a3221cc4324aaa11116c047e436f236f90d9a0d9e0373038b81c8c2a885547a2db80b6806514663aa728200a1245170c841e058f816300b08a9ca0c92a9fc54ee8331c328c19254eca28f64328a2db9490c381d4ec68d9e045b036f823f41c410e228d9706cf036580dc20dbe1001047e8293217153252857602ba0a975148c2765551f245200ec4041202e682e780ea8078005c782e582d7e87ae496617a08324a18400ca2a8f645b7022d808fc86dd436f236f91b7e8d970366836780da00dee037301cb00e600e7a07230385c138e049145c32221c2daa0b1e13de0303c0c5c197211fe852642e3219250c20065d064f029184eca91480209022d808fc86dd436f236f91b2e06cd06cf037781c4c0718037901cb040d484c602d80247c485c1704430401d38155e05d542eb01d880f8c2a174c190f5e875b88f9521442a0c550801f8954123f3e0eb208fe49c0a223c242c19210c9c92d332b9061e150321809140414950c288d77435e233780ce00d170967a1b24218e261e0c92a9ee464f09d95116c047e46df236784398a06a42da016d81dae98a80fb5064947ff8194551ec88b6023f21b791b7c86cd06cf01b980e2229dd07fb21f755262059a0fd5232845b717018293219250c2008fb436ea1b791b7c8dbf46cb81b341b3c06d006cb01b501b5e06ed06ef01bd01bdc0df60380038980e30072d039901b981bae06f90383038b80e600e7a070381c441c8c0e17029e214644398a32842ba0a5ec53520651547b22db8116c049142220a68c57741925193c06651035216490b6815e6080285c64324a194551ec8b6e0206822d8112c0491420f0221c083a04c514c482c994f780ac742bca1755161c8bd602f403158136c09c648ef05c6430802abc0baa8c1f14bf0149112f409fa44e3218a84efc1499147e097b136d040142e3219250c200c5f0663819450ca40b6e05c3216e8162e058e14b3222d809228444020f02bb9158ea7bc32b504014208aa5890ab8a49e0c90a93213d289dec4f502946445b8a54c0c5c065c45ff84504529486144e7d0d778292a14990b8c85d20320228fc529284de030708d2c32441eb11eac859a0f61052642e32124550fc293c42e901901147e04fa044b843282e3218400baa8c7f04e3812c409da0aee4317015a432e41170ee9c19250ca2a8f642dc09c20248c1ce13f788d97046f81b7447dc2db852162921047da1b793a00a47a080288df058fa5b28200a17190dba86de46dfa8ca11b2e06cd0368015d81b2c0706070b810450ab027bc02eaa2a7c0bd22b1e1ffe0af6022e0167508fc86b0436f236f90cea06cd06cf01b101c5c0e4605c322c5c1dae8585430e031583a4c321e080286495432023ed0dba86de46df236fd1b2e06cd06cf01b401b2c06d406ef01bd01bdc0df6038001c300e300e3e039401cb40e7006e6037c81c181c3e0e2e0398039e80e220e46072b010450ca28652146683b5d0ed4a2f20b8a864847ff82fdc0bf80fef51942a2a90ae8055c02ac018454e488d7a457b019c81abc16761ffe28b743e528ca14be8a2aa0b8c8fff143d0a2a80fba859a03f5211700b70288002eaa156816fc2c9e0b8c861005b708ca1170ca89d0248a11704e48855a02eaa456c4ecc2bba080288ff42e3218400918287e02628a2204e48855a042f010c40baa8c1f04db0149141a489c64315019710bc0277e3ba68b1614400778118ac0b0e432e215a82a74456c0c522c3a0c20044615dd0c1602a9057087ff815700ab027244593a2bd808b805b802cea12450d5c8d5e466f019c80d8a0d7a03242193922820b7e4eb4215d0c87c100511fe85254324a3ffc11be04700208a7ef01b2c86cc436727e5c0ca28d970366836780ca406dd06eb01bc40e140e1e03908395c1cbe073c071f81c3408fc8452045b812380918280907f781fe40f3c0fa707fb21fa90f7c8f6f42cd014000c4228290fbb064854060321d0d828d86466f019c80d8a277146bd01939197e309e0b8c8fff03f22a07c159c0b7e02b6a9cc9180e0aaf0bab052542e2a17191ffe0a8608ad817550c5c05e20b85a44c417fe07a8425481438469e09d642e8a44f8693419210c641fd30c9d05c647ff81840170c90e642dd02c780ae827b742ae015d83a4c27bc02eaa18b8096405e20e7e2450417fe0c0f430a2267d1aee86bc46bd2261819bc0670033901a401a9e0d6703628349c1abc0d8602cea2cf94f8a27da13ef01da13ea417150c90861606170c87847f21921142c050c03d921884274c10010b8a8648432729f35094804a6330f05c542e8a30fc190e8632077381ec509c49a92080085c54324214f814fc07c203ea83ebc39f015c20b8c915b0563a1770176e73f24ef627a513d409ec10fb287d042cd07cd8292a9eb41e8c9eae0a4aa7aa04dfa7a2879b216683cc41ff90fd8859a1f7f07cc47c7216683e2414954ef8062e0e7e22ffc0c289e9306bba1af11af48cde0338019c84ee28d27034489dfd22621d2613c1a9e1c1f6c8f6747a7230fc095c050e13ad059a077b83a7c39cc1ed61e1c075803f0a73983dd43f3d0fc4859a0fb505d64ef10ffa43ef216687eb417150c90a771466f035dc184e8c163cc105c543242359c0d8a06ca02e8a19390c14066151f587f043e0c301cb9341925198e9d820802870248170e078293219254e9c08fb436ea36f91b2e0d9e071301c601c0e0e46029e219940b24857950e6216d05c34100511fe8fff046f810451b2c9f9706cb89cfd0dba0721058f011f9091c0b861d9f04014293219254e488d97036e81c0811f6853c446f819944e6410464e0c87320d988d9f4fcb81b340da00719038a97028200a1cd11cde8d970369036580dc040aa08028d96071301c6008228579046f8b2682e3218f048e227100bab072547272393d1b2e0d9e036901b741b8c06d140950624126406468293219251b7ca02e46cf0331c87d43ffc08881f920b8c8649533aa9bbd116c047e436ea1b791b7c86e046cb81b341b3c06d2071f01c940e7006e6073d01c441c8c0e6f132ba64d82932192549a026c9464f092e50c74222b116e214f1116e0a460332811f90dba86de46df21b811b2e06cd06cf01b481bbc0dee039c0375c0de406f9039601cc01c8c206a473781318488485b61203044cd19d49a1916dc9b060b8c88fb528307d6036ec1ed90b2a1ed649c686495283289d04b66a618032c269b8200a18f011be0c8e4208a2fbc4d60a69111ff07ec42ca87f08200a184015dc871043892365c0da00d96071f0391c08229db0170d04ac09d50400430a27a4c1af498500206219c809544c66080288ff43b2a1d910aec0ec742ca81d9911be041146cb21b391b2e0d9e036e81c141c3c070d023f22a7809185c9a0c92865152d721ce94a8a8d9e20510d9703880aee83b2a16543b341f350fa085950fa30525522028731137e99be0a4ca3031254a14f1116c232808fd05265320222d808fc86dd436f236f90dc08d970366836780da40e3e039281ce00dcc0e7a070381c441c8c0e6f029e28ca14c9e8649464f092e50c74206a4ff7016d80c202bba0b8c86494328a2db84c9226470bab0624084d865c9065a18f03fdc5c060b8c8c7a064722f584fd423fd0a4c86495254a15d049a0261d464f092e50c74222b116e214f1116e05210523011f90dba86de46df2365c0d9a0d9e06ef037b81bae06f2037c81cb040d484c604e38247c0b6c242e2fa924e342f109419118e0eb74c2d0625031425ae83a081da80c92a60c4814211c01b3c0720072301ce8b91495144b5c865205b701da00eb298163eda1de211fc852543242974d142c050c03e103dd90f6489fe12f5094b90f9084221285097cc0f8885760f8d227412d9a15440c3818c00274261401a4e9270157f0401447fa19250c7808df0208a36590d9c9fc90fcb8365c1b3c06dd0382838780e68070d023f22a784b66848c032c05c983e341001080285c552d7a29ec0a7c0a7f07bba96dd0c7808df0208a36593f921f9706cb81f350fa086dd039a0157508fca5b346a3211480c38067006ab8afb9289011f908a4045c4a5710df0b8d041145c3242a86cb495212d44192548c08651422e01ce13e8c11fa080288ff4324a9615084404115297236590d9c9f97031e0365c1b3c24604fe481b741bac06f10382838780e68070d05b7011f909640a9e0323212300cb009a60b9301f690f68a56842548f4f8200a23fd0c92a538431e0237c45b8841145b7036590d9c9f970fe48365c1b3c06dd0382838780e68070d023f22a780c8c848c032c05c984ac487b452850192148ec18500f93a13090c185c66080288ff4324a18f011be0c8e432328b7108228bef032c818940cb00d9643672365c1b3c06dd0382838780e1a047e454f02b380918056d0fb5052544ff814043d8c1925116e047e436ea1b791b2e06cd06f701ce00df209c70328a18984ef41d994a24047e422e094bd0eca84004eae291d8b97c5c78763c1005082292b611cd040042e2a29ec0a7c0a7f03e821f454a3007cd45f7889d0191c8c8f462f818700b128afb4356a33786ab419210aba9d5b435127959197e4c8e0c9286dd46df2365c1b3c0e3e039c03918b91410010b8a84ac04ab90358200a192511f686dd46df21b811b2e0d9e0369036581c4c0718071f01ce01c8c0e6f0208a194516dc0b8645bfa18f049da864643128579831e01568593423f90a4a89ff04bfa343d19bc0cfa06971f8582e32175548ac87254393239391c9e8b6e06cb81b341b3c06d2036e81c841c7e0dc60368811f944ca23ee0b8c85d2125c891590c480b6e1264089d0323491c42136065c4b8581cf11cf48e7b46cb81b341b3c06e1039901b784418247308fd08ff429321925193c227a4663833180a788e074382236780da40dbe0392011f9091c2e1a080288ff4293217190c929d681181861f80a7884115194011f911f688b7024701170085a08de046f843990b888d9e0390a1c890dd80e4e03988399c1b2e06cd06ef01bd00e0006f21241a17483ebc8cc70c8305c64324a175521c684b20c55a1960134c0c9e026288cb117ae8c8241a414920c9086714f2f1e82847da8008320c10050e688e6f46cb81b481b2c073203700104511f688df046f064185f78323917bc873446cb872882e3219250ca2a456439c21ce90ba40d9706cf0397cc55c10050c928651439c21ce50e748d970366836780dba0e660367040a03ebc88fb4fb88641820f0a9f8312017e0647c17b8563c27792dda271e0a4ca3d7023f21b750dbc8dbe46cb81b341b3c07380373039e81c0e053c4f0583adc1daea428439905c64324a184009a4899f465b18748292a8ca10ae809bf02002171548388a7b029f01f080faa0faf47ff076a03b024198f5f8614920a21e003e8007de42bb07e582e2a192548188b6e0328a19743e6a8b8e47450491503521d910ad2065c430e1f3f847fa17190c200b6e048f88fcd30e8267e1f3c857602db01f350922a06a42aea15a40ca41cfc4f2b21870f0b423fd0a4c864945b70247c0ca284d2452304c682e2a19211ace06c50365048ec2e8c14990c928b6e02db01945148c3d5e0c8a86444310224485b78b0e822302dbc248c287c2d948f3c292c23fd08a408b6045b8123808b8048c11e621cc850f81438180c48c60800852542e2a3b5d475823af428101da0477823a7453d829fc0fa086210322a44e057dc17150c908fff030b030bc192c07ec4322a1b090ce00d570358816c857d41ee40f700f66474f040042e2a251c094c192f1e6d238611cd08e344740114103ac88910fbac1495137e239c43101f3f83daa30fcf9fc149514ae0500028101ec80ee407b14fa0040a11ece8d9e0873215d83da423f90c908a16028603e390f64862139b704014293215d04606187e02e2243990a7884114390a1c891b3c232806cb81b341c1c0e160727023ed0e180e1f021808d740a4a85c542e321d91159c2350475f215b10a040bbf02eaa17880ba28d67466f01b040c8a86210ecb05d611a8a2b19150c0a9f4567074980ad88bff075f2188009584bd2153c11390ec90bb644eb21ae119ce1a56184ea25209918d77847fa1499091a0516023f213150dba8d971bbd18a745db0649472301ce821ce2e1a3c947dd211fe85264324a2e190920048e02da02db80a78a25d062f2194509620521303d0401446f0217c136c14920c9286dd46df241311b2e0d9e033281ce0ca64100511fe85c64324a11f911f688b6045b8123808b8041142e22439911bc072146cf0365c0db80731039b07d790dc206f4038003239450885e8113203278292423fd1c0e870446cf01b481b7c07243ad304015178044253b5a0d9e06db036f84594847e5127810343b7c231a11fe848d02481873847fa1925091091094ed681b85224e0d9e03232365c1b7c0e370390811f90b888659058305b9847fa8b3d1b3c206a4247016d008fc86de437021b340da4073007379d1186df01cc40e6c047e510b06468200a17190c9286ce06df01cc40e6c1f5e4208a11f90c8c85d2032d204882e2a17190c908c8e50172178817ac05d1426d0359d0d6a8cde0339035dc1b1c06144613a19390c1c06020f4908ff429328a7d1b3c0dbe047da24bc0930053c4c4e8b86847fa14991c0e0e46029e212685c3423fd0a4c90f11144236781b7c1da3047da24bc0a788e06438221b340da4071c0392016e45c3414990c928e07039d197982e3289e90c8c85d218bd08ff4247017000b6c047e512e8f4f847fa7d79405c0d9e023f21239035423fd0e6887364737a365c1b3c06d206cb01b841c7c0e460370011f911f6848e1001170c8200a11f911f6a002102328950085a26da11fe86de46df21b341b3c06f2072301349123e2e1a0802885f11cd0c274330a5bb86bbc23fd08fc84ec032321cd11b2e0d960370863f824441005448023fe18be1f8c0fe981da5108411b811be04884370a37191b2e0d9e036e81b382ef2104611fe88fb436ea365c0dc20e26038c012210af20b7b0b250aff170d0401447fa1c091c0c8e0746cb81b341b3c0d96037081cc01b7c0736023f223ed0c8ca0480208a11b0091088b7022e0c5e847da1b751b2e0dee06fb134382932868d0a6821b74415047e50e708fb847fa14990c928fff100a887d90b5c0b5e07f3284580cda0fee506103ded3e7c8c6603f7211c011f69f470b2504014293217191ffe21e644a70253c1e7c866d0808a3d1d0e72a0c2036681e551bee27de0a4ca1cb10e6219b420228738439d239dd1b2e0d9e036901b740d9c06e4023f223ed400421ce10e88ed78c7f022dc244483083e7c8c661ef508ff5001902887ff8ecf82e2a3ffc438821c60753213d8293219b476bc17153e7c8bc602f2831983cac21b945ab02d181f6e87503d070fff075321218292a14990b8c864947ff830dc0ff4866d07ff283080f80a1a945a30834c3f8c7cf918cc07f14238023ed2d9813f20b8c864947ff885110ba80c37032803abc0ff4a01510a38857943180fce42bb07cf81ffc9daf439b276b51b3c05b6072305c4847f223fd0a4c85c545e301798184e8d77466f033e81a3c216b0ed783ff941840c6603e021fc508e008fb436ea365c0dc20df6027e214640a400a3f024423d7d091209ae422484858200a23fd0e688e6f46cb81b481b2c06e10370011f911f6a00210a607f18200a23fd0fc09f1a4321076bd0e688e6f46cb81b481b2c06e10370011f911f6a00203f8a852918dc20c70f8105c542e8a816501042d5816ae1f400fc1210f42e2a3ffc402a211d0753084a01fec85ac02d2816a40fba8fde43f5284c40ba28d67466f01a88ea4410010b8a8bc602f28818c3cac0abf420622118b71417151ffe1f3e45e30179418cc1e5607ef216900fba9f07157f052545ab02d1816ae20cc4fa00834c7dbc14951ffe0fe645a302d5c0fdca0d31fdd08ff4324a3ffc41a885ad02d701d440f3a0fe6464f88054170c87214391239191b2e06cd06cf036580e600dbe039b011f911f6a0eb07bda11c0203607ee47b7283b41fdca02042f11f5e8292a1408fb9c10010802852542e2a171941840fee4faf27efc0c8c85e202e901f710ba2a04806b3a104513fe0cde02110343c0d44204e0819075c41a10a073ee708fb4b6609fa87ff881d41d9ea0c0418b1f400fc30649464f172188550b87880d9d26823682378fffc830c3e7c80821dae852542801f9982f1082f518ce3b5e3e800ed74324231980c60064e4329082214140a0b1475fa11c03b3414990c9288fb436ea36f91b2e0d9e06f7037d80e700e070328a3afd0a4204fc429e2275c4e3414990c92847e436ea36f91b2e0d9e0376837d80e3007380328a3afd0ecc8521023802de8411409fb4ceea25e9135e7db216f40558164f04014293219250f788fb74238023ed0dba8d9706fb0383c0e3007380328a2de80a420b2744fda10c455b4190840202015101fa1d041d8e85c5502e22f180bca1e563d0705264324a381c1c8c073a029e243c85c3410010b8a8bc602f2879580aba8415157f05c542e8a7eb11ace8cde068781a881aee0c274292a27fc30a0204e0b9b9dfa8200221bc0ac084180985047e500108fb822f0117462f4100511fe84884473222d81b6e9d120823202042f107d791b3c0dc61013880b808fc88fb4200a80cc4064104611bc3afe11fe88b60244211b475fc17190dba86e046cb81b480e4a0e6f3eb705c646cb21b451b2e06d2039a0393cfadc17150c9085d146b3a1ad119bc067006bb81b00184e865e0c7105c5433a27a090cea0bc62e950fff0fdfa7f241b3c0dc6070381c740e400e460ff7011f911f69ffe1d9f046d3f5b0401447fa237cfd7c7eb4208c100511fe85264324a7f2d0aec1fe90208a11b011be0488424701234170c853c43328b7f837027f710da40bef07378c8e847fa14990c92847e447da1178116c04884497812600a788b86465b85b982e321b750dc08d97036901c941cde05d542fc0c8e82e2a1b151b1c8cde0339035dc0d6a18d4184f08ff4c0e9f7082e3236590da28d97036901cd01c9e177c191d0636031a9fac839b07d7917de323a080288ff439c21ce91cee8d9706cf01b480dba06ce0372011f911f684114237022d8244417150c9085d14fcea359d0cbc656e11fc8525450f840790c4404f2051b013a5115e12160b8a85d14637a4c5035a4319cfba42a9855fc23fd1b2c86ce46cb836780dba0dc6023f223ed08b8046e09110526427f014240a0c0a0f0fc207dd076bc7c3c27ac1715178c0c2746bba35e919bc06720362836181dae86484633818c00c8a92880f631df40c891f440c910c6603189f35846f8411823f24399091c44260aec1dea11fe85264324a37180dd40e07072301ce80ca28a4605bd042c00a789936091105c6472701cd80baa8c8e42ee064682eaa365c392c2d980a9205c44390a1c891b2e06cd03860387c943c18a0117c0646423f239bd0da41b820e308d970dbb10e8170d1f3543251f4185b3865c8f2185c583a09f1a8efa06458292a17150ba28d67466f035dc184e8a070cb69cf78f181e3a8f93a18303e5a05c54b5c22afd3ce2789e0aa21e7f4292a78953d8c05003c75040042e2a79583d040c2742b022afd1aee8aa6066f010311ace05450ba307680292a3b5d0cd21e994f7527c411b1c8672033898508f871efc851b048582e2a19213df68bc6030501939194c7bce08008552060b07958184e855d46bba105419bc1e0a435305668f7d07a08c28417150c909ef2430002eb80c9c865e0f1e0c8682e2a17451adc8675033a18508324232980caa2bfa0b8a9e710f6307af83db405d146b3a33780d440d77035f01b04157e8c274f35a1544f50417150c909ed10f2b0309d157e86bc46bd21794f2e417150c908bc705e301828157e864e43522329819ce0d87190d06c546c7233780ce406a206bb81ad43bfa309e0b8a86484f5902afd0d4486a44f2b2337819ce0d6706c387a5c2e8c10010b8a9eaa42aa82f1c3cac1e820b97856082e2a17451ace8cde0351035dc0d8217370613a7a6d0a4a86484325065b50a0078960a4a8a0739ef1e930c281e7f830502f180c9c861e190d066e4338a33780ce40d770bff061486c7035b8ee2c1a891a8e9e56466f019c81ace06c506bd1dc58c280abf833727990338c15482e8c10010a4a85c54334818512d7092dc46bba33780cdc0d6702a9017450a8a5baa0b8a860005d782eb80ac09e163cad052543242193939ee865e02810311c643433780ce40d7706c71e5082e8a1ad50ce40d8e39f106700339035f81b0c0c864e6b1e0c83512351d19bc06720362835e82df0309e3a2c35de0a4a86690f24a4948c284489ce93c17150c909e300f1d219283c8005d14e7b8656c6b3c17153c768bae0322a7458360c4868c28417150c90864e4cb6a33781ace1bbe02e8a1915227841060b8a86c546c7233780ce40d77036081ad423c418520ba2913e0d4505c54324278680ba286b4435aa19c00ce406c006c7018e4f06c17150c000bae098c0c86832421a890d488cde067381b141b0e064e432f0c8688d30c8686530c478c710ed782002309d1aee8cde03370353c081888460ae50496090b0525450301495140e1e4a0b8a85604b988abf82e2a1581157e854845e3844fc69f41b051b0c8cde03390359c0d8a0d7a3b8d06100ef20b86847fa17190c2005be024c86604098a65ae16cc2bba136e84da421708968200a17190c20041142eaa27180bf41dd60292212f04fd425dc086484d817bd040142e3216150b0885e10ee501245083c05680a9d05264324a19680a2818b6184e85c5432421830182c064e482085d184b705d1847fa768c091086e143722365c0da40721073b81711170e9d600c930b6602a68584846f8b7f82e327674324c23fd0e689d9b221505c64324a323d0c8c85e9030d03318320c10050d9c0dbe047da11f908d840e20c32061a0c8d08ff439b239bd1b3c06d2072301b80170e849811f70401447fa17190c92910946cf036d81b7c06ee039881cd8315808fb423f211b00930046d049702319170e883e0390a1c891b2e06cd06ef01bd00e7006f20328a1345098c9d6e0323232390bb8317a0c92863a0331025ec26e41904323440bc23f423fd0918091f023f2171121d036fa0c8c8d9e0e6d0b67058301945198c191a0aa2753e11fc864842aea1a8919bc0cfa035681b14090a864e4235018d82c54751cc8cc1b151b1c8cde033901a880ce218502e6f17250abb04004292a17150cd2061446bba1af11af48cde0338019c80cdc0d1706b381a381a8e0d860e92a19150c8885d90e97229ec0a7c15760b8a85d142f2831982d708efa03a818508e7b8c278c4c85258200223f9099c8997421f04c4847f246d808f28478422a0121508cc1cbd43f803f7cb7c44928c28413140de8072d32d706cd0d990c5e0c8d05c54e85819150c88862022771d080b8b05c54cd122f980be0174639121db233be05a60fd104a9180d0672033f11b683668e7a82a482d9856b41c842e241499145e662219bc06c50306064e82e2a192139d8064e4362a363919bc0672036081ad431a819120b8a86484305019780ba29cd40c891850025604c284ab840c8c2896b383242359c0d8a6b0e080088fe422682278274c1915321613a60c60193a0e4a8d970e53052542810644889b8d678200217150cdc0d17068f0359c0ba2895e025701031130e5b262e7e184a11fc864847ff8285c09040906024f1824847f219210a18138a11fc85254249123982e2a19f12380867505e301b10322417150c908679467b219f119bc0672033a8359c1af406c40d0986448dc121d88e52c5e0c2614149538e806454360a1b091b0c8d874362233780ce006720673819d40cdc0cfa03480349c1af4068a033e0723d137e5afe38f61c850e44845040e821c4b38c10400447f21134089c23ba0a4a85264295071f9375e0ee7428287728271046d909d0710a0eb2052544df81001204284b6021b1c3688a081d6408009c1f0e35a5afd37748d7a4212131a8200270fc38841c4b0e30246d90cfc9805433901090086c5be608009c5b42120213c2e74130a08009c52466f0343c204284360c28810312ffa12e60800866e034301031097284362c2f1bd40801040042e2a179824a4096f0322210311b0e8436262705264747a141474741001187c06200dba84085084804360e1aa49480e821032080088fe4292a17150c9085d1435a21ad51adc86700339019d41a1c0d8e033a012e50c9c840c49698147410fc087f23d904b604b706ee838308c3e031006e28dd6c149538028528024e81270381a8cde068784085086c0741210d0690069706ef909c206320322227b91b0e847426270b8742e222decbd6c100111fc852542e2a192137ae843e043f8201809021bea0322213d00c6409e70ddf233780cf20d370477214c125b006543197052542e2a19210d8286c246c3233780ce0067206b386ef90d1c0699034e817450c940a37029822eb893641001379c06444360a361d19bc0ce7033701a28dd8c10010a4a8648427a018c813ce1bbe466f019e41a6e04784298210d80ca8040c4b8e864e82e2a19211ace06c5337f040043aa05afd1aee8d7a466f019c80cdc06890206210d8810c1001372623fa080088fe4292a17150c909b430327228dc0c6406444360a1b091b0c8cde0338019c819f40d670347035d80d3a05d14918a6e2c0a609b914226822784e7c100111fc91b6421f021fc132c301a360214960c908d264693a33780ce00d67036281b08d61c100111fc85254daca205c089c089e03c006d89137e1b6d0daf26a790c908d0f43452337819ce0d6703628361cd61c6470344e897f4687a1a2519bc067206970359c1af41a1013df064546c3a339c0d146a7a344e897f4cce8343d2450411208008525432426ca9081407540d9d226fc12fe8d0f4344a1a2919bc067206738359c0d8a0d7a06c3819150c889a10326f05c54362a363919bc0672036081ad40c8a998a0c89052543242689d137e097f4687a1a2919bc0ce703480359c0d8a0d870271066883238193a0a4a9b2544df825fd22185afe11fc852542e2a192135289aa00d8021724137e097f4687a1a210d12868a466f019c00ce40ce7067d01a400d8a0d76034e835e81b0e11b602710191131f2191c0242a19390a3c065e0298218490a1c301a0c909af248db233e90cfc8cfe4ced033780ce406750c8e01b040d6a06c835870400447f214950c909ad10322a1b050d8486c4466f019c00cea066e067d01a040d2006c50693819f009c4191c0274264350c9c8a4e050f01154090a840c4232011e1108c0b77092d0648461f01880358484e2434821a450d248cde03390339c0d820d8e035b06688327423f90a4a85c5432426aa40c8886c14362233780cea0cfa06b381b140d94067c02e8a19390c1419be45270287809cc06614242a1254477417153548863002e8a6a8c6b3c6a7c324433781a1e6a7a21541b86353a6a7a3458193a345014960c908d0f43452337819ce06c506c381915339a191234161a2743b10149534c406454360a1b091b0c86c4466f019c00ce406750337033e81a5c0d670362866150d000d7a033e046d834f28a4e0289193b82e2a192134e48c670319017453332193a0800852542e2a1921309c89ef4527828dc119c064e420626664345a85d1432a83058309410010a4a86484d2401911309c86c1436121b11149c0528051b833780ce006750337034b80d8a19854340019f013de864e44670329c345a103211fc852542e2a192118ce06320ce3846d83458064e432a0329c0c3a05d146b3a1ad119bc0670033c833fc1a1e0d2f0c0481215345a17aa4527897f8ce504008292a1b1519bc0d0f04df897f8292a17150c9099e504df825fd1a1e86894345233780ce40ce706b381b141af40d870322a19113420064e432f018c023c2184a0b8a864846530187431a8184a0a4a85c54324213850d2086914349233780ce40ce7069b835dc0d82067e06c701ad80c8a864448db067bc0c9c8632032f018c033ca05d145d7026fc309414950b8a8648432a032980c3a19e20cf281745137e48da0a4c8f7742828f668292a13c8137e14c20b4005a11f6d0649439c039fccaa4192119f4867e467f233780ce40675036081a440d900645432221389187c64de30b68b7b267f08a6048ba209823cc17150c90867e467f219c80cea06b50364045b82e8c100111fc85c5432221b050d8486c4466f019c00cea066e067d0359c0d720d27033e013a1139e86200453811540ba2848542062182808c80bcf4212847882e2a19150c888620031805d18292a28dc0c64103132770400447f218740c000645497a253450d8485b1048b019c025968d3f08c9810545474188018ce174616dc197232d8195f1e4d08fe467d034b8301212160a4c8649470381ce832a414f21bde06fc04e309f78328a291c29e444283814192119f48cfe466f019d41aee06c1036404844613c6544324465a0293426dd09b285ed183f0519051f864ec3ca423fd0a4c91270244214882234627e0c908d1e036299018362a4b30613c17a42eac6418362c1a244bfc14c10c888cbe147d06660ca306310c9d0a2e0ca30d77036081851194c19160e7416ce21cd04900a7906484687a1a250d148cde03390339c0d8a0d7a06c38309d0c2886454322219788d3419211a5c06c5027b218c8327423fd0a4c86494248028bc2dc62e1a1b3c371a0a4a8452045b83c9d0a04643a116c10460802864945a30616c082288b6023f261cd0dba904c45b70365c16f45bf2187c19054c8586458324215440aba86a246a3a33780ce406c506bd019390c18309e0c420645427521b090ce0349e0802885f021684dc866f0d268292a1408187c0a1f09d1064e4292a183484c4100511f6847e42361015824d18f08292a19210a040a1e0322a19110a608c3e065f064e847fa14990c92892f0523823ed0dba8dbe46cb836780e700e460328a2d9c5c34281c292c6360184e8614481f0634d0d828cde06b381b1483f435e931908672031896d685e305d182e2a19210c888645432f02f182d9a0bae0327242fc2e8c17782eac19211aee8d7a466f019c80d8a0d86089d064e82e2a19b90ce88cde033a81a881aee0d6e02aea1851175e17460aa2621e0822846c022509368360a45806c3414950a0006340c89109b062f10e38763a2cbc3b3416683b2c23fd0a4c910946cf036f811f68498049782e1d0a788724436907048293229b8c494281c0a4a85010f7505c642b2a6214176e17560a721011439c239d91b2e06d0036e81bc40de0047e4263188282aea476c6a3c1719158c85ea0acb186908030d870c8b0fb642cb0fb7847fa36590d9c8d9706cf01b740e420dc6023f25f282e241780303411f9225e439a08028b56023f223ed170e883f047322c7856341070107c267e0a4c86494370a1b891b2e06cd038101c840e02053c45c3a1994292423fd0c9286ce499fa367816f40dc6039d043992d9c12222dce10020800886f2fb506444360a33780d200d2e027084f68200a23fd2fa60411422e85e7108fc86dd436f2365c0d9a06e106f701be40e60048844e3827790b680b6e0276a12c0316414950b8a8648430b030b80ffc8f7f4334817d8140e051a04b38321d226c5f6211fc85254324228580f9886690a6109c709db06dd46df21b811b2e0d9e036901c940e700e46073797818385238591c2e8d9706cf01b400e4a07380723039b8bc0c149508ca0a3609eb0bee0abd0cfa433f233780ce40d0f035a85d7426143638b7c4337d0ce0343a0b8a866e4338a19d119bc0672033a8343c1aee0d8e06b7013092df005d142ec061483812381d0e088d9706cf01b480e4a0738039b01c90bc0c17f0613417190da297c94369017e017de0e4f0bab0435081917c102e2a1921185c061809ed04b109db08ff46cb21b391b2e0d9e036e8371821cc847e4247048886cb21b39267e8d9706cf01cd00e7416df21cd16b61a5d0bee0fbd09ff1d7f052643aea13803af410010a4a88ce023281031210c866e424e97868337219c519bc0672033c819f891e4122116f45b3a0ce81032080086b4435b235b90ce00ce7033a834bc0d2406742f3f17760801040c42708233827ac23fd21cc85c446cf01c850e448def06cb81b34138e06e1037305b54091088bf09230679489f176b8baea5d6d093a0d674bada337808a85ade0852103208f296eb0d1505c642d501711170e96df45f7817e02eac313c2eac2d5c08ba11fa0aea3b1e0cdc16c8081908fe4bb585cf919f4867e466f019c81a1e06712ecb0679467ba337819ce066e034501305080085c5425a842000ba296bb081906010ba305c542f916fd847f2359d0d6a8cde0339019e40cfc5cfa080085c54433810d808189381433a217c80be8067506b705d183242359d0d6a8cde0339035dc1b1c103e0ae410c68255040c82ec05d18242a46d808cc11e2140c14960d1496eb08f105b215fd040042b022afd2e5c854402aa103485d782f1c2e8c1510206417150ac08abf454382a9c2e8c171517ce05f10ba30ace0adb16f8491406a2866f0cfa8328a2db8b8641755225c323a0aec1d922108363a0d1086700d1d04c14327248a0687c4b3067d41840117e5c020b8c8649463b831e80ca285d5439d2367872742dfc5c3419251b2c86ce46cb836780e78073a298b05b402e0015e42c8418400922844415dd16e821cd05f40ba307380ca30b5702d50f178338840c8292a1921199e41ca0d8a8d8e466f019c81a1e1145425504c2866f06ca8323213e44ef4339c67bc2a98206419905bfc367870b410d810ce14684929040c85bd065182ba815442db4309e0c928c8f464721964198c19461aee8cde03530353c840c3618322410050d9806f90208a1074083813b6187e174616dc19460c3c1d960dba8d971bed104c11f716c00801040042e2a19211a3c0d6702e8a41c417f412a609ad05c5432422fdc0bf8184a095a130a0ce41a260b681222222218520cf211e619bc0d0f09830b66298f0400447f214950b8a86484b0f224dc0a50052a024e812702c4c16844205010f810fc087f03aa020182d2a969b45c702eb80c004c960c9092cf466f01b040c8a8ca625ab16880967a33780d080d0f0346835dc0d8204cd03092191525a68c3e287105c545c712d982e2242ac328c1715236c8cfa467da19f919fc8cde0338019c80cea0679068781a881aee06c1033c01ad40d9006444322a18702cda8b8f23e10400447fa14990b8a86484324a3ffc266e8bf70653019390cba0630081f218c80c6205d142ba03ddd0fa28a7b029f03a5c1dde0f8603e903e9d0fac07d802020203c157c08d703e6a23bd0b420452026123e79095009ce0804214142c680651439c239dd1b2e06d2037c01c840dc809df453701450170e8b7b0911052642da8145421cc90dd13bf08ff4293219250a4005210244219450dc886d21cef040042e2a1290094a074408db21838218233ee080085c54b0ba201c101c05ca02e614ee82e2a19212bd815f80b01857950bf80bfa05c782e580c24955646bba35e919bc0672067b011e108f288a62a4d0400447f221f810fe075404030101426fe14ee460b844f492fc100111fc85c5432422fdc2bca887e043f82018080a137f093294ee82002171514f60404040781724172e52de080091c2023c211e52b8888a609bf85559182e125202062213c08500426095d218c02b8e95d0466f034782b9813560c9086c10322a32989c6c19211a2e06c504c3a1808327418491af48672228b04004292a19212aec95990ad705310254a064e4a8f21874297884160417054ac1a2e0d6704c3a41c4099c8612481b868e8200223f90b8a92930943048c42434129a0242a4d08130e8465023301031131e082f099104b4c0ba2861249660d67832424b842b1a865602648470d1a2e8cde034c01b04144c84e60c8b08fe4292a17150c9094c40ab7a337819f40d17068f0359c0d94048544c3a174520e2051c0493812540c0409ae432721798330c552d2ad014c40ab7a33782a4c86002aab05254324234dc0d8205304322a14748d3410010b8a8648432b0555519bc06be03608191509cc0bae0623a4b4c08ac155649290497d084c10322a2451a211fc85c54324233e80d8a15264242a1939171c092723e70400447f217152a6692860242a1190124e04650233047642a728cde03370549908188b8e04179336832421b04246c06444322a195098c414950c9094c40952819392a3c861d0a93233781a6e123602982147096f423f90a4a8cfa068f0359c090a9071028e121e8292a19150d8286c246c3233780ce00672067d01b240d3a126b0a61040042e2a1921101c080f0a7fa2fdc0bf80c970309235dd1af48cde0339035fc19ec0d86023c24ab0322410010b8a85d148e10359d0d688478466f019c0109e08cf0467010980d820d1f036004050955c10010b8a94c8453d85349080088fe42e2a19210812087e043f81d50090205d148e1047cc1ace86b5423ca33780ce406760360836380c8a864e457b949e875b94688324219150d8286c2466f019c00d8a06c90657864e875b94b782d301524985c1970328c23f90a4a86c54364233780cea0d37067f14118324218780ca80c3e0a0c845a8200223f90b8a864849c2052750814087e043f81d50090205d148e1047cc1ace86b5423ca33780ce406760360836380c8a864e430f030f822d4100111fc852542e2a192128d0853e0a2f22af90d448d4646a3a1a910d4a8cde0338019c819ce0675067d035fc0d320d7e034e835e819ee0d87068b011e108f286444322a51c4090a851c0232811980a608639432a013980c1a0a2649f28612847f214950c908454045381228188e85304653127a8200217150c90840c43372464119bc0bf702fe035dc3094100111fc852542e2a19211ffe0a7a053f83a5c1dde0f8603e903e9d0faa07d603ec01f35278e861c0a14a50c4271a8cde0362819390a3a1437029821228143c0510023ca19e919ee8670067381a140d14095f0985069c434ea19c00ce40d7e067b138b8324232980c3c07d042d304e2008f2933919ed08fe4292a1921281e861e032a030f82832045a023ca19e519ec8cde0339033e80d3a504611fc8525433b233b919bc0670067d01a70090a851c0a6108fe4324250080c9c86c54364233780cea06790360833f808f093910c8908fe4292a14740c1a13f0023ca19e519ec8cde0339033e81a2e0d1e034e835e8090a853049e486128292a4f9119bc0d0f034c034dc1aee0530430921398144c84ca098508fe467d0345c1a3c048549ea04a950c24920f46bd2249c0ce404d643448261d131e130a11fc852549e4814c10d3a8672067b01a2408f08927084184d688e18112426b423f90a4a86484322a1b050d848d86436224b2d19bc06700339019d408a40cef067d0345c1a3c06c506770355c0d3a0d7a033e011e127400485428e0249c0a6093a50327218342388184a0a4a864846570287c0af8116a11fc8525424001150091407d04298216980a3408d7458783e790a920b66261712710a61048542328119898c41228298419e40d7c0479422a0229c623c3e7908a4054905b312fe82ba01d040ec404004853040c82e2a2e38171e05c802e481728258a11a508c8011e108f2935b4200223f9080a08cf046704d09091413610322a1b050d848d86466f019c00ce406c5036481a748ce417150c3a0bae097d04a9426301912080088fe4206221f810fe048108f984d350c400c3f08f0211690d8a8cde0ced06484322a1b051b0c8cde033901b141af4064e4300133784e304fc82002101408c84b7a1b2c86ce46cb836780e42073a208d067206bd018383094100111fc85c543242469408f084794453020b825bc892702328119826448bae030004b840c8a91f3245512280c9d1311430e84be80c8893184306818491af48672034484c28324219390c7286c6433806c0867381a28261410010c8a92f44362220b80cea4b6a260a10500873236780e280e2f25ff06e146e32365c1b3c0716038a015e82c242c3925608716481b10508360a361919bc06720362835e88f841915176c86c243380d6f82e32152416cc10af02e0a1c851c8c8d9706cf01c600e4a0e160593a17550bd2158a0b8a8bae0300928f847f24740242c1581222018520cf811e60c1c47b20cec06c108f7064589698497c8f6419210c1a1071485f864e868f0359c20e2135a19bc35de0d8286c4466f019d419f4067c25770400447f22058089a044e048381e001e0e4926236411c008db0479832222f3d0d828cde0d7306cc43668db786cb81b340e180e1f227310e6458723678717c3378687c2338955418e43224233c31cc337833cc115808aa311e109c13520a4a851d0306818491aee8d7b466f0339c19f4069e08db053083242345d0d188cde0673835dc1b1e46020a4a8648432a014440c8a89874360a337868bc12210a7890e90dc30c3e0c9d0ace15ad0648467d233f919bc067506bb81b040d9006124322a18340ca8193a08700abe46a3a1a950ce4067506bd034580c2489a7098306701a8d06a5433a8345826141330513423f90a4a851c052701215122c32be182e125f4360a33781a3c04b509ab05c54324219110c8a85e60318013551a3c8d1f466f019c0246c86c6234d06484337219c519bc06720360848d91b1c46a619bc19ba238423be0b8a923e45e3019110d8286c4466f019d419f4067c247911b208e0046d823c419390c601986092814c208188464090b05c546bb81b040c248bc60c8905c543242489c0c248bc60305019110c9c86c1466f06c58324235dd1af48cde033901b141b0c064e43180644849384d6820621198114c12160c90866e4338a33780ce40d770360836380c248644432f064e8324247fd19bc0cfa0362846d80c9c8478467b219f10ce4067506bd01b100c24865e0c890648433c835dc0d820478430921911236c865e067f219390cea1b220a4a851d030691ec82e2a4608324430fc0c40116a0b8a84d6468f2347d19bc067006bb81b040d6806124322a2eb82e8c17150c908bae030e84764327419c81af4474a0a4a851d03068184909ac8d77466f0d1e8307015d4613c17150c908cfa433f233f919bc0672033a835dc0d8206b503641184826b213244c3c4695182e0648433ca33d90cf88cde0339019d40d8a0d7a036211aa847f21495093a049c090b0648467d233f919bc067506bb81b040d9006124322219150c600ca60c9d05c5433ca44fd0b8a867c48bf219d4175c06c40c8b08fe4292a1921091409160298214740c9c861d21f30400421a021b8206417150c90866e4338a19d119bc0672033a835dc0d820d8e06b7019150ba28bae030e818490c1a193a0b8a8648433ca33d90cf88cde0339019d41ace06c506bd01b100ba286124322a18340c3a193a11fc852542e2a19e40d8204784322a1274187e048542e8a19f90ce41ad619bc067206b381b141af442420b8c8bbf22930bee02fb07e18200a14990b8c8a9602a5010450baa885f0218015910bd004dc426ea1380262c178432e44500292c33780cdc103208008671034484200206426fc292c13783af4174519bc359e0c24910b1b0d0c660ba3061e0c8b0ace15af11340d850cde0d8306c1466f0d2e83380d578324a1840854c181432e41a24260c36786df417190bd205e80ccd1028023f2271c09dc231a0a4c86494370a1b911b2e06d2038101c841cee053c42e222e1d0b6a43ca11fe8526424d043c50a7885b50382217110da41c92157e8d7a43390d478261218510d1286721af51036091108ff4293219251b8c0e07072301ce821cc848845c3a12680b7c053c465b8651841b099f8703853c83000caf855fa13050d4a86751a2d05c448610ad783328651847fa14990c9285be024d019450a78873846cb870286cf0e4682df0651872301ce8202217120b8c8e4e039b017550c8c85e9191f0d9e0df505264336810050b8c85c44390a1c891c8c8d970366836780e4a0e2e039b0323d0c8c85e902eaa15000a842c1e15dc17120a2232be0a4a8648481f041c830a441fc70fc19c01a3e13520d6a86721b1d08ff4293219250dc206e9039c108a82932145808b805b40248a2e1920fe1b9a2110149a0a4c8a770808a17090e708d970e430658181d073543668e2e82e2a19210cdc909e20dd05c54324233e920c48cde05fb817f081141719176e0bbe191f051d09a906a04350a33780ce00d77035a01b18207c41fa11fe85264324a16d80b6a04884328a11b8148e24da0800900511fd06720ce30987426404c282b30572825a04c18366872282e2a192120f085fc0838a4104327414950b8a864846132309d17ee06680c9d05c54324217f0828c14950b8a86484337219c50ce88cde0339019d41aee0d8e06b710568292a17150c908cfa433f233f919bc0672033a835dc0d6a06c8081f019390cd010410613a305c2e8c23fd0a4c893f02508488836ea36f91b2e0d9e039c0391820222e1e189c175611fc86484483864e8292a19a00c0018520a4a8ccf03068c27847da11f911be045e082306700d790d970dc305d14206235b90cea19d219bc06c10c89048e0b890d9706cf036581b7c0411446f88fb8200a1b381b7c0411446f08fb86cb8d9686bb8c268292a281c0bec130a0a4a8a1f04ff05308200a1b381b7c08fb423f2237808ba10460a4a851d030689ae829324004324c10050d9c0def037d01045138e045d09db0400447f23d98081884854338a19c833f433580cd81946

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 15629 19724 == pos 8 ||| neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 15629 19724 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103)) (b8 : f 8 = false) (b20 : f 20 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 41, 76, 79, 90, 113, 144, 168, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b38 b39 b45 b56 b72 b84 b103
