import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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

namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 738254851)))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 13087334531) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 37935634358277))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 1105927) (.fork (leaf 12644987756547) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 1122313)) (.fork (leaf 22541666164743) (.fork (leaf 22541666164741) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))) (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 118482109776551452418818180))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044))))) (.fork (.fork (.fork (leaf 1171471) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (leaf 96217938911367) (.fork (leaf 120295719893927177397289094) (leaf 79724190736521)))))) (.fork (.fork (.fork (.fork (leaf 114908697059465) (leaf 114908697043081)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 29139004465157) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 30238650327047)) (.fork (leaf 47832447049751) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48929945329673)))) (.fork (.fork (leaf 48932092846101) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 123318403422882320981606548)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595979))) (.fork (leaf 1812094987) (.fork (leaf 6107127819) (leaf 6107389979))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 10671579275)))) (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 121506840682651)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 122606352326811) (.fork (leaf 105014032031895) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 56628003266567)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 127005338443943))) (.fork (leaf 127005875314855) (.fork (leaf 127005338427527) (leaf 127005875298439)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 59926403915789))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 129966536164050399005032590))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (.fork (leaf 106114751783057) (leaf 132504104607919))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 1466419) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))) (.fork (.fork (.fork (.fork (leaf 33538661834789) (leaf 29140480991253)) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64324987297813)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65424767508519) (.fork (leaf 34638307680295) (leaf 34638307680279))) (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 65424633159703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135802505322675)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))) (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575921)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 55530505150469) (leaf 97926681115943860034904130)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 136617030250594996665729156) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137220976660575446774595718)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 128106595147913) (leaf 128106595131529)))) (.fork (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 99740291233316286277107722))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59929625469003))))) (.fork (.fork (.fork (leaf 51132458688525) (leaf 59929625468997)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029271347279) (leaf 52232238784527)) (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))))) (.fork (.fork (.fork (leaf 1712209) (leaf 53331750412365)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132505178579089)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 117112149942421)))))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 134705007239381)) (.fork (leaf 121510599237781) (.fork (leaf 134705007206549) (leaf 134704470204565)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (leaf 65426915254295)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 118211661586583) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538582734) (leaf 144476007398866557538517150))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555735073) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))) (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328208785445) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66527500738601))) (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205353373736))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016382146554406048989228) (leaf 139104396091621))) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834670))))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 141303419363565)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 141303419363561) (leaf 141303419347177))) (.fork (leaf 132507057856721) (.fork (leaf 141303419314385) (leaf 149916247450678124873580752))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 68727329300533) (leaf 112434676557187077582389332))) (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255266907))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003))))) (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4276489)))) (.fork (.fork (leaf 4227341) (leaf 4260111)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4325661)))) (.fork (.fork (leaf 4342045) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227385))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4292927)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4211027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227417)))) (.fork (.fork (leaf 4260185) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433)))))) (.fork (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4227437) (.fork (leaf 4260207) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4456847) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4424089) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133))) (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4538837) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4440541) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4473319)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14362501206) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 11274772520)))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 117659287601196) (leaf 11543470124))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996)))))) (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 14698315828)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12550848566))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 131953610063926) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))))) (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 117661435084876) (leaf 14698512460)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14698594390) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dbd11244a2a61a5a1fff199489cc42c5a1f2b0b698772c2d5629289994c34b43dd609eb04e98774c179609ab1494cc3c42e6931298600826942cc63c2905f1823f43cba080304508c10412f93c2984d28598c3ffe0bcd0bb182f143b9a15e50ffa831c42d4937c985968218c45920c6295e4c262c2c0933c993c08200a479334210b014f7263ffe0bcd044a8290c18c60cc705638246c163608070b0385c1c3b6a2ac985a6825d265932cc9046448b261486162304764b3263ae60b7304e982f4c17e6170b1064c226419b13f498624858c25e93094705a38246c3e3615c70b638a48246931fff12a4856dc2c1a0bbe92a4c7ffc141a0c0d0b3b4c5263ffe1757050687c5a5c930b5b046d8246c2d360cc70fe388a82449316fd04014f126109a162c9624c5834136d34498b788598c171a178d0afa4c12619361ec69024c318c19f22f8985638de26163615ba93c4c55742f593b89857887a9414c61f4504628e3825b130a6305b18c2243d7a1ea9062c4c6261a86089290c4c7a942c4a1e2511704da263e8a1d649344c2c6c184e08929544c22cc2ae6090b0b758f7c259130af10f528298c2f0a1f850eb24c2263d4a0a630fff85f34159a0b63046287af463620b150f6a4f426135217ac9684c2f8c1286094d04494e42615e21fff10788e8247c1316cd04044b8263a9a08929b04c774c3d6526098eb487862741308110f52834b414c61fff0fa2829343aca0b890f128334416c61ebd0f09831642fda0b829df8c34b414c61e3d049e82cd27be30af10f528298c3ffe162d06268293416c608090f1285df413b208c91f4085da42d6122f18ae98320279e3177b067d8246c193615c70f638a48261e30b7d0bd6483c63d4a0d2d053187ffc2c5a0c4d05b185df43c4a09d91f408764c3b3a0bc29cb8c298c2cc61fff0ba682b3416c617e305f18e9c6104616529538c86043d8d32719e98881c41a6d3c718600829843b4208409238c792c3ac9387185aa8251c12360afa9038cf08418013fb185788298c3ffe17490f6685dc416c63ea105594f6c62ffe0c6b047585d74154539b1858d834ea53630b9504764c6c6157a16830f094fac67e620b469758c248c11fa16529358c33143c253ab18404821cc159a1fd30ef582d8a5963177b047d8246c3e3615c705a38bcc241631f3106404fcc63e361fda9798c780c570216029398c7a9414c61fff04a98554c16c53d318600825843f4208409298c598c18c6306111208200a4263088d16f04f8c61a5a0a63055685ab416c53a318b2785f743c7d3231861083202446308010f52834b42ffe1fff0ef282f943fca09670eb38315c2cae09f70af78297c12be155f0baf8237c19be0901045687ab47f820ab70fe48fa4475a237509368ccb4418013ad186008767c65a32f0104c385a6c14c21da1054d8210271a31e1b048d87a6a61a31ea50eb887dc4190a1eb09ba8c26943d7226510ecf4ad46125a39510f1648d4615e21f710bb8826244aa3174904044e54615e20a630fff85b34159a2e5184048593416c52651860087ffc14c21da104da821043c36171b054d8246c3e36169b04a382f1c130e31010f018580c197a157d15c085e7c4b2239810f16496463ffe16cd05668bd8445c2092c9f48c300415e21ea504d28298c2ffe1fff0f298254c2aa61d530f328559416c61edf0b7587bac2da609d3055985bcc3f560cb305e585dc43b3e0b5d05ee87ae414c21da104da82d8410820c4f0f0d85c6c15360b19048d87c6c2d36094705e38261c3c0616030abe89a041a6a38610b978352416d21eb099f0c7b7411ba08ec9ef0c2b3445c12de1854d8e4043c36171b048d87c6c198e0bc714904bb86123636e186638218a4dc3091b05ad4eb863ffe0ccd046688b8615e20a630fff82934189a38e1840482d8c10e61fd30ef54fd86189a0b6297b0c2bc414c61fff0f95822ac2da609d30ed985bac2d96080905b18593415a93161840985a4c16c53e61848d8251a5cc31fff0fa68e18453021e2c9530c251c168e091b0f8d8321c2b8e16c712e04e1863ffe1f4d0f1a4c1863c36171b054d8246c3e36169b066382f1c130e25c091d0c20243d9a0b6296d0c2bc43d4a1fff05e485f24101131a1856682d8a434315b106444fa862da616ea9750c598c1726085305fa4ea862d4a15e49550c7ae4134932a18ee9832aa45430b2d11908598a5943177b1a50c246c2b8d24a184d2877243bea0b650bda8224a7e4309a50552827343b91272185968318c10c60a431ca048c8618c6086304118288c17c61f8304764a486165a166306318218c10860a431310ca10417c53a218b318210c2e261f749110ce7042cc53c218bd0879841081342185968318c10c60a4315204c0863aca20218b12820227f831d610ecf4bf06191208410fad87c6c2e352bc1843082102678316f104d2820a414520c889ae0cbe042c5925c198a08598a7383094705a38246c3e3615c70b638db0618c6086304218d50255831663064385a1c12361f1b04a38331c178e080306318218c10863e4097a0c331c18c537418b318251c168e091b0f8d8321c2b8e16c719204d50610460be292a0c288c3cb939418511823b252830bbd04764c50610c62e411f20c2e4c17c52e4185968318c10c61f831520c317411d9324186318890658823c41848982f8a58830b2d06318218c123a28418fe1823b2608315c50ffa8294c2bc92f818526820226f0308cd05b149e062f7a08ec9dc0c5a4410112b8185968598c177a1fbd1a804b6062fc60be29ac0c780c4b0326810b014e6063c6a29818f9585b4c3b952181864d833ea7d031ea5041282da413b1268185968598c19fa0afd0476876f417c52c818f52835142d520c589c40c2cb43c0616030bde8fc0619fa08ec9780c2cb413ba0cdd04764ec06165a16630f018580c2f7a087d1a80c23b411fa0be29c80c5a6c130d29018ee985eca620309a50b3185d4c11a60be29b00c5bc4134a16630ae28771416ca0c8905f18764415fa16389c00c23b4108209871000c5a6c1535) (ReplayFast.packedGroup 6 0xb1b06134e8d616c6089305668f122446b0c890fe385a6c11b534358b2782e844069383584928d702506b1e5d049182f8a406b0c01059687d9c2aae0b9f0efb820fc2c7e164f056e857742cc2380092eac200c2bb2095894eac200c63ab087d05f14875616ea1575068985d0a6dab09a50b318321c150e1687048d82c6c3e36093b045d82f1c72d20be3057e8ee927eab0b2d0f0d85c6c1536091b0f8d85a6c128e0bc704c38c40467912555855d85eec1772090498aac5ffc1a6e1eb70fee821da6cab0b1b0fdd49956123617ba9d2ac5b4c3b652a558400834b414c61fff05d485d042f5a155d058c876742d4617830ff1831343da92795984a875742f592b958fff8263c2c1a1e369ecac7ffc3afe160d0edb496563ffe1edf0b0682ada632b0c010ae0877042df12e958b318318c10c60c431aa04aa562f720cf8994ac76cc3f6616d305e98202c3fe620949c4acdc542cc52895857e82f8a612b3f1506964825619320b989f8ac5c643d3a1e189b8ac2e4c10a615f49d8ac27ac4e612b15860082484164216389e8ac30042aaa1dd50bca8330410812915848d8321a622b34a11880484563faa3e158f018b8563bf60b1b06a3498562f2a15549d0acd284198d2a15848d85dea642b16f104d2833242d9215e49a0ac24b4482b32a104f94e056165a166305218210c6a013fe58b788269467ca1f75042485e242bc933e58b78826943f1216490af24d7962cc60c6304318d08410860b930b4382f8c6dcb1f1b05e349b962cc6085305c987fd265cb16f105ba8fd2412e92ce58ed98202269cb0af10f528298c2ba61dd30bd9827ac10120b6305a28289474c92b658b78826942c620c09042485e24754125658b788598c3b1a178d04ba485961a1609d89f32c2bc43b6615731332ceda410113a658f5282b4c2ba616d30ee98292c13d631249232c5bcc3de616d304e987c2c2d162fa58edc855e26f4b16d3052549e962e8a1d649dd2c329414712ba5848d8331c4e4123a586318218c10860c2305f14969615fa08fd040c4a6962b8e0bc7048d87c6c198e16871be449a9616c63ea10f954aa963d4a1779054585a2c2da609d30b758592c624928a58f5282da4104a3b249f92c2cb43cb21d59058e855a2764b1ea506a285aa43c323d258b79827cc2da61dd30b758792c624b27310eb248496165a1fff05e682ef41a3a2ac89d12c274c3de52a258bff8b0942e9e0bdd0b274b0962ffe17dd041e830fa704b0801069687ffc2c5a1f4d0b6682b34771225c50f5e8784c18b21ed505f68d7162e820b1492e2c200415e21ea506968298c16c61eeb04f5877ac13a61dd30fe9858cc1a1615d30445826ac10e6080905c48f6142d7a17ad05be8e5143aca09d904b887ba43ed216e9064085b443b0939458f5287694104a1db915224f91662021e029722c7c6c2d0d36458fbb8788c101d3a459cd485b1a548b1d831822823443c193c458ab085d3a588b156105db4d1162ac209769222c5584132d3845848d8341a508b1e4306314c11610020c810aca87ba42db215990abc857442ce21e710f104f61610020d2d062c87b542e821fed058a4c61610020af10f52834b414c61fff0569828cc11661db30ab9833cc12161dcb0b5585eac3ad616eb050d8a5e411560aab04e987f4c14e60c0b0b65825ac2fd6094b147c8f7e410121f4505c48bfe416c60acd0f1285df43b261d650b9a827642b3a162104fc85eb413d20c810b5e894e25ff30d2d0f5e831643daa1e130f3c87fb417053df9840087a941a5a0a630fff85b342c4a3b691a7c82d8c118a1ebd062c87b542e821fed0640828847d5134f9869685df46af21d92947cc2bc41a5a0a630fff83134149a21891ca882d8c1012177d0ec98eda46af3173504ec82bd44dd1297985788298c3ffe24691c3c87d342c5a0c4d05268862416c608090bbe8764c19ea3b689c3cc200415e20a630fff8c8e441e216cd05668e54410120b631dc487af44a720c810bb48c6e27373088504128759263733a991eb48c2e42d961ecb04e58572c13a61dd305e987f4c2c96156b0f398206c3c162ce8985cc34b43daa16d51dac828d43c261e2105f6859c4162a0b8905a58774c2ce52539840087aa418b2160b0f0582f4c3fa61e730ae582e2416821ed4991cc200415e21ea5053187ffc473216250ad287694104a1e2510c4820243b860b630b1687af464b21ed50b6a828d42c6a3a99196c8280411a216410f5882e242ae20a7304e985aca65b30801069685ffc190229591dac8784c17da17ad058a85e743a961f5d04e9821aa76b30d2d0ff58206c3ba60bd305a58582c162a1fed062c4a5661a5a1f590f74821642f5a160b05f682f4c10361e12992cc20041a5a1ecb04e58572c3ba60bd30fe9823cc3ce6081b0f0582e243c260c590bf6879e445312399857887a9414c61fff11f482024149a1f450b1682b3416c61ebd138c8ea66793209d304958783245330d410bd44f2662e660a73060585b2c2fd60b89062c87b543c261f410f3c857424e331ea5160c82e2414e616730f39825cc13a61dd305e987f4c2c96156b0b058272c18361d65062c87b543c261685040e82e0a58331ea50696825c411a20cd10eb28592c13a61f73060585fac18b21e130bf685ea247d30d2d053187ffc2d9a3b690b168313416c6177d0ec9827642e6a26e98ffc82e7417852ae98f5287ffc2d9a162519644b3a63d4a1fff05268e8243e8a097105c4483a615e21ea50b1287694741208089db4c7ffc2d9a08c899b4c77cc121620c89eb4c2004154216a10640495a617622a689cb4c99a4134929698f5282da4104a08049f34c269416461f251b54499a610fa1dc50eac4a9a6134a0b230f9282c142bca16c505dc491a63ffe1e2d0b668a6a260d31663064385a1c5582091b0f8d8331c178e086306318208c78812da98eae89e226b5317ad0aae82c6273531f1b05a34a6a63ffe092d1ef0878b27d530a631e5487ffa6d532eb10ffa87c142f2a08189954c2cb43f5a34a89e54ccca47ec228a89a54c598c2ec6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x292386308210262470c010f5287a146eba30230fd78c1a44e420cc7048d830ec3e7615c714368210450471ec117264c08e18021ea504d28598c65ba3dbd1ac18b2f44b061da90ab282e943f4a0b39135e8773c10fa0be306498329452ba0841062082b043d822cc30b698a50a59870801053182b4c3e16098b0eb585bac190215c305b18560c6f061feb0ee987a2c2af217790edc859c411d2160494a1c200415e20a630fff82fac6f060b6304f5877ac3ba61fd30ae9821cc190220ad0668820245d5a084d0be68e0b44a5937838fff8313461593b8396fe8c1a44e420bb906638246c15753583865a87ffa4b070801060082bc43d4a09a506968298c2cc61fff165e876a445fa16d3049985bcc10160a8b05658e3742e321d690f768a7f43b9e087d1b5e82f8c14460c9306528a57410820c4117fe856942e8a0b4505b187bac13d61deb04e98774c3fa61d730ae9821cc1902080904108308411920c110be687b525ffb08011ac6826e45bfa176f0474857e474ca0c8096fec341460d227211cfecf4b42f7529fd840088ef459020c99040887f842fe630cd0ee9823a445e122fd8f52834b414c616630ef987c2c2dd60c9913988b1f413a61ef30b2585c642dda3e7d05b18324c17c6087d0ee783514477a1d65113e8282a7cfb1ea50fff831342e8a1e130eb287fac44fb2b8d0ee987a2a58fb1ea505318598c3ffe0c0b0bf588ef43b9e087d05f18324c16c60c4d0ba28c2b2477b354d0f524f6f63d4a0c9d135e8daf43b9e0d450b548c2542de6370d0f794daf6457a0b2c935ec7a94165a0b390ee788af62f7a306904764b2f61a5a17ff0bd685aac3d5609ab0ed585b4c13a61dd30fe9824cc156616f30aa582b2c3e561fab05f5875cc2f6609eb0be982d744e62263c9b1eca45411d9263d84008bf7471ba17190b54856a4162a0c810410830844a1a15710f6a8334418212fdd8f528269414c616630fff87e9416721dcf043e82f8c19260ca5041182d8c189a162d0f098e5c415061e271e968768a65bb15c705e38246c3e360cc70b4389c8271bb17ff0b7987eac3c320b190ed482d726ebb0b2d04fe8c3b42b8e2b6d048d824745e812d5d9f9a830026abb0c01056087b043ee9295d860085c847019215d952e8f976178e1f1b0b8d89976180209a115e04a976180209a51880826842ac208610f14821043c360d1b0b8d8226c1536091b058d87c6c1936169b0aad826ec2cf61d7b05038251c118e0cc7045d8249c3eb6163b0f5d8261c4d0226ed0b01821443d4a2e1d0b32825943c7e1fff060682fbc2ece095705ef8593c3bbe2da11d768bfb43b661faf054c8773c2da60c390b5485bcc4c112e1d8f5287ffc147e1fdf05f782f7c3c7e164f0606826143bbe3aed0fd78bfb4153231ed0ee74bfb62de209a50b3185ef410fa3f550b4a82f8c2e86092306528ff94771a165298f6c2ce414720c390fe2875a4764926ed99208598a75db09a50b31820c456ea0b650592832942f720be30489833e261db1663057e89a0417c60c8704898246c5e812b6d85968571c178e091b0f8d8251c2d0e3f010b014a5b62e36316d9b728c40242db0cc705e38261c4a61366d864385a1c12361f1b066382f1c5d293c6d848e823b258db23ad1a36c251c48db091b0f0d8f1c250db0c0104d28598c16420921158a830e4194a31d5054c4ceb6749a0d2c91d6c26d478e2171b054d87c6c2d360bc704c38c4044b013ead848a823025d5b0af1053187ffc3e560beb0b1682b342d9a0809043987f4c3bd60b631856c560c3c2520ad8400834b4156616f30545855c42ef20c210b76834627a5b091b06634b4b6192209311f32494b614c616630648824c411921d7304e987bac16c60c9305f18ae942b8d222d847483202785b16f30fd58c25416ba17189c16c321c3d0e091b064d8281c180e15751834876d2779b0af10696828cc3b6616ab040485eb4192209310aca82ba43c4121cd84e682bf474e12ecd8bd682d742d5616d30fd54ab363d4a0b450668875942ae209790efc876e2719b16b31466c274c2d1530cd8f52824cc10160a8b0608835142f32358d064c876e42fe61dd304454d5361a8a179892a6c2934189a080905b182b147c9b09250eb24b936180216c105608c932749b2c0d058a4a936194a0be29926c26943ffe0bcd0f218318c158e0b1b0add8581c2e0e16f91d1087dd43d8a0b4c9dc6c273419112b8d8ed48d6343c3215f90edc4b63642623d309ac6c34b43b5215790b7685c62631b0af1069687ffc3ba20a4d0b4487b54162a0bed0f768568a791b0801057882b4419a20c81049882022611b0d2d13ca85c627e1b1fff162482afa6e1b16d304e9877cc18160c990bcc48c363ffe17270b068345a6a1b0cd104044943615e21ea5053187ffc72a20a4d06268202416c60925049882322641b223505f1488363ffe2bf5069b4b0363fda1eed0b8c49036189a1e129c06c30042cc60b211c9a8ac527feb36f50f524bfd6164a08a51cfa49fd6190e15c713404afd62c1a0cce99fac7ffc125e160d059b4b7d63ffe1f370b06855ba73eb0c890bdc830c419f121f58400834b416522f749b7ac26143d0a16769d7ac34b416321e1904f687ea279eb1dd10fb84b3d6165a09750aba8247410621742987ac7a943d0617450f094bdd610020d2d0694878643ced2b758b7882694106215e5067887b14434125759e3a8c4043c06094706a382d1c12360b1b0f8d8786c15f61dfb047d8ded278eb15c705e385f1c12361f1b064d85dec2bf6171b04fd8ded616aa3d1493dac2cb42cc6173d041f82ad440e226b506014d6d62b8e1dd51cdac246c2bf529b5845d82c6c3b8d21b585f1823b45d6b2e4505e34dad67c2a1dd4935ac251c756b091b0f0d4aad6144e1f75115ac7c6c3c0d3cb584d282bf4194a08030af285d1c1936157a905ac2d542fa93f358590824843fb137358b3182ef410060afd16844ccd62a9a1e48919ac5dec12360c870ae38c40459613935845d832ec16361f1b0ee387e1c5069363593448351a4c6b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20bb8f5a8904c6cc52f3b860085bc4134a16c5149d8b8ec3dc20b59069d82c6c1a8e1eb50f014a4ee165a0b1105188fb6c16b12e3b9d1d8d8ee1236263b849d8866a74770c0105968786c190e0841047682a541686089d0ec382c6c2fb60b210f8c4bf6e2de20b2d0b31876343f1a1eb50f018251c1a8e091b058d8321c3bf608ed054a827527db7093b059d8246c3e360c870edd8cb6e75c608ec916dc253463113cdb84c385a6c15363662926dc26ec71b7091b146dc786c6cc530db863e82ad43c053f5b855a85c5418fa211493adc2bc43ffe1f4d0b668fc6c61a13d5b91108780a5ab70d0d18344d56e15e21f710bb8823441a92080890adce6c41a8d3e5b86968298c1a060b030f514e96e13121dd0952dc23b464b70c870b438246c3e36094705e38c4041405285b9b2a8771a60b717bb0f824816e14d20b1105ac4be6e1a5a1d5f056f85eb27737091b04dd85be2673715bb0476859a475c52d9b864d85d1a6b370ad30ae98e66e2da61dd30bd989a6a43370d11063e82d625d370d11063e8beca4d371fff055987cac65373b13049648a6e15320a389e4dc5bc4134a0c290b1483222713716990eac4a26e180208411c6887d827e3708d104044bc6e134a1f9b052d8246c193615c70abd8f82a7a370d39059c82b3a6a370af10f5282c6413e615f30ee982f4c3c9609b30eb287a243ee12a1b8b608796264370c010f4d8cfac65e52c1b9e998300268370b2d061e823b4522a0846980dc23444037173106404ffae75d623ea97f5c2aec2f760bb906824efae10fa082704494cfae19821f6091f5c7a94167216a9184a4d7ae180216f104d2833043c221f61064482c84114a36010af24ebae2de615f30b6982f4c15a61db304d98c2ca49d70aa90b548773c1a220c7d19558bdae2d3215589bb5c30042de209a50b31833043f221e110fb085a541912163106908fc8417c61dc51d108579412b208a50b4c4a9ae3d4a1fff05a2829342fc20b889a35c30042de209a50b318790c2f4608230f1182f8c2f7209c5067c8579411f20a310618825a43ec20c89043e83484124217210ae4892826d570c8905f18208c139a16529955c5bc4134a0a510ec8832242b8a15e50eec8796261571ea50fff87c8c3aa63f331dd1834b42ffe2bb305f785d9c17be09570f5b8593c187e083f0b1f85fbc2fbe342b11598268c2b461d9d046187a0c56a63e309a15c200415e21ea5069687ffc3f5e2b4b169985dac3ed608eb067582bac2da609d30ee982f4c3fa60ad30ed985aac2dd60a1b0fb9832ac2be615b30fb885dc467161d9d04ce82ba419020d4104688c23410120ba50ba4828b43b260c4d1f184ad2e10020af106968577c3d6a3d8b0bb587dac19d60aeb0b698274c17a61fd30569876cc11961dcb0fb9857cc2b661d550fb885dc46716099d057482e74190208d1040485d241a921f3499c5c20046ea61ea49ec5c7a94134a0d2d05318268c2b461f430ece85b0c3d8608c315a98e34c2ede3e310b698204c182608b30ed987e2c5c160d19058c82aa41a720b3904578773c164a0c7d0b628344416b2093b069d8246c163615c70f3d8f82e620215e49705c2bc42de21ea504d287ffc13e615f30ee982f4c3c960cab04d9828b42ee2174d0b66878c43d62080905e082a2449e61d65069c82ce4115e1dcf0592831f42d8a0d1119798246c16b60adb0644876443b9132f3860087a6c12761f610b6082d6249e70c01059687f141a4a17591f398246c3d3615fb042387d84187a1ec10660828743baa0b550b7d82c6c3bb61fbb1b394f9ce2bb617bb1b39c20643e0926738f52826941a320b19055482ce43b9e0c7d0b628344416b230738b7c82cec3e361dba97d9c2d6414a20d3b058d8216a57670af10f5287ffc179217c90fe4822dc3b6e17270b8b8b0cc10123a550bb54dace3b7209789359c200415e21f710f2888ace2ed60aeb0b6987f4c15a61db30ad98c2ce3ee23c8d0bb84fcce3d4a158504c2834da4e670c0104d282c142e0a0b251e99c2c8410312d3396298d60c2ece0a630fff8b0cc125a23d30f958f44c2da609a30ad185bac446708c31e19c7a0c16c52c338f52834b43ffe1fc90b32825941a6e171704d18b6843b3a1db3058c85b4c2de523d3840087a941a5a1fff0f5b8593c3f92158504968268c11560cab0ece8274c3ba61f730f59827cc5ea52cd384d287b14186216f89c69c20043d4a0ab30bb985bcc5ea71f711ba9c2c641a320d411e294ad4e10021ea50b75827ac3bd616d30ee987f4c156617730b798574c10e61f710bb882c641a320d411e468f14e16721fa89629c7a941a5a0a630fff831347d26082d0f5b8593c2b0a09a30ad18767411860b630b7585b4c156616f30f3587dc41a321e790bc14fa4e2ece1ea5154985614130a31549549c298c3ffe09a3046182d8c2dd61deb0b6987f4c15661f2b04398255c3d6e2da11d89c8d443c592b138fff85dac57c608ea9e89c7a942b0a09851f098b04c1a6d29138b618c44e3ffe1f4d17094f84e2ac222129709c7a542de9361385968598c167a173d06014c84e582622138eb08593a7827154f1609c558416c21eb69209c786c2e360a9b048d87c6c2d36094705e38261c76013be386268c68257c716d30ee9832ac125a1e2d05268313443c539e3853185ffc15261f7c90f1c2bc414c61fff0ed985bac47413ae385a185be255c72b630fff4cb8e14c61fff0b55826ac2da61dd30f95827ac6ec530e38b698774c2dd60cab1bb1c24b43c5a0c4d1bc04ad8e125a3ae10f1648d8e13463d63856985b4c2ed5356384d28321c2d0e091b0f8d859ec3eb633c10af24d98e180215a114914e98e15e20a630fff85aac135616d30ee987cac2f6609eb1831c24b43c5a0a4d062688e826f47215d11d18ee8e3ffe1e3f0b0687ada474709a50f918334c6d461e1b0b8d82a6c12361f1b0b4d8251c42d936a3860087a943ffe15df051f8767c2bee1fdf05f785d9c12ae0bdf0f5b87f24141a1ddf18918593c60d2272106638246c18761f3b0ae389a0450da) (ReplayFast.packedGroup 6 0x17110b1883224154a08a505f185a64129a09590bba8250c2ad128ef860085bc4134a1fff05e687d942ea631010ae38771c178e17c70fe38246c16361f1b064d85a6c1276177b0afd8251c2db608870b8d85a1c13f608db06018eebc121a27af058885c4410820c890690824846ccd27af85aa87752775f0c010596855542e420a5d0420823b416221e6905ac4a6be18020b2d131785c54415e31010ae38771c12360b1b0bbd8251c16f61555060185c8414ba2575052a482be18021663186d8904c128e0d4705a38246c16361f1b0ae38309c11f622db0aaa82f8c2e422af70588821026c5f16d315e4498be2de209a50b3185c54585e2bf7186d4b0be180216f104d282cb43eca31010ae38771c178e17c70fe38246c16361f1b064d85a6c137615fb04a387eec2e3616bb0b43827ec11b60c0305aa827543baa154d063a829d416220c890b7c833e4108216690bdc823b42f621fe9062e87c12769f16f104d28598c3b1a1f8d0b8a827542bf61dfb0ffd8246c1636169b061d8216c1a8e173b186d827947bcd224f8b788598c4f1e27b516c7876342f1a1f8d063785c5410620c8d19c749e3e12de0c8d1ac74ae3e620230da99c7c27542aea22b505fd4b63e651e2a8e9ac7c2cb42cc6170304418320c2e2a083105ba833e4120e169b05dd4aa3e62022c8e9947c2f1c3e36171b10384b23e482620709a47ca4041355248f8600834443d6a1e0306a382d1c3e8e0b1b0f8d85a6c1a76099b0b2d8866c14a20a69049087d82721f0c010b7882694654e35d716078dddc3dc215e1067387e9c18fa16c51ffb4b03e2de21663062287914103e0c7d06888ffde3d6a1d5910ad8780a4fef16ab1ccd826aa57ef094706a385d1c12360b1b064d82d6c2b8e0c270abd88b6c2bca0be305528abdc2e220c88957bcf2d45fae0b1b051d834ec713534f785968598c5fae0c53047e82c6c6ac6339a97bbc30c44ccd3777860082694165a2e77113b85ca4115217f70bbb831f41a221eb50b628780c42b61e58973bc3004165a0815050a87e7c18fa30fa913bcb6dc6dae15570aef891de2de21663068887ad43c06094706a38246c16360b5b0efd8f26c3b1a1f8d05ea4b6de180216f104d28577c18fa0d110f5a8780c128e0d470ba387d1c12360b1b064d85a6c3c360b5b061d834ec2af6165b0528824844a6e16c50ae28565c18de166f0644821043b2216c117b5494de134a35a70eac857943bb216989f1bc5be4134a09bb0add876ec12360b1b0f8d830ec3cf60d47059d857941006095905ec85a627faf172506444bf5e134a16630f3d8351c2bca0c53040148f5e14a21f470b4d8596a6baf09a50fb282b9413ca08d30ba98d69c4dae36d7863e8577a4daf16f10b318ec5c78ae08890b22879142dee1def05d78207c662e0959049d82cec2e76091b0f8d85a6c15f61dbb0ffd87de411f21e750b3a8344441693157860082cb42cc60815050a8797c2dbe0be30f5a834446b693c578aef83004165a16630f5a83444672e1729198b8797c2dbe229705f18d2842bf5339786008b71c43362e9b049d85cec1236169b0f0d82bec2b8e1ffb049088a5c492e1e0f0f478c402452f0c01059682054142a1dd4924bc30042de21663132e8a26c3d821fd50eea8763416a93b178b7885c247f8d33178b788945c1a120b09061b8805a4a2f0c010b788598c702e1e4505d7829a43d6a0d110eac824ec1a76091b058d8786c10b62da704204e05e2c7e31e706378805e62022f1b0ae385f1c12360c9b049d8251c3c763de78f5a8344414a20c030eac85f642d3131e7860082cb414d216691a338246c19b6093b0afd8e99c62021dc705e385f1c3f8e0b1b0f8d8326c2d3608bb0b8d85a1c3c7608db0420823b41a2216f10eac85a6419fa17e90b1c82e4419120c31199a4d99e2b9a1dc89333c5c4466693a678b788598c3b1a1f8d1e33c7ad41a220bd49a33c30042de216630f0d8571c108231010ec687e343d6a0d1105ea877ec1636085b16d3c248414a135a785968598c167a173d045e85cfc3d6a0c031b53c351c16360d3b1553c34443ab132a784d282cb42cc62e4717a382b9411a617531593855b4167a08bd0ff38575c544e166e9593ccb1c18fa31270ef78797c2dbe17af04348eb1c620131278b788598c784e1e450f338215c175e2a2784348256471b6093a9e13cff1c404e086904b78565c18de302798638c402404f2dc715634ff1e180216f10f70857843e1209170eac8c4047b8f34a1049d4b71e180216f10aa882d4416120c370acb8c4043ef215c7048d826ea758f363b0ae34ab1e71b6263a9963c598c103e1f9f065f8339c1a7e0b5705f18c31e178e1f1b0b8d8d98a5e8f0b2d0b318ad1c167a244695a3c911c134a0b2d0b3185cf4117a166f040185b1410d23f7a90a3c256417b215e49723c3004134a0b2d0b9487ca4115217f70bbb87c6418fa2ffa9223c2694165a32070b36879b412da3c87040f8339c16ae086f0b62821a47b0f28db048d8251c165a0bdb049d87c643bd2165d1b318580c2e360c510f8d879642c7616989e43c31f4610e1fa70acb831bc175e20ba9843c30042de209a50b3185b1410d22e07058d828ec1a760b5904ac87b843c8a1699067e877a410063eb10f8c4b81e165a17db06a387c642cba08029903c3004134a0b2d0aef831f44ff617290f94822a42eee1f1917fdc5b145ef617da93fdc5bc42cc636fb0622879143cce08570ef787a7c175e086904ac8a4ec7476091b049d4dbee50f632fb0bd78565c757532fb860082694165a16c504348adec102a0a15187dc7ad41a2236b49fbdc351c5ef739b104ac4ddee129a0d43155a8c62256f70c010b7882cb47576155105a88242416121f7904dd856ec3b76091b058d87c6c18760c870ae38351c16760a270476825646e6a1698943dc2694165a16630b818320c122e096f0b62821a411f209bb0add876ec12360b1b0f8d830ec2fb60d47059d87c6412b225d50b4c4eaee165a2fdb145d831a411da0c870f5a8246c128e1e02945dcbcec3f4e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f130b89831742cba0a5d190a85554192a2d8d1038825a499c215e5182d82b2489c14ce18b78826942e4a15c92270c5ee43fea08f90eda9238656ca1d74b870c598c2b3e098f33308780c197a7d610b438261c3e36169b05e382a6c17c61fbd043e82afc125e4aa11e9890082fac375612eb0c2f1cdac31f1b0b8d8f1c2eac30d2d05968598c3ffe0be31d809dc043b7a092f055f823b4196a08111170832743daa0c590ff685eb2ccc316f10b318251c1a8e1747048d82c6c19361e1b05ad82aec2b8e15bb0abd8322417c63c9b04d2881c42cee30b30fb8855bc3ea209c506a18579419f217250bdc53e862cc60ce30bb199a845b1a73a104a38246c3c363d30b9d0c580c3c0608fd065e9d684bb430bc70f8d85c6c7a6175a1840082cb43ffe4ea13b80823b476020abf0676824bc45c20cb5040887b546b8a0c58a750c261c2d360a9b1e9859a8643ea72a120105ea86128e091b05ad8f26a95436d210fff5ca869e4208992e50824bc48263c70ae50c5bc4111a4c210b01855f415fa35e506638246c16b60c870ae38322476025fc1056785b3cde430b69056c53c869c8245213fe08f1c43ffe1e1b054d99c041236169b065e8251c130e7701055f9b48645c20811065a87b544a7233aca290c20041a5a0b2d0b318571c178e091b0f8d8251c198e16870b018780c2afa0b93057e823f411da0ced048e85eb473fe0ba30f4e87aa42b5e0c810548827629843374117a48a98464b56421869682da4514a1e190adc827b4180a169d0bd6580862d3a3112a010c333cff8321311e3857f0618460863066382b1c2d8e091b058d87c6c2bb617bb06838321c3c4e0a4705a3955045e621e031ee4825f2eb83088d14d2557062db61ddb0fdd8fc843e0a0991040c52706165a15c705e38246c3e3609470b438a5043c054ec1840082bc419c216e1042c51b06e9821f8ebd60c34b42dd609eb0b698774c2de609ab272082c642e320ba70fb48f422e9830c671644939043ba61e4abc60c26a42e3158c1a720935043ba60c4b0f25827acbd0140c1840082bc42ed60aeb0b6987f4c15a61db30ad9820243ee2177125a0c234441617341853182d8c2dd616d30f3585dac2f0615a2a6a0c5c6413527140aaa0c273410e23e68a2a0c7ffc145a09a30ba687d0c2ca571418400834b42e320b190f5487da42ed27040a720c574c13e609ab3320c5c648c8309a93fc05e906165a160305018287412f9724184008300415521ea9057c8320414624c4185e082102e8830801069685c6416321ea904d4833a411d27041b70085eb2a0830afd041c581067a4a1ea4a020c5b3414597f818696954042f596f81865a879329f036b8105035de06180216f105a88565c3b2e389f25c05ae06708a17f4a5c0c7b6c137609690b7c58e067cba3100a1c0c5eb416c609ab0ee9827aa9b030d2d0f959080419556581857887a943e560aab0b6987f4c3b66094b30c0cda24101141819352828b2fd0316250af457a063d4a0a6305b183494118a1d64b340c7a941a5a17ad0ed482b143aca1e250512857a2c5031ea5053182d8c1a4a27a4b640cc404ee014c81869682c64aa021d9d11b15120614c616f30af985b4c17a616eb067582d8c118609a2bf80c2694be0315e53780c59ec9e033ab5132e5dc065e022f30ab80c7d34145967018f0d82a6c1236169b04a38261c5e021e02a980c34b42de615f30b6982f4c2d560ceb1f2d85eb2aa03560104005940610020d2d055985bcc71a664010bb887dc42e3217ad061083504dc031dab064087f4c2fa556018b8c82c643d520ae90640568061a5a091f064f8b22414961e4b2100c5b4c3ba616ab04f9823ac2f5a5801058c590061a5a176b1c69960063b3a09a2b400c34b42ffe2eccb800ca96c1659500190f1828b2c0030c811eb18568a7fff0af113ff87a926fff359b064049ffe3b66202115ffc298c2dd60a1b0ec982d8a5bff1e310bb84d7fe12ee099719384e7fe2ffe3c2c94ffc2bec13f6091b064d8251c2f8e3e44937fc7c9417c53aff9ffa8fccc199d32ff98d0828b245ff16d30f858262c2b722968927fc3004134a0b2d065c85b1444fe172904548783c2e1e1e8f11df8256246ff0b2d0b3185c0c19060cf892bfc3004128e0d47048d82c6c3c360d3b102d821024cff0cf9047c87d441552269e913fc2cb42cc6387f045e8da9c6c25387f8688881fa50ff08ed052e8555240ff3bbf056b8797c2afe224f138f4eefe717e24bf061b8a6fa477f093b069d8246c163615c706a38ae3a537f22bf048d857ec128e1dd5186d8c4042f8e0b55064d827ea457f0afb0ae38c404697f0b551b5a492fe5fbe273e9c5fc3004165a0a150b6f88a5c6d6a31150afd49cfe1802313f05ac829a410821e1b0b8d8246c3e3615fb0f7d89eba627f0c0105968598c12760d3b059d8246c16361f1b0f0d8571c1a8e1dbb04208c36c14620a69188085c0c2df12fdf8600856047bbe21df16178c4045942231e9eefc2cb42cc617030f818220c190608e3176f4877e61b638711b5a4bb7e134a335f186d87d9413ca275f048d830ec473e0cf9146f8ad7c3ab128df869d85cec1636169b0fbd87fec7f3d275f84dd8c17c19f12b5f98af85a6266bf0d4705a382c6c3e3615bb0efd823ec7f3e0cf898afc30043ffe0bcd060185f64473e0cf906188de7c753e305f048d82b6c3e0e15cd06908772260bf177b0afd8fe7e463e0a750fea4de7e2de2299f064488c7c542a0b5a91cfc26ec3b76091b0f8d82bec17f627ae94cfc5bc418620a75064487f54736a0b5a934fca27c3ee13a9f848685e543f62231f0bfa8e1142ef5349f8fa887dc2493f09bb1c4fc99542e09289f8559826cc2da60bd30b55857cc6119271f84d28ed3c5a3e09e5123b48c7e180217210aaa4b47e180209a514d785c5451de30db12098251c1a8e0b470ba38246c16361f1b064d82d6c187608070ae38256c13b60d3b0b03823ec2af615e51e988d7bc162231ef0420876d4121a26149af7c598c7eb62af704a682f8a63df16f104d28598c1622) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16eb3be4c32ace79157c98fff85aac135616d30ee987cac13d673c9849690f243c5963c9a7808251a87930af1053187ffc119a0ccd17285d7265dc2305aaae4c318c3aea0ac73ce4c2c6c2c0d59c9863e8780c5c2a3c66b8e4c5aa4477951c9863e8344448ee23d70f0157b263e1a22a0b764c3434e2914ec985788298c3ffe2731183151b2613563a630ee98ec52d5931ecd040452b263ffe273115a854b2615e21fff05698574c2da61dd30f9585ecc125a1e2d2264c29347c1178c99aad89d6c77e168c9857887a94134a0a630ff882e142f0a1f8504228599c172e1f97047b87bbc2c3e091f068f8327c153e15f104b197824b29209850f428267c116e0cd332a4c7ad455427949bdc489972b29309a53e2499924da117149a610985c42c06737117985f9262e1a72490ae39270412360a231b70599263d4a1fff0ea99a0243aca37a50b555c9262e1a617111508e914ee017c498f52826941a5a730934448267c19a60bef055a97a24d7120ad30be985b4c3fa616f30525876ac16321d650bd687da41a5e1f393cd85ee26153639013ab85ae263d4a2aa13f4485c6416325d892b4485aaabb130801069682cb42f5a7f81064e82ba43d9e0c81063e8c36c2b526d7104a387c546c797e89b54487a92bd131ea5155091a2415a656898b698292ca51146898f5298a242e326a8984f98774c3c965289bcd887592c513080104d2876a4175209a90ed7832043d9e16c505e0831f44afe30dab444c7a943ffe1d530eb28292c3c9616d30ee985aac13e608eb24048c232ce1317710fb8830841a820c80b584c31f448ee248eb984d0c2417de0ab52a8450c26134a1fff0b069b426133e0bef06699ff02aa1309a5045b9a424133e0cd329b85a4263d4a09a50fff8754c8d821ecf065c8b63abc131ea504d287ffc3fde1eb930048794c19a6310104cf826143aca0a4b0f2585b4c3ba616ab04f9823ac611a680924048583417de328f045b5a0265b520d2ca404c34b4b40217ed0ad158026bfe20beea004c2a345bc2265caff8c26d49fe16ff1a558834b29fe34df1040691fc4111a099ea3f8c7a943ffe1d5304c28759412961fd30555832d43c5a1f4d04868307a9be31ea50fff9d3c4133e1d5304c2875941496164b0f2585b4c13a61dd3056985aac2e66168b0f59827cc611a5af10b069abc2b5e34af13578c7584116d4af18400834b42ee21f7106a0832043ba20c211ac68d6a2e9e34c711e38553c62de209a50f1182ec43e1a0863066385b1c138e091b0f8d85a6c16b6097b0ead8cf0419e215e505e88ff5af6e3617126108580c760273719d0a8d792a6e37831045b58dc61a5a09a90b8c82bb42f316d71927f876ba9ae3176906405d5c63c36171b048d87c6c128e0bc717985a5c61a5a0b69379082a7471b96171bfd88598a82e31fbd1f205f9c63e2e3c70af38c780c128e0b4715308246c3e36325b0ae385b1ce7616a718b8e855a294e31d610f935c9c6134a30db063e85b141a8e39b10eac5b1c6719a1d78a638c2cb43c360a9b33808246c2d36094706638261c2c060c6304318317478d97fb1864385a1c12361f1b04a38331c178e47b18b018780c18c6086304898f902e7630b2d0b318318c10c61643062189882db630d2d0b548a29473fe0c99057688ef2f36317ff20d88305c17ae089f053f9ff042bfd41b1ab588759c2cae15ef052f9ff043dbd56b1ae5882e142cce1f970b0f9ff04133d4ab18b4e87a74180952b1840087dc42ee20ad1100d572c6ee6217e704eb82c7c3f7e7fc1057f512c610020b190b8c823a42b520c80b858c202c181616d304e982b4c3b6616b3185953cc62da6090abb98c200415e255310b288794412a20b270bcb8235c2fae0a37139885bac2da60ab305b89e0c42e2d55318650830042de24c310aa885d441a120b090504858dc8263088d3f18c598c3ffe0bcd26108580c3c0635e5066382b1c12360b1b06438571c2c0e170717988e0543aea171305a6530c6b0621e170b4f825fcff821dfebc18c84c440e15831860085bc4134a0b2d13989810474ca16eb0f75827ac2bd61deb0b698274c3ba60bd30fe982acc1016154b056587cac1a160bcb0515820ac13561ff30439856d4a1a208e10f70827842e121f09055382a04162e088d26108580c3c0635e5066382b1c2d8e091b058d87c6c190e15c704ed856ec18b638151d808294416c21d61067287c9c3ee230b30fa887e9c2df270d1858e825a2a1a3080105789b54415c216e1053387b9c68da16630b018780c2afa0cbd0f6c93b04174e15a7057e821f42f7a2b6d05f15b54683224e913ca895546130e169b054d8f1c2f2a358510acf8263ca2a23c70b8a8c2cc42ee151518fff8786c2e36670112098246c3e360cbd04978251c178e160305b08bcc42afa2681066782afc2b5e4e410b66832d42d220c2d04ec82cd42c3208d5062c56146111a705121488580ae0a31fff05a3930843e3616c704318df244e421f430eb78287c15627b91866687bd2b7230c0105968598c3ffe0bcd05f1877342dfa17130ede831742cba0a5d1aae8210412d20d21166987fd417721db50b829238283230af1040482a24e1224e91850782dfc111a5c910b0190a44190e0987048d85a6c198e0a9b224850a4668427c9192368331ab923094705a38246c3e361e1b0b639124618c61e4306378c2cc40e20bb6b848c5bc42cc64fa1387082234c0220c4505228591419ee6d1104a382d1c12361f1b0f0d85b1c18c61e4305d78c2cc40e20cb6b688c26942c061e030abe832f4dc220c87048d859ec198e15e506318790c175e30b30f14832dadc233421066387b1c12360c9b0f0d85eec19f64811040f988447a62084eb108c2cb4954209cf044c85ef4710208ed0597831742cba0ad9068282da43add4811859685c54177a287eb008c5bc4134a0b2d0b31884c4984216030f018d794198e0ac70b6387b1c12360b1b0f8d8326c16b60abb063d8201c1a0e0c870b238571c12b609db0add8581c12f60cfb06448ec044d02381505f185bf46552) (ReplayFast.packedGroup 6 0xced06389ede411da09690f8282154197217651894573e610020c0105788269414c616630fff878c41262174906a483204188208413dbc8577c55423c9b0af2832d469f21f2516c082d8af6f309a505968598cfd32154d05f187dd43e4a1f1d3ae487fa411d94d798578826943ffe0ab30f959b5a473fe17710620833b42e9209690f16832e4116a3b00b73cc200415e208090ed982ecc2f661fb30b698274c3ba60bd3059982acc2de60cb306858574c3fe617713874921e4ef721dd1047a828043d6148798400834b415a20c810bb487f043c3238dd0b549a0e2ef730af1221c9f2e4bb7216d30ed9855cc10121fff0eef82cc4199a16910464576e610021ea5055982e2c14961f2b36b485dc43aca0a0128dc9c5443bbd51b9857887ffc10120bb304e9832cc3d6266b9065a8ab8acd7372b9235cc7a943ffe3b89046282334e4b172b9853187ffc158a16132b805f2e610020af10f52826941a5a0a630bff87ffc2b4a1e250b129e9a410121db305d985ecc10e616d304e98774c3fa60ab30b798202cdad20cb30ae9877ac2ee20a0106a09c3a416c61eb10f0c8c2543eb217ad0bf787d9c2aae0c3f0fd798dc42dda0aed0ee79c7a43d7216c506269ac242bbd7639ac2c87a92ac731ea5069683514764a6239302087da49a8216ed0bd6588e63d4a28a50b54835143b721d650abc8a3342c95643997c4823e288731ea505b482094dfb16839844c82a742db170398f218318c5f120af8a01cc20043ee2301b0bb85bf6610021ea521ec85b4c16660ab30b798292c3ee21e190eb2829e41a821dd0a1ecc2bc43b661f0b04c5820241a6229690adc8ebacdd3208790f0c5a76610023a09046883344190217691d7a5fb66135608eb3b6c5bb6656263a633b6cda0242b4556d98b8d8c5b4482546d986008bf042de15ad98f52823143d7a1e12b96cd93642ed60ceb057585b4c17a61fd30569857cc2b6660e8b26cc34b42b4609a3054185fb413061f430b8c8a27c2eee52190fb885dc43eee1f510f188927c15f14759932a826eaf6b30d2d053185aac2dd65498b9acc7ef4138a377ab1acc57441711435984d282b9462023dc704ac5356610020d2d365485c64163217ed05d485da4c001495984d59a0249c81515984d287d94620229b5041c579662d5616d33280539663aba5d68bb2ccf46c3d495659840992aa2ccb34be904d55196618020d0505828228410314a598be887922e4b30af10fff9960410120a2d0ed985b4c1a561e4cba2cc2bc4c0521f70b22cdd5c46cc544598578912643d4958598eb28e99414961e4b282cc5b4c3ba61db30f598c2cabf3316c104b45be66134a15c70fe38246c2d36167b046d96e66793615e4b5ccc7a943ffe08c50fa287934a0014399869685cb411867340b6ccc34b414c61db30bd9821cc2da61dd30fe985dac13561deb04d18568c83331e833a4c5fa66134a1fbd2a745ba663d4a0825358c5da66134a09c50621833e28d331ea50531823143e8a0b630f26905a2a5330aeb3e4c87f4c2b657c99b8a890302b93309a5066985f741745749984c19526616c608c30bd6512662ed648990b6987d1459c948998f5287ffc11d65f190ee985f2448e15f19857887a942ed608eb0b698774c3b661e4b16d08c082d6331d651d328792c6c1252b0b18cc2cb415ba15dd047657466cdd20991288c53466134a7a190ac89446414060ae518808571c7cba091b190d544661802094706a38246c16361e1b057d877ec10820b550f6087752f4334a1905019ea84d9d14a19abf482692e4331f3b051c5486614c616f30af985b4c17a616eb06758568c13460ac30f6182d8c2d065300b40cc2694fed21662b80cc2d6c1911501986968298c2b4609a304c187a0c15861ec321c055fa63eca0ae504f28bc6c14a15be98fb485eb2d7d31d9d0bd652fa652022da0b9f4c310c11f153e9a78087b6ac7d34f0104dd50fa6134a0b2d0bff855b43fce15d70fbf85bfc19a61eb927d4567a615e20a63277487ffae3d30af1053187ffc3e560beb05168784c9dd308cd06668e382add370b138e459ba62de209a504a38351c12360b1b05ad830ec1a760c890b4c857143ab16ce9863e8344447ae0a02aa74c271445b564e985b1820242fc60a890be25a3a61a8a1d64a474c59f445b570e9855985bccc1d30b19399485c62fed31f5305a982f8aded30a7d047653da6134a15e5067c878142f71476984d2834442d8a4368b5b4c7a9414c60b630ec18289448c943698b3482d62fad34f010413575a6d95278c0b6b4c2ccc15663cf4bab4c2cb42cc60bbd0fde886d2f2d31ea50b798202c14961e1938e487d643ac94169857887ffc2d5609ab0b698774c3e5617b33564828b2f4d30af10f5285aac135616d30ee98292c2f663020be34c5aac13561dab0b698774c3fa60ab30bd985f4c61655869857887a9414c64e413d608774c16c617b30f2587894c3014fa985968598c167a173d0fdb98f2414055ba985968786c1536091b0b4d8251c130e08ed0f6e82ef43c054da9857887ffc15661f2b24d4516a610121e4d37548584c3ac949a9851687dc42ee208d112a8506a615e21f7118598e96add531ea506129fa02ed530af104c485624118146a9852882484492d5aa9a780824ead55326b10f5252aa615e21ea5053182d8c3c9a1e930ec487592d9530af10f528298c3ffe16f30f79827cc2be616d304e98774c17a616eb05958792c19560ceb0ad18268c2d060b630b4987a4c145a1d650ec487932e6536709040054ca63b3a0b18b194d9a0416c54329920a878b2fa5316d30ee9876cc2dd67529865592b22aa530c010b7882694151a1e4304188b78418c60cc705638271c12360b1b0b4d82d6c100e15bb0b038756c67820cf104d882ec43b620c890eda821043d8a319505ba5b0a69e020cc6a614de0a415e174298ebc8ebd2a8531eb53ca4590a613a616b30bb85e0a63b660c2b20148202290530cd128145c0a63e3616c6a814db1c43ee1602984c48793280531fff05989ee42bf9309a50f1497c029f93))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a50f218add41062552905b28aa52f26b17dd349a564d61a1a693596f08d98a926b1eb51e6d99162a26b2731309ac298c3ffe092d1df1878b2dc6b09a50531950d43ffd56358fff831343d7a4434bd1ac2bc43d4a0a630fff85f8c16c60acd0b1682134149a08930404825147c9954358bf18771474694435857887ffc3daa162d04088f822e06b539533ea540d63c06160324088a9c468415fd586008330454354fd58596824741a3a2564b3ead2f54d7aa76c52deacf1c42fdd6bd59e3885f7a97ab48d539ca9b752a7ab088b0f458be9287ab0b2d0f889c34459a56dd5860085bc46cc6265d042795e54c2e27149261085e3c3c0616030f219a9546bca0841066382b1c2d8e0921048d82c6c3e360b5b055d85eec18f60807068387c1c2c8e15c705cd8256c13b615bb0b038316c12f63c9b13409595291ab0a19132e8f1c42fbe0c010b7885fbcaf2a7149261087ebc3c0616030f218d7946eba0cc7056385b1c12360b1b0f8d82d6c157617bb063d8201c1a0e1f070b238571c1736095b04ed856ec2c0e0c5b04bd8f26cd4aa084104909595614a21f11252a830c414924ec4b52aca08c18014a55860085bc419821f11042083024b7221721069089b92e8ab0c01057882f8410220a5104048248412921790b82ac7a942f4a0c651398831643dd67ac104e98586442c9579584d287ee4d32a15e7056b87ae4e9e217deb9cacd98c2a9d53958f0d82a6c1236169b04a38331c130e23c8bacac7e6c18b6091b0f8d8321c2d8e2720b4cac7a94ed8a2de130729ff94d02a0a190542830042de209a50f5c985c4e2924c210f018580c197a35e5066385b1c3d8e091b0f8d8326c2bb60abb0bdd8571c18b6159b05dc89a04ecb24f150f7082784150209810528878a43ec14f15a004828fc3d6e1ea50fff87f2419421767346487a94165a1fff0aef8773c115e1d9f0afb8255c17be1fdf06a285aa4aeca28a5050685dbc3bbe1e23230a9e5a42da61f0b0b55958e43f8a50e516fe5185610021ea5069685e944e6260411d328ec942dd67ac111f585da42da668010640820cc3dda0ad10ff082302d02b1f671b318593ae02b24692964980563e56505906555ff963d4a1fff3b5287f242d0a0ca126f29b79497ca65e535f2c2d84134d4be5850c997943d4a16670bf38769c167275e4b6f2c2384cbc94de58f0b99792ebcb59e522f299796a34a09a4a2f2c2c9c13ce5f64acf2c30042de209a5059687ffc141a1eb930b893084e9e21e030b0187b8413c209e70ed382b9c6bca0cc70b638246c3e3615db055d85eec2b8e0c5b05dc89a0414a27ba50bb28a29410ce1e2317f5943962cba4658b072c30042de2155130d257d96194209a5353287ae4aecb617126108780c2c060cbd1af28331c123615c71340857dc115e75650f5b935963ece4008bab2c767c3d4a3aeb3858905943b9e0d450b549c724ec721f590f0c505963d4a17a5063289cc474ca16eb0ef585b4c3fa60ab304398c2cad4cb09a53b52829c484ca0aa728d25099655425c64be32c2b4419015c65b0b8930843c0616031af28331c158e16c7048d82c6c3e360abb0bdd8201c2b8e095b062d82ee44d027ba52dd28ebac8f4b1d673fe05ee962f4e74f0add2c30042de209a53a78829843dc209e10b048769c14a216310b548a2942eca7e310f0c8219c3b6a1d690f1183412a34b1eb93a7858696180216f104d285d4414121eb93f185da9694e23c70ab52c200415e209a5069682cb42cc617ff0fff829c4887243052162820243b660bb30bd987ecc2da609d30ee982f4c156616f304058292c3e560cb306858574c3fe617713874921e43c62734536b48280418820d410f2087ac4c70a1e191cff823d43ad20ced057685bb4e04a7c2505eb87d7c3efe1e6f05779d7043c860c63066382b1c12360b1b04038321c2c0e1db50476875d42c46084d3ae4828b43e4a2d812cf45f096165a166304da92094167a173d0b37910963ffa1e4305a39c0a418c54825b3629bf12e04b16f10b31876342f1a0c6f0f2195722df8b1ea504d29db14a78a094504728759418b271e938a488624179d53c585968598c554261712610823b42c061e03047e8d79418ba0cc705638246c163608070ae38581c702a0be33bc085c4c9d8b1db50eba5db16134a56c5865c9edc2cd8b0c01059682054182a17af0aaa8790c19f63049063150b1610021ea50fff858949e8a0ad11d759d8e42e8a0a791fd8878642ed20c8105698d66c2da60d2b0f959be0414594f458bff9cd14da8a09ff060b82f5c3ebe0a7f0fbf9ff02e68b16f10b31831142c8a0baf0f2188122da8b0af10f528298c3ffe6e450b6982acc14960d2b0f9585dc43aca17490516878b42c266f80b722c200415e20ad30ed9877cc121616ab0eb585bacd60a0c4106a087904890a174906a482cc4c70a40450abe826d4950a09a538c28579c15ae1e5f0f5c8d1b42c0540458f52834b413b21ed930c287da411321d65302085eb42c96171905768274c18160c58b1c2c2694165a16630b818320c10da096f2b428318ce07216c50563825a4163609dab8c2c26943d727484b0c2c7a9413b21ed90fb482264178608c51fff55a16165a16630b81825bc46fe2f89063152a16165a1663059e826fc19de1ffd0f1182d1ce0520862ba42c580c4442085f2610512163d4a1fff0bb885acc3d6609d30ee985e2c16561e4b065587594ae0a0cb5276455c1614c61fff35cc82b142c264040b582c20043ba20c810b99824c4c85143058f529b9e412921625040087a94134a17ff041f858fc2fde17df0fb38555c187e0b9f0bb78a6945bc2620505688ebacec720d45053c8773c3c320cb93db885da4116a37feb102c30042de209a5069682cb4ef721faf11108788c3c862e95066382b1c2d8e091b058d87c6c16b617bb063d8341c3e0e0c8705c38276c2b76160705238309c12f60c89166987b1415524d790b6982b4c12161dcb0b55875ac2dd60a1b2e7c85dc42d6609b304e982f4c2e6615f30ee887864612a0c410eb485eb41082) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34a905f1916d43e4a1faf24da85dbc514a1dceb3cec5bc4134a166304528329419120be30ede87e0c1a1a1d4d11508224c4c6a0ac6bacec2cb411da0c9d3376926743d6e6c292f645267615e21ea50696834345bc25d7517a488a84198e0ac7048d82c6c18760abb063d82e1c2c8e1e2704ed856ec2c0e0c270f5a8577c983a68010b76827b4ac3a08af0b4c934743c3216f30f79827ccc08216d304e98774c18ca1db30485875ac2dd60a1b05398302c12d617eb0f25832acabda1dcf0fa28ee0472114d1d860085bc4134a16630eb482da42ede1f250b9282f8c191208430ea68224c13fa2541042a8d5741081561d840087a94134a0b25355a942d42ede1dcf0fd783514764a3a651552823a4f8c94c1d84d296074164a6ab50bb79d5b43b9d581d8f52822bc2d3249ed0b7987bcc13e660410b698274c3ba60c650ed98242c3ad616eb050d829cc1816096b0bf58792c195655ed0ee782314b0d216911c84557b62cc649b50f21916d417c6087d371a527b6134a16630b8c82c649a820aa905b48773c2ede76ed84ac87c9463a966ed86869c0d28ddb67cd05a396bb63e3616c7351652bb6190e0a870b4387a1c130e091b058d87c6c1936169b0f4d87e6c3cb61edb049d826ec2cf61d7b05038251c198e08270b6d829ec160e09270fad858ec3d760a9b3936822d49cda095d0f6e83434b0ea265d0bb79d5b4db5a1dcebab6c2bc43d4a4e413a20936d43ba660410fd785ecc3e8a1e43285a916d4101209490b52539b62cc61fff0f018580c18a60be30fde9c732d4db08f90518825a2e4db265d16ad82bc42de21ea505318598c3ffe095d0f6e9f6b43b9e4e410ee985ecc3c960cab04f589cc43aca0d45046287d143f5e0b6304048324c12921ecd05f1832243c5a0c43040685e8c18624f68bed6c7a648d5a6dad86869aad4b0ea08af0bb782da4163216f30b69877cc12163369044c82b641122157d05288c96cd9d2346b052c8ddaa8d5b16f10f52826942cc61eb505fe8577c1a1a6ab52c3a822bc2d32176f05b48756412b20b190f08828442de609f33020832242ad216d30ee983194154a1e430ed985bac3c960cab3d1a82f8ab65b16f10f52826942cc61fa5069c82ce4115e1dcf2fe68f26c945a08a506528322417c61e11043e938b4190e0a87048d82c6c2cf6082704939aad29c5b5a75351685b1cd4ea1f1b05ec82d1c10056a2d868688a82945b682d0b31910b43d6e1f0d34ba88a8410c60c631ab18208c16260be2a216c3434881a582d983489c82d05b0cc70b638246c3e361e2704bd99032ff9b47cd2fe6c7d6c3e3616872d3a95f361a1a2e48b3e6c22d4d39947cda8e6969d4190e0987048d85a6c2cf60a9b22e6832841a1a624d04d28f26c2bca09452206517363d4a1fff0fe498932d39b1fff17989c736196a15dea8e6c7a94134a0d0d16f08888460d22721381a9add4baea0cc7056385b1c12360b1b0f8d82b6c2bb60c3b0f9d82aec2f760d070f13856ec3b0e0a4704bd901343f5e0bb905429bd34b73209a504a283394ce996f4d8f5287ffc3f926c750f5b59d3610020c010b7882694165a1663065096934a96a15c50ee2822bc2d32760d064482f8c976a60411d328273410462eb10b29823b413fa381506769a004612a0aa90ad4822742ab20c8104e093102b49b1dcf054c9e134849a4f0d3126c99743d6d424d859698104764a55f511f5875a4d002083906768fc02f09b08af3b068a294764a176f0eb48788c7705404d8f219ee34ef1a1eb719e09b4d2ef1b1ea50fff87f241942538cbdc6c7a943d0a08850f5b954a42edd538d8f5282694cb1a15a52ac683394d91a2b750f5b55636b73209a4b2c6cf26c2de209a505968598c2bca50b5239a825143d8a16c504e2822bcc0823a6506448773c17c64d4104e68208c11fa08ed299a833b42f72680139208c252d91b16f10f52826942cc64f0d285a87b14138a473504578322417c6082504e68208c11fa53350bb753c363f5e0bb93b0685d64a96a1dcf0b5487ad4165a16630aef934343f5a0cfd040187c4c12f94d0d8596823b493ea0ced1cff9a0042da630950ef985bac3de60c9904e98302c12d671c90f5e9ada2ec1b0af10b7887a94115e5f75041285894193a0a230bb78ee0c160a1d6904388e374191216d305448b392c81b6df50f52510363d4a095d0bee8a89411ba5a750f428321c150e16870f438246c16361f1b064d859ec198e1ddb0fdd8249c3eb60bc70f5d9fed43f5e49f52afa9b7d61a720b3922ba822baabeb4bb53020822bc2e3254b50b548773a93eb1ea505d285e9415e21ea5053187ebc17725f750bac952d43b9e16a9272085c643ba616f30f79857cc2f6617f305058792c13d616d304e982f4c19321f0b0b45826cce3922acd040483094124a24650ff182d8abeeb1ea50457901d4aee97775861183412aeeb08250bb759dd6165a0c6304318590c72816b758aad8756c1236169b06438571c138e22a0aebac24ec1a76091b058d8571c158e22a0a2bad52d43b9d7975b0208e99489616975a23a969d292eb1ea504d2834e4167217a70ed38db54b4ea272106639a9d412360ca5057e9c862b4eb33e105965a9d62cc60cc705638246c163615c7069d8e5a417c56c758596900243dba08dd0476911d6130e2001132e561d6134a16630f928788c17c608430bd1501d63c464658bfdac26942cc61e430bd18208c17c609c52dcc51ed62fa60ce90fe9876ac2f594bb584008e994c0821719058c856a49ae15db5a7b485e8adb6b504105f1536d63d4a0d4530209d102cb6b214704d2516d62de209a5055287c9473e949b58b78826942cc60b652b5a82f8c154a0c890f0897f547e4956b5843e8caa472d209590508855a2d56b16f104d28598ca96a0b6506528229417c60c890421821f45c1154b58b78826942cc615e50ae287714191221cd05f1542d6134a16630f219dcd42bca473504e28a252ee6b16f104d282d945fe947358b78826942cc615e50f62827146d5553358600821c43fea3e730f908fc82da6b) (ReplayFast.packedGroup 6 0x4de30b169528c10127f230f1482d8c2fc60cc505f19810463621fc5375185744b6fa1fa8a6f1c2bc43d4a0a630fff82934189a080905b1824943aca0ac504d49078ef6b217830b5157b8e10020af10f528298c3ffe5f232d319a024611a0b190554875a49c066963064082b4c3da615d30b698274c3ba60b33063985dcc1496154b056587cac14d60beb042585ecc13d633ad0b169528c10127f2305b1833149ac65d6329b1826a4e6f95363869685eb43f520ce92c605758e3b521e8332515358e1a5a563518d885eb43f520ce90fb498a02d2c709a5069682cb415d208e90bb485eb42ede08af0676826a43b521ded05d882c9485855a63840082bc43d4a09a505318598c3ffe16ab0f55826ac3b5616d304e98774c3fa60c730bb98202c1496154b056587cac17d60d0b042585ecc2fe609eb0be9858b4a94608093f9182d8c2fc60cc505f1875943f8a4ca30f149ba8c675a0c812b1a82264fd463af5187a9a68e197a4b830abe82bf4115e0a910b6c5fa8e11d2176906925ba8e100209a50bf082e245b121f510b6882d043b9e1faf0f6a85b14197a15e51a7b855ec5b360802a651d50a42bbd74a38fac83262a94716cd0fff5928e3d4a0a630bff9fc8c16c60cc50f09856f43b3216a931ac5fc8e159a1ffeaf91c200415e21ea5053185ffc3ffe084d0be69c00cd2860a013fa19a70c163268090aae87574194608a30b5587aac135615ab0b698274c3ba60bd30bb98202c15160a4b0695829ac3ae60bcb0b358586c2fe60ccb04f58322caf861d552c11826243b1215890b268759416c609bd0f128289419321db9042c9d0a2b0470af10f528298c2ffe08090f268798c2c261d653d3487d243efa0b34abe1c2bc43d4a09a5053187ffc149a0c4d040482d8c124a1e290eb28764c128a177d0648822bc11920cb10bb782c94be0169c38400826941a5a0b2d0eb48208411d20c210b1085da415d2176f045782ec4164a70c30bd6833b413521da90ef690b0e3b9e1faf1c8785b142eaa35630476833f42e46305b048d8251c6f460802b861c2bc414c617ff39a187ffafe87080105788298c2ffe1fff0f0c8c254611a08210610858842ed273438f55826ac13a61dd30eb982f2c2cd60ccb049a85cd43aaa1f7d04c9829344cc96943840082bc43d4a0a630b3187ffc950616ab0f55826ac3b5616d304e98774c3fa6083305998202c17160a4b0aa5834ac15e6161b0bf9827ac2fa60c812741878642e3230950eae8228ce7060a4d06269760c10120b6337548324c3aca1d9305f1835142afa1dcf043e92e0ec7920802b9c1c2bc43d4a0a63068a9daa48b515d83857887a9414c61fff052683134101209d105b1824943aca1d93056287f8411820cd50fcc8236419314e83857887a9414c61fff0ad487aa43b9e254d1c8752a0e10026809184682c6415521d6927018320415a61ed30ae985b4c13a61dd305c58292c3cd6176b0579827acd6060d2d053187ffc2e5a09a90ed48773c721e0a4d062698ca2d60709a506968298c2cc617ad067487da43b3a176f045785a8c17620b2505418204c2f060b630fdc85aa4192625550ee782f8c12361dc51df55380e134a0d2d059682ea42b521ea90bd687ebc3b9e0c9d067487da4106216c50bb7822bc164a3563047685ef416863e370b7c8cf044dc209bab801c20043b660bb30bd985b4c13a61dd30565879ac2ed60bcb0b358574c1356495934048c2343b9e0b193afe83204128215a9152a8e43aebfb08010696820842c421769057485eb42fda16a31cf185cd2c3fb1fff397e876cc2f6616d30ee985bcc3e56176b04d5878b4defa1e3f0fa69f8f2e5fb48fd0b6985bcc3e56176b227e878fc959209eb0ee9826acdef944fd8f9199524fc7a2ae30aef523f62d5616eb3a948774c13e608eb31be9bdf61a5a680918469fb6413460b193dbec5fb4d7d15b7d8f52820443e8a0b88b9bece43c3b9d537da004878fac6fb6c750f1f50df610026809290c85c6416320d411116555f63d4a0a630fff829c4db7a1e3f1dd18754c6b3643bd0b69822cc3b6616ab0b759a024e8fa16b30f59856cc13a61dd30fe982cac3c960cab0575824b49d9209a32b2c8568ae8fb08010bb887dc4a77a507d064083504af7a52191846541f610020af10fff824c418420809058c82624682957bd840082bc43ffe0a0106a087ac4611a1749219454ef610025abd057850ef6e1d2269b1a479a022db7b0801057887a943ffe1f232f1e9f8f411ea0a0d2e9e92af42f4a0c6513988e9942dd61deb0b6987f4c156608730bb887dc4b57b715125a082022957b080105788d66cf17a17710fb89c5443e620c81046883504101277b92d9e5e2f63ffe0ab30f5985b4c3ba61db327e4582f610020af10bb887dc4e2a21f310640823441a8208093e5c96cf63b660bb30b698274c2de60af30f0c8c2542bd15d3d8400905946b36693d0b6982acc2ee21f710f989f192d27b1fff0ed985bac61661eb30ee99df22fc7b715d0eef578f63ffe423d0eef8283411621771055987acc2da61dd30ed985bac1956273139e4508f611ea675cbe1ec20043d4a797530208e994cfba16d3055982a2c149669dd0eb282b444e620c810f75823a413a61e191c6e8562c18f26ff0b3eec20043d4a098b0b7589cc4ec721d650b258792c13a61dd30b4587accd3ba0ad10b388320411d21e19063c82012d3bb08010ab885cc4190215a90f0c82fe412f15edd8400834b43b660bb30bd985b4c13a61dd3055985bcc1516158b0ae98222cbeba2b8d34008e7fc3d3a169d0ad4832042e621571063c82812d1bb08010f528e9943aca0c81052585cc46c5d5f5d869685c64163244b10ed491ed2cebb1ea504d28598ce2ba0a650f4282a14110a7fcd0f5b87ebc2ede0b650f868788c3e4a54f105f1969d418860c871e9685e8ae2bb09a52d969ff343f8a0b650bb292bb4b4ea57cd23769e974b5da097abd2ec2cb4eb3a1fad33ce822bc1a1a0a432eba8bd2445420cc705638246c16360c3b055d8591c13b615bb0b4c826942cc6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x690aae95c76848db16d2b84d282034572a3d9512ca88c349a16722b27159f8ac3c721ee50b5c908ac44197e2bb3158cfd4dc5756d91e38538ae3ffe159f0b06832dacc571ea505b0888341672422b2515d75846201722b8fff82edc2c1a0b7ea115c20043d4a1fff050c8ffd496163f0d26258567c16fe0a370b3b82bfc3bfe099f0fe48aa8419423c7105308786c1a36171b2b6c99c0412360b1b0f8d8cfd4197a2c6d0ecd87e6c19b61edb04dd8311c128e179b0fad832d42b5e16031e4d855f485960be13a2a87f8414a21db305d985ecc112216d304e98774c2de60d0b0ae9832042ed216d904cc87862859764cb252585b4c10162c8116fa99cccc19564cb939885bac3bd616d30fe98202c10e66a4b382a5832e949616d30599831cc10160a8b0ec58292c2a960acb0f1587cac3cd60beb24a582ecc10e609d30fe98342c16d6161b0ef59e52c112243d505285e52e3ffe38250be6883c292970af10b7887a943ffe6a4b1c1282134149a218904048759412920945064490f5485a56a4bb12582bc294970af10ed98c614c49708910b488294410120a890f885312e3d4a09a50fff8754c2c1a1717065b85edc18ee0bb7045b87ae43ffe0cb52dc58b6842f661dd306508f1c492b256d919fa56e2e97160ca139c552e2eadb27e70b9c5c7a9414c61fff19fa925643ba617b3050587b2c195609eb0ff58f1c43c360d1b0b8d99c0412360b1b0f8d832f458da1f9b0f6d826ec2ef60c4704a385e6c3c8e1f5b0b9b8580c7936745516408b7d4ce667f0b0aaa82e542dfa0c9305b183134118a162d2d6c8b62419461d4b1d1293502fe170af10b7887ffc3c2a0895221a9a02c149a080904a48b34c19114b0b8fff8aa84ba16160d065b82edce2155d0b8acf82dfce2154d0b8fff87c5c2c1a1636b285c269419720c7d14ff8d2fad21709a50f5c9c42ef7123c70a885caa84fc91610b9b3699dd43c865df2af05cb3d413a96e0b8bbd8a45479e1760b8f5282614def9660b8fbd9e72412e97a0b863e8556442b630daa505d4864beb9720b84469c0d2a4170a8d381a5882e7cc21602a105c598c1a1a36c0ae05c5ecc195609eb3c995d02e604e4934aa05c26942d8a08693e695e02e79b66318ac05c78c43e09680bafcc8300290171fff0ed9821cc2da61fd30f95877ac4e621e2ca7f9c7644191177f38fff824b46b366014a3f9c5bc4134a0c290af287b2414a173f38f5a9bb22a7e7166306838571c712a0be2aef9c2b1c6f1216f8a6f9c780ca3925d190ac8944628be70d0d16ad8b9244e423c9b066382b1c2d8e091b058d87c6cdde715c70f138309c12f66ab4b379c2fbc194215f7297956bce3d4a0b390f0c52bce2de6587304f954bce3d6e1d9f2e798773af9e717dd2c9a573ce3d4a1fff065a8d66c48d21f2b0655980542da61dd30ed987acca06615570efb82e7c3ece17ef0eef87ebc1a1a6373050c82ce49c827e3d04ae8571c6cda2ba4b1b9ca894b26a164ebeb9c7c6c2d0e5a74b6b9c34b42e3215a30bf6879e4ca0145738f528298c3ffe4a730ab18285c3bfe0c770ea9856147cb6176b047582bac2da61dd30fe9876cc195615b3194d529ce3d4a1fff0afb8767c3c7e1eb70bb387f7c17be1dcf0ea9856146b362b133039561ce2da61dd30ed985bac19564ec8b039c200414c61fff123487cac11560cab0b698274c3ba608b30ed985d2c3b9616eb0b998752c2d96096b0f598c2cc3ee250332d598c63414021fe105a08d56c4eb61ed5062682d8cf66608c30549876542e694eb384c187a0cf6b156b3840083204631a17c105b856ace2d7a1ebd3dac9eccae5670ad30ae985b4c3ba61f2b0bd9827ac9d914cb38ee385f1c16360c9b045d878ec453558b38b318321c2d0e1e87048d87c6c193609bb0fad82f1c3d760be306a19dcd2ce670b4306a1825f2f6670d2d04d187a8c7cb616ed0bc154cce134a166305b29dbb2fa670ab30f5985b4c3ba616eb0655944d2ca6709a505928b572f26773c90fff564ceb8661ea4b499c7a943ffe15f70ecf87adc2ece0bef051f87f7c17be09570fe49a4d4101a0d0d0eef924d42bbe1f4d065a91b24194240332e19c5e9418ca1e650ab289cc474ca16eb0ef585b4c3fa60ab33819c21cca067177129de87dc280670b2d0fff9e2f43c5a72d30f9585dbc2da61fcb0615856d4d3a636630ad08786c1a36091b058d8331c16f6178720e98315411da16232e4c8e0543cb969d3859682fa411da41d31c6d8331a83a70d2d06768290c2f5a0ba30fa18c44aada70ad30ae991b4e2da61dd30f9585ecc13d64ac8b969c7a94190a08b10bb850b4e18621e48be69c2cb47b0e3cdb126d8cb6ae9a70b490bb85534e141a1ddeb269c269414321eb90f5287ffcaafa1eb720698754ca6f940d38fff987f4101a6c750f1f830343bbe5ee30b7987bcc13e615f30b698274c3ba60bd30569876cc2ae61df3048587c2c2e961dcb0b5585bac18661733053987dcc1816168b0bc58752c2d960bab04b585fac3c960cab06759a024e2264ca3040082bc43d4a0a630fff9ea4c3f5e7b930be682934189a080904e882d8c124a1d6505629078c2d7a479306408324476d22a89051083264126a08d50fcc51e4e3fc23eacbdc9c2bc43d4a09a5069682cb414c616630fff858b4a94608093f91878a416c617e3066282f8cc08231b10fe285eb4dd460c9d058a85744ac6a0b890ee782f842d8a356313c08abdaf5270af10f52834b414c61fff2c49858b4a94608093f9182d1416c631b10f4185eb42d461ec312325624e10020af10f52834b414c61fff0be682934189a080905b182494da260a012c89834b414c6172d04c1824543b2a16a3060e82a4c3eaa1e34b689c7b44f22609830b5182de415861db8bc89c34b4b22717ad3dac875f457fd7113840082bc43d4a0d2d053187ffc994650130ad4876a42d520c810bd68226415d2741305268313410120b633dac824942d4616790eb25d04e14c616630fff858b4fe460b630bf18c3d4d3460be2a809c2bc43d4a09a505318598c3ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab316ff54d1e134a6a47050c9951c3c7e3a3106698c31c79b66932b2a3c7a943ffe1f230ea985614618e31013c05924d42bbe35833959891a4195660150ee987ebc8ae61eb31a4f9502ad48f0c01057887a94134a0a630fff8593c3d0a6bfb2f7d85aac3d5609ab0ed59f1a44fee16d304e98774c3fa61faf045a82acc2de60d2b0f9585dac19660af306858212c16d617b304f585f4c3ee21771281987d443c621ddf27fd9221c15ca31010ae382f1c12361f1b04dd85c6c6b0615df2203825742aba737d059c91a64cc920b4904048262480721689051687ac42b260c35041a82f04fd460d250be185b6410825af30f51856642d820a832b955221e18020af105968298c3ffe35830aef9101c12ba7b892b1d9cdf48d3266490fe282d2410120989201c828b42ede1eb10ba68564c17820b63042085f8c2c2272070b018780c177a560704769d5a4150e0b23058d8776c3f7625a50f825581e165a16630b918597411fa1f05142d82f8ae40f0b2d0b318251ca232091b05de8321c2b8e1e2704768bac417c54407840087a941a5a70e90ad18268c1a720a831339876743ff20c210af453fee134a1e3f066999d741a1a70353eb982f1ad7f71ea50fff8794c3aa617a50632855944e62593320b2878fc74ca16eb0eef87ebcceba0d0d0f2185b4c2b8e70e9048d825745e815efb8f5282694e1f608b534b595b4c3d6a0d39059c8577c115e1dcf35b5891a43bbe60150fd785b1491f61e3f066999d748be66f992d3a83294b16548fbb404988eae1f709a5364d87c8cd0127e9b0eef961ec15ca09e50ba98c4042b8e1dc705e385f1c12360b1b0f8d8326c2b0e0947045d8791c2e3616870f1d830043d4a0d2d0596911ec2bbe6c7b0ee782a6416724e590bd68327499023feb04768c2acead252190fd782a541686089d060185dbc2d8216fd329982102d8f70c01063e8344465e60921250c511eec47635831acd561ee3d4a0d2d0531966ec15a615d31acd85b4c3ba60ab30b7985dac13d61f710ad18268cdae60d39059c822bc3b9e35830aef831f41a22563b268c833f468360ced0bd6888ccc80159bbb5ed988ec2bbe7b892b1d9c3a42da608b30ed987e2c91b60c01057887a94134a0d2d05318598c3ee21771185990df43c621faf39be85dbc92b25d690ee985eb4ff024d8105058792c2e560c9d0af991204d73249c105e98798c2fc61d65067582f8c3f8a0b4906928568c164608090f5885d64150608130ff185a2417820c591f39821041552091b0b0887e6c137609472b958bcc419ca0a87052882c6c2f3655c10bc8558ee18021ea5059c8773c18fa0d1128e48780c12425118b11dc7a941a5a3583158992bcc48d26ed904d187cac11560cab300a85b4c13a61dd3067985bac2e661f730ea585b2c3d66760b0fb899f6e1a7246db0bd68767467156bdb8f52834b499b615df1ac18ac4c95e62469376c8268c3e5608ab0655980542da609d30ee9833cc2dd617330ea585b2c3d66760b0fb8834e48db617ad162988f4a8db7080106968298c2e5a16830af685fb416c6318d068c82b0c140215e8a66dc5d54b8b670e90b69822cc3b661f8b27ad9236e136615b3144f82f4c3fa615f305759bd6ea5560b18a7adc2bc43d4a0d2d053187dc42ee2437d0f1885dbc9cb61dcf24ac975a43ba617ad3fc0936043c96172b064e857cc89026b9905e98798c3aca0ceb05a48268c3d621f4305e0893ca9cb70d2d0596831f41a22625b1a0d832743f3a17ad268c93564115d625b8596878742c3a599aae2dc7a941a5a0b2d069c82ce4115e1dcf063e834449a320afd067e8d06c19da1e1d0b0e85eb48f36599b0ed99b6642da66400a3cdc26942cc60ab30ad985b4c3fa60aeb0ad18268c9d6643990f6187ebc2fc6176f0b6282f8c164a6f98accdc26943ee230b30fa887ebc8ed216c518395fa6e1a5a0a63294c8568c134616c3066185eb42d060b630b75827ac3bd616d30ee987f4c156615d338195b26e134a1e3f066990c6c15a615d31acd85b4c3ba60ab30f9585ecc3ee2671b057887ffcb4ea35830aef9cc6ca7d5671b857887ffc2d0e1f1b05e39f8f4e6377151040482624ae01431b8fff9ddac2bbe6feb04ae969d411ba0c87054385a1cb752091b058d87c6c3d361f9b0b3d857ec11761f5b0f7d82f1c79360b553f1e87d34d03670e90b69876cca0661eb304d98774c17a60cab0af9828b42e32084d2c0d919043b9d581b863e8f19ad0370c010f52834e4167208af0ee78d7ac18fa46a8b7f5c30043d4a73eb059c8773c1a2251c93285824843d82289ab9f5d8faca7d773f30eef58fae11ea70353cf58773c1a220c7d32858a7fc10ea0b552ce45e7ae10027aeb0fb885dc4a06672d338a887cc419020ad106a0823443c8277b9305e91ae465297aeb8f5282acc2d661eb304d985b4c13a61dd305e9877cc3f960c2b060582cac3c960cab0af9856d4d7321d653320834b4fed660210bd65fdae1a5a09ed31b89d28c3c31776ba1b5969d42d0e1f1b05e39f8f4d6d71fff1ac19e2f43e9a480b281950dae6b0624690f95832ac2da61dd30ed987acce06a0d0d28198777ad2d708b530d59a6ace5662b132579826d49cd55e6b8bac9a764ad494e6b84d282e7c2bee1df738d5829c43d7224690f95832acc02a16d30ee987ebc3b661eb3281987dc43bbe1f5125d5878fc19a666f306868790cf9e616c531b99f8f42b8e0bc737cc8246c3e36176504dd859ec198e16bb2eda52eae134a1f233b05929cc2c9e08690b629e6ac12ba63190ad18321c15063b9abcd5cc09ca81559ab855a926aad35709b524d5c7ad42bbd71ab8f5b87ad4fd5561ab8b5591b4c13557eab8afb877dc2bbe64ab23648ac4c95e67cab04ae8d0d42e320b1931be94aae1a5a15a33dbe8268af957246906558774ca6fa760b2a55c55842c9d64ab84d28334c62021e3f0aef91b2456264af31234832ac3ba615f73b058c31c2c9d772b85868777aae576b2b0b7c8274c3ea216b30fb85acae14e60c0b05c4831643ea20aa90b7c5f4ae9456) (ReplayFast.packedGroup 6 0x55f7b6de8571c123609470f01831f42bbe78c7040698adac3ef1fff045a9a5ac101a0a0d04da8777c65ba6dbcb37bc5f3499ed46f78ac78277c2c6e0b17257bc78fc136a74673e959f69ce02a0abeae7bc7ffc2c1a4c66a67bc3004165a1fff244b9a85c3c5a080d0506971dc2e521f290454832a42d4e16970efb8563c3aee09b520eb935dc3eee364504318331c158e091b058d85eec2b8e0d3b2999834129aef1ea504d28598cf96e09450ad29fedc12920d31303b82ddcc4ee4e77048d8571c549a4a76a73bc5bc42cc6093b04a3879642c061e11057e8c83294ef16630f9d8571cdb6962778421821f46c6a1e02ae3bd22dc83ae69b6a63bc3004165a0815060a85854173e085f3b2b826d41086660b0aaa581de16d2169115745fede10020af106968202469ca1db305d985ecc3f6608730b698274c3ba60bd30fe9820cc2de60d33068587d2c1796161b04d587fcc3bd652972fae5a6de18024eb72f5b9eadc3f02155704da98392bd6f0c0105c09c15a9d6f09a50eef8217c2f9e09b52b625eadec56e0b9f3b2b8573c136a087d1ead58ade8f8e42b784da9c0d2f96f1ea53e1e82894184a22e0ba5bc7ffcefe6080d0b0682834de6e158f245bc277c2c6e3ba3058b82efc136a26d136955bcde180209a5059699b5c83ae76373e6b9575c554261370f94832a412da1df7040787ddc6c8a09b5043188884198e1603048d85eec2c8e0d052fab82c942df96137b8eb826d48fae3149042f82b9ce9e17637840082bc43d4a0a630fff85694168a51e70b1687cac195616d30ee982b4c3b660cf304858772c3ad616eb050d87acc13e6080905b18b4b419020ad10ad4855c4612a1e1906988352469f215e8a3ebc3004165a7cd738eb826d4abae5795040a8305416de15550f11833ec60920862aaebc2bc43ffe49173e1e858b4bdba350d35cb5c75e173e1f670aab91f1a83af09a505ee82e7c3ece15570efb87ae48f8d66d78f5285f8c2e8a2aa1366b82f74173e1f670aab877dc8f8d7cd7857887bc4eb2d6cd7860082cb42cc659570f94832a43bee080f04da9ad5c123617bb0ae382f8c10465f578f528598c44421603057e8314c16ee0d0538ab87ddad6af0af10f528251c198e1e03065e8318c10c60a831b228784cf87a5edd06128d434ff2d5957a8ab8777c10be5056b8abc2094f8795157860085bc4ecae6c570aa88555c136a61a4bb2bc3004165a0815060a85854173e09b50aaa85dec11f6091b0f8d94fcc168e1602b62bdc15c8f8e745784da8d1b42c0655512eb08598c17c60823302b5c15e3ece505784da95e52c0af3815202bdf2443b457f9785f585fac3fd616d304e98774c15a616b30f7987a2cd3b96b978f95822ac195616d304e98774c15a6168b0f59827ccd3b97597840082bc43d4a1fff0b66858b43e5608ab065582aac2da609d30ee987f4c15a61f0b0b4587acc13e6094b0eb282d24571a15711de69f192a52f5be7044c85eb471ba69710ed487bb411d20c810f488765415a20935046a82302912f0801057887a9414c61f2b065585b4c3ba60ad30ed9855cc19e6090b0ee5875ac2dd60a1b0f59827cc10120b6304928b4b419020ad10ad4855c4612a1e1906988352451f215e8a48bc7a9414c61fff0b6682b34a3ce34e505b183344168a16eb0b6982acc2de60a8b34ee5a85e3d4a0d450b549105c2da616f304058292c73fe1e190eb285af4431229fca20bc2bc43d4a0a630569876cc19e61f0b0b5585bac10120b6304928ec94c082563933ee8b4b447d615e8adf3c7a9414c61fff0b168313416c61d7d04e1828943b256de78f528298c3ffe17cd056682d8c2e8a1583055e8784a93cf1ea30b768268aa3cf0af1053187ffc2d9a3ab0af73c34b455c65c0b0f95822ac3ba616d304e9878cc3e660b4b0415858ac2dd60a730b6585fac2b6a7b672c738268c3d4616ed148985eb2b1cf080106968298c3ffe0cc30b619659c16c617ad0ad183134157a1eed0f6a82904ad657b678f52834b414c61fff3ab3930a4198616c305b185eb4189a174518d85d59e10020cd105b88a9ac2f821ea0acb3c34b414c60cc30b619459e16c616830bd65059efd3616ab04d5876ac2da61dd30fe982acca4cd4667bae39a02413561dab0ee987f4ca4cf17b30be99271a84cf0ab32c3987acab8cf0d2d20cc8298a98cf7c6928e35d19e4a926d2b11a45919ea59261ab1589891a495e63d690f95822ac195616d304e98774c19e616eb0b9987dcc3a9616cb0f5996e9ecb4e1f70b5d3c26942cc616f90fbc8350c4dfe17b8bed3c7ffc196a0abeb6d3c7a942ffe08770ac2857facb4f1ea506969a024ddb2760b33ed8268ae34f0a630fff824b462c21e2cbf53c27742ffa15fd0efe83374e00156a78bff87ffc10ee160d0aff56a9e3ffe0a370b0685c5ae54f0ab304d9856cc513e16d305e987f4c2d5615f305759a024deb544a786a1825343ee958a78b318294c3f261ff4b853c5ffc187d50a79f2e98f242ffe083f061f9dc9cfe014f27a7808556aee4f09a505968598c4cba09a104308786c1a36089b054d8246c16360c9b0b4d87e6c2ab61edb04dd85e6c3d760987067899f342b620bb1236c85ee43ef20cf90f0e9a02c1a861e1105f182944194a1790bd13c556cd6ea091b0643969d2e44f0c010b78826942fa21fd1064485c942bca167b048d8786c4aaa0b2104205609e17620cf0b413c2da4a4320b18b813c7ffc101a0c0d06788777c3c620bb10bb782da4163222ff0b7951f1e3ffe53470406828343bbe7e3d0ae382f1c12361f1b066385a1cb4ea2720bae3dfa6ca5327f470b558568c2da616f324635271e3ffe0a0d28195471ed0127f46b0e3c34b42e320b190ed496fa2dd8f0af10bb582bac2da61fd30569876cc2b6658c70bb852b1e1a8a3feb0b549d8e42f5a1e190612857e4bdba16ed241482022c98f0c7d0688937caf18f3583380a5631e1a62403904045231e1a5a1719058c85fb4bcb252aabfa3c34b414c622b33e348268c2b4609830f4185eb43b3a08c315a982d8ae68f))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6801064c98dc2b07f483f341fc7584173d483fa5ef9c0fe3ac21e3ea81fc2ad4f711603f8f528298c3aca6581046285a4476d234f905b159f7e3d4a1fff04a985e9418ca79b0a5efc269419a64ddf063785f7c17ba168d36efc20c4e0494ddfa28f9977c3ac217eeb2efc75842c7e083f2cefc555cd8e969df84da9979293bf17ff04ff8305c17ae088f044f87d7c14fe1f7f0aff830fccdbf579f3c189dd7cb5bf0b2d0b6e8777411d972df8f5282cb42ffe1fb90542835142d52615f04ae85c64c08217a529af827fc182e0bd7044787d7c3efe15ff061f85b743bba08ed3bafc261c2d360a9b103851d7e180216f104d2855443aa20c372f8f54d7efabe158f21afc2f743bed7d5f84d29257c2fbe163f041f85fbc173e15570f1f87d9c19a66c74a4afc2f7413be0b1734f75857e134a17ff292f8579c15ae1e0f0f2f821fc14fe157f05bf8334c2fbe09b50f5c9482aa4bf16f104d28598c2ffe705f0622829143cce08570b7b877bc113e159f066987ae4bf91705f8bff9ee7c13fe0c1705eb8223c3ebe1f7f33cf857faaf3f328f340c59e7e80123e5d340c5ee7e134a0b2d0b319567c2ada1d6d059e85cf43fce15d70b7f8334c3d724b82aacfde67cb13e459f8eb0877daf33f0c0104d282cb4102a0c150b6f8277c19a6789f04d28598c173e168d0aaa85dec11f60cfb048d87c6c193615c705a387b1c18c6649f0f9787ce43c06160304898a252c93f28a5399782dbaf13f09b505cf5627eb63e671f284f826d43c7d509f84d28334cee3e09b50aab57c7e2eae1e293d13833c2ee3f09b52b8fc7d9cd8e9671f84d282cb4a63e1662ad8fc2694165a16633a8f94c7e2e061f03048b830dc17fe0cd3361482e8aea3f651f2a8fc75842aad651fbc8f9147e3ac21f66bc8fdf87c55421d6104d287ffc3c7e0cd33ca49c732fc3f1d613a0f5787e3d4a17a51398981042dd609eb0af588fac2e3216d30ee982f4cd002080b05458222c3fe6358d36d8876e2e83f09a50f1f8334c7cba64d2bc0fc22342ced581f848d8786c40e1481f8b318786c2e36091b0f8d8251c178e29d4b7f7c2bc43d4a0a630fff835142d524e410b8c8774cc08224650bd9832ac13d61e8305b182b3470694def84d28598c17622569067882f8c3b8a7226b4f7c257413ba0cdd05ee93bbc191a1f17053b87edc4da14eef85968598cbede09030b8187c0c11060c83061b82ffc85de0a76b177df5bc3ffd42ef8fff881c43caa16550f0d8346c12360b1b05038776c3f760b0705ba823c42fea27330edf971bc2ddd5f6f860085bc42cc6636f0aa885d442bae2f0106438246c140e08c70f2a88752c6df26d10eb087edafadf0cb52fae9282c2de61ef304f9857cc2da609d30ee982f4c2d5616eb050d85fac19560ceb06968298c3ffe4a6f0bd68260cdbce16a30b1682b0c7ec14a6f853187ffcb7ce1ec305668f0cc2d455c6f86069282ad8df08ed05119815ae8df09a506968298c2ffe7daf048182c0c2d1e169f056f833fc3dfe5baf33d7877fc19a60a3f04469415acf5f1fff0b0688acc7cb55baf8fff82574147e0bdd0eff85834456609a2bed7c5ffcb9ee692f04ff8305c17ae088f044f87d7c14fe1f7f0aff830fc8d5e080d275792cbcb25d5eaf93908bad484154eaf859685b743bba5551047651abe100209a5069682cb42ffe7c691d759acbc12ba16dd0eee9871c2e325f5d058c823b43d5e1da90ad482bbc3ad20a870f4385eb4164a0b1b064d82ba43f761ebb064082ee415a609050b699cd1ad65f7fc12597d7584d031732f91d28598aa65f0b2d0f0d85c6c12361f1b0bbd857ec3df6155505aa82e54ded21dd4ac97cb78478e1692f95509f8ba925f1ec704315c4be1a0a39fd0431584be75d670b13ca75f8be134a722f0f338215c2dee1def0b8f87a7c2b3e0cd30bf782f7497ed722f84d282cb42cc6482f0ab6875b4167a173d0ff38575c2dfe0cd3041f82f7468da0802a417c2694165a166326e782db42eda17030f8185b8c122e0c3705ff8334c2c7e0bdd04da9015c101a3aeb38589e53c3c5e64c73c63832fa9b9f16f104d28598c959e1d8d0fc68579c15ae1e0f0f2f82dfc19a617df05ee826d4b59e3aeb38589e53c105e59c93c63834fab59f080d381a5ab3e14463448a567c2694e99e0cd30ac78277c2c6e0b170f1f9fa9c95ed74cfa3a79233c17ba158f04ef858dc162e26d0a467c7ffc173e1f670efb878fc2aae5a750b4387c6c178e534705069f8f28e9f0c01059691bdc9b1e17290f94822a419521df73ea7d793c75d670b13ca7875dcf18e17f722a7c3444f415794f8f52834b41a8a16a911f59d8e4d09e171922079a002bc9f1fff040682834101e464f264785fda8c9f0ab52527875dc444230daa527c7a942cc60d450b549a13c6c8a222104318780c198e1fbd048d85eec2b8e5f5705f15a13e15e21ea53e1e97b74184a0809066890e3c3c3216f30f79827cc2be616d304e98774c17a61f0b0b458792c13662acca1c7c57e42ff209791c66855c29b1f0c012cc782e043ece09b504469a652b31f0c010b7896a3c3f0215510ba8828242aae668f18a495a3c991e0b56ab47c2ad4a215668fbd4782ad482617a8fbc6382d5ab51f0c0105969043c102a0c150b0a87a04e91e1f9f3c639323eb01e1ffeba47c7a943ffe175505cf82ad45cee15cf06a285aa4c61e080d05068555410be177b0fbd823ec12360b1b0f8d8256c2c0e0b4719728580c108653f2b187c34b4f8d23aeb38588ffacec722f9b0b8c85bb4fed61df30bf985b4c3ba60ab30ae994ac4a7a9410fadfb9983cac1e53470fff82834a7d5560f855a9f4aacc1f1ea506969c03cf01e7c691d759c2c4f18e0bcf27fb835142d523feb0f7c9d8e42e3217ad2207c5bb4ffed780f840690adab01f0cb539fb5a03e68da2c6d0f015c03e3ffe15df065a9cfdcf18d7ff7a9ea9fdac3ba617f2a7fbc2bc43d4a0d2d0fb782f3c958e5f5cadfbd87dcbbee4bf7844690adae7ef1fff3a5b83134149a084d337b577de3ffe55f7065a9931c2bbd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdf051f83284d8ea733ed690ce6e43d49cd218f5282a14d1d1f521a3af87c5b6a4309a50bff87ae41572174ed290d7684d031c52185b08293b0a4316630aaa85dec11f60cfb7490c246c3e360c9b0ae382d1c3d8e47b0e890c5a34f03d91218eb0832dbc24335ff1e98b04862ec21f16c090c2234d3bdfe2185b08213b7c4309a50bff82864f27eea210f338215c2dee1def0b8f8227c3d3e159f066985fbc17baba2184da826943d72720af510c5ffd0842563f5e10827fc182e0bd70faf829fc3efe15ff340c97584187dbc2184d28598c19a6175304698277c16fe0b170b7f858dc17fe0be305e39b5843c7d84218f5285ffc3ffe96c10ac78277c16fe0b170aff859dc2dfe163705ff8ffd43c7e9bc104a985e9418ca27311d3285bac13d61deb0b698774c3fa60ab32720821cc938e095d05df8aa84136a6d2b3cd866f06554226d161e06af062de209a50b31827143d8a0be33d208322415fa5540e1e0ff704136a7466fee0da5ac15e2690b055f9f69c84ce24690bb887cac11560aab0b698274c3fa61db30ab98242c3b961d6b0b758286c14e60c0b04b585fac1296680f0ad78e82441d208090ba4980fbfd830bdd0596826d4aaa2346d3a2b975843c0616030ede9b1bbad837d2b04db65b06180216f10f5282694165a16630bff87ffd01821d8d0bc68579c15ae1e0f0f2f821fc14fe157f05db87a15b08217df063782f74111a1e4314229c094198e0ac70fa8828c412360b1b0f0d8341c190e16070420825d42e2a0895069f823b43f2a6acf0b5f828343ee24267045a87ae4cfa980c1860085bc43d4a17ff69a085e042aa20b510ba882f5c2d021f170f42b61042aae159705ee822343c867039142282b1c163609db0b03825a4112a0b74e9a0c7a942ffe1fff3f9fbf8057c8209ff060b8223c3ebe1f7f043b87a14141a0c3f0adf964bc12ba1ddd2d6f93904190e16870f438774c12361f1b064d827ac3db609bb066382f1c3d7627317f20879bc3c86b840ff20c7ee4e8ddbe418f5282cb42cc69641642082cf42e7a1fb70f42b610493fd9641860085bc43d4a0b2d0b3187ffc16da176d0b8187c0c11060917053b85e8c3d0a0a0d6c208331c158e163f0edf825bc12360b1b05ee8786c16b60d070b03a110414620c310420832242f2a1fb10bfa6110616ea0c9531c26e106a6fe17a2ec20c7a943f720d456b809a4bb90831ea57880aaa05c0821e854820e7a043d6de04184d287ffd1f021eb705cf87d9c3d720a0d0eef9f8f4742a5eaec7c0c26942cc61fff4f4082835d702085f0f5c826d444421e03263b85c4cecadeb81860085bc4134a0b2d37059a77c3dc209e10540826042c121e093e1f82b9c136a582d16ad93084e90a1e033aca95e54198e0ac7052887e9c12360b1b0bb2833943c860abb068387c1c2c8e27f504ed856ec2c0e170740c085ee4e1a208f8c0c0c2cb43ffe0bcd0f11aba033d031f270b5b9a77b5d03c68104769a02c14ba08fd3085855543b9a1fb50afa71a06165a1fad044a8caa4424a3e7304fa8555355030c010f5282694165a1fff0b9487ca419520c6d049b87a14141a1eb90efb8203c136a22210b018780d2e0217a5063289cc4c08216eb0f75827ac2bd616d304e98774c17a60ab304058562c111609ab272087fcdae0217776400856e4508a1f512a1f8331c2ae236450fbb8246c3c6217bb0b8275c062d525e1ecb80e2c058e02692f0bbb71c06134a1e43142282b1c163615bb0523823e4138a097cc580c7a941a5a1663232787ef42eee1e4314228331c158e091b058d85eec2b8e15bb05f1823e417260c53057e825141a0a0b770fbb82da4104a604126a096bcc13521ea9340085a74d1b9f10184d282f743d721df7359f87adc173e1f6723e37f8062ffe9601043b824dc3e4e16b7053b87eddac020bdd0f5b75806d3be1eb6cb00c7a942ffe1e8536ff85e9418ca273120b2964ccc0823a650b7587bac13d615eb0b698274c3ba60bd305598202ce1d2158b0445826ac3fe61f710bb8825742b721f510f18950fc97fe80016400b6004187e1f673e9f760062ffe9001060b87d7cff81c801860082cb42e520ca9381c85ddb200309b5336299f7cf87e65e4c000c2694165a16630b8187c0c190656850b7787e8c16ca0cc7132a82c1297ff0b2d0b3185ffc2e7a1f7f041f826d495096dff85968598c2ffe612f3adf907fc167a173d0fbf927fe2cde083f05ee826d4884941ff8bff955fc13fe088f0faf879bc187e7fc104ae96b7c3bba0c87054385a1c3d0e091b058d87c6c19361edb04dd8331c11761f5b0b1d82f1c3d760a990b78826942ffe1e430bd194dfc2b7e73bf26a085c6416321eaf0554875a42e727735166993fcc3fb1537f84d28598c3c4608230bdc82f8c138a6a6d3b4c555fe165a166330bf82db42eda17030f81858fcf92217a2b0bfc30043d4a09a505968598cd2d64dbf05ee99b14cbca17290f94822a419521777381c87ae43c8628450fa88331c158e16c70fb88246c16361f1b0f5985eec2b8e15bb05a38774c11f216030f258251416ca09c50eb2929dc17c60b7705c9820941a0a1f76b9dfc5bcc2be616d305e982b4c3b6609b324e3536fe3bee7d3ebadfc30042ffe1d8105c087f9c182e09170fb387e9c17ba7c3f04da985c4bce237410b0187ffca06a284506738331c123627f53dd2832d448d2359b25799099c3e5608ab055587dc42da609d30fe987d442dd60a730fb98302c12d617eb04a5979aafe7f080d279f822343ecd4f3fbd9f822342ffe0c3f0b1f96cfaf67f088d041f56cfe9a7e533eb59fc7a943d0a1eb6b99fdf4fc3d6d533fa19f82234fa7d433fbc0f87adafa7f09a505cf87ae4a68d4d3f8446877daea7f09a50af2834144caa167abc9fc29c4e5be4c3eb49fc30042de209a50f7082784f87e1e290528578fedbbe0c6eb71fc20c49c7f0bb12793833c2ac7f09a50bff8223c19a6158ead1fc33c4134208610ad891b62a47f09a50bff87ae43efd7c3f84d285ffc3d720c16a61fd277c8b3e583eaa1fdbfc4c842) (ReplayFast.packedGroup 6 0x1eb1061083464671616830ef69aaa3d2a3080106968298c3ffe1fcd04098284c3d46176b0fb5833ac15d616d304e982f4c3fa60ad30b5585ccc175615f30ad98f5a4d01241a90fb8835046ab60b41060e834642f5a099d05ce87cd394a30a630fff82d8c159a0a2d76289a0241346176b057585b4c3fa60ad30ad9b5143d8a316ab0ed585b4c3fa60ab30be9b51467ad27458ca28c26adf521e4518b75827ac2da61dd30bb5826ad7521d851853187ffc3e9a8e9120c0721462ed609ab7828c3284ec15b0518f5287ffdff221d530efbb01462ffe8591061f7fe463ffe0cb56bc877e46134a772b04189429c3d8a5a3ec7c8c21741831f7918696b864414c5d7918bf7a5e462ffe0c3f0b1f85f7c107e1f670aabb0e43b72317ff4d488205bd7230a630fff85dac61c608eaf9c8c5aac135616d30ee987cac13d65134e1c8c7a943bee176704ab82e7c74c62b133959b06450b22098504d2891a43e5616d30b75878a5f3218591e3b0878fbf3230d2d0531aaa44ddb2680904d193acc3bbe772b0fd79b8fc2edee1918f6182b0ca2cdc1918f5b8f5a49b7dfe919eb496e9b7d232b13376c8ab8c13461f2b1f509659b1d231fff066182334145a96918f95832ac2da61dd30b55bea4611d6ba91b4048268bb5230cb5047366a478ec20d16f548dc69c1345aa918fff87d3465c61e2d340487cac195616d30ee985bac11d67ed92cb38268bb9231ea50fff87c8de222b9117e88b9c4549220ca70b9387f258ec1a4918f5287ffd5122c7610fe487c9c3e2e16b7381a6a24618021ea5059687ffc125217290f94822a4192e0af704fb8583c161e168f049bb18443e321fc90407825dc3beeb3117d8885fdbce23166305ed87f6dd242083afd88c7a943d0adb118fff87d34196a480b39599099de6233d6924e36cc463d4abd110f8c825dc8a9e1d77059cbfd83fa231d614a886f4463fb6083b0f8d8326c925e166305a382f1c2c0641710f01654463ece1df70600be4443f0260e4fc88c2e7ce069b911e488a44443ac20b9f3072a98439223d811588887ffbe223b6116f086c446141a86110407644463d4a1fff63b087f243e2e9e817908ad283bc231ea50fffbd8458ec21fc90f8ba4103ec2309b50efb6d846136a1df70aab82e7c9ac9a61185cf95c7b8c2308f54308c30043d4a1fff0686b08458ec21fc9790887e05ea41f211e908929c43ecdd211d10885addfd826f4cd108da0fcd8e9c211860087a94165a1fff049485ca43e5208a906548329c2d4e0c970b4b82bdc13ee160f058785a3d30221fc96c08d167c126d9811a1af826944442a2e10f5c87a943e3209777170bcb842eee0a850efb87a94134a96610bfba9784128a0ce505b2877151dc2c3e160f0829c531c27d4f1eb482b4c74ca09b50b6982094184a1e0305f582ddc69ca0cbd41b0b358415060c62e1f0c7a941a720b7704da929dc3c06fce1048d859643f8e1f9b049d859ec2d3608db1955697863d4a09a50b31a87841a720b7704da8780c2c06087d057e82f8c2b8e6f99048d822949ceda1e1c0f0b07863ac20936c0f0c269414e2b6e10bb28f26cdf320b5b1e969082b1dc33645389787ddb6dc316f104d283284fb5e98e11b2287ddc10c6753f0b9287c94198e6a75048d87844e031f2e184d28790c508a16c5321c78b8705c21d76d170c2f6d26c2083ac170c32857ec1fce18b31b138417c5dce18b3182d6c2eb608db048d82c6c2d36093b045d87f1c12b2504118ea7138694ee0afd31057e3862ffec7610fafa7d8331c31ea50bd2831942aca3a651eb49f0f361c30ca504528322417c61e110ea69296301c397610f527fd861942b7a0dfb0e55843d49df618bffadd833ec370a727579ff035ec309a50530858a418525d2adbb0c7584187dd761b53882cb32ec394a106a285aa46d65c761860082694165a0cd352b082054182a1def0f2f82d7c2dbe1eb93c4fbd58326c3091b064d8571c3d8e420ac1b0c331c158e16c7048d82c6c3e360b5b377973586481a1ffec6b0c2d84173df561eab0b9584173dd56185ee82e7b2ac30b395bd079586111a8520d2b0c2cb42cc6e161059e85cf43fce15d764b082f74107dc961a91f8200c128e091b0f0da458678e2083ef0b0fb28417bade610af382b5c2afeba20ef30c2cb42cc6a6610b8187c0c122e0c373e48822343b45966184d2832e461b5a661d4d0ae9842ca20b2740906e98754c20d2704da82234dbc9aa61f9308279c19ae8120f930e49842cce1f9740906498610020d2d5030834a416520aa7054b833dc121e0c8f0656826b43feee0614a30875843c6d94618f52826942ffe1fff050687a143d7209b53e9582fdc196a4af34f5082d7412320b393715855dbc0c30b610f3b681861942dfa16890875843e2e9e80efd0c7ffc14e29ba104068283462920ae734ef6de863d32be20ebd0c30042de209a50f708578419ce1da70fd3832e4e4e19ba1c5d0b4e842fce09d7409062e86106e09b5044693793a7430c010b78826953b4215510ba88342414121eb9415067687f3420b6146d08269d02418da19550826d48f4a8121044687a94f6e21da7059cbf803f34309a50f3387ae497ed99a18f9387c5dad81a9a18b86a86843cce085704da826943d724c712dea68686134abca10f5cb3a84154e0a9734ef67a863f567d2906356ba86196a0bf6e750eda843ace165734ef6da86180216f15950823843dc209e10af082c9c2cce09e70bf38785c194209b53b62925d55641b2a1860085bc4d3be15510ba882825054309b520987f286fa660b70de50e728416c20996ce50daf94d3bdeca1e59082034554209570aabb228369431fff2a6987adb29431ea50531835159a4216a9569085de4144a0c9905b187f8ce391c8a18bf7858fc2fbee0a10fb39e4d42c9de0a1850c87d9c3d4a1fff363a828fc3b3e15f70fef82fbc17be17670f5b828343d0a1ddf639083284fc79c7218ae382f1c12361f1b066385a1cb4ea5eaed590ef8843b4dcb218fef82fbc2fbe15f70bf787d9c2aae176704ab8767c2c7e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ea50fffba225e1120a76f444c7a943ffeb08905dbbc2263f92b308d844c7a9419423c7113688786c2e360a9b048d87c6c2d36094705e38261df612096516d0876cc2f6616d30ee985bcc2ed609ab3b057ec263ffef3092b6c8c4046b0276595984a7024166df309865bacc279a12d309a6338f5a415a615d30be985b4c3ba61fd30bb5827ac3b5668096f04734263ffe0cb532337d42618021ea5059687ffc2e521f290454832a42d2e16f70f0787a3c126e1fc96fd872426130e2f00c484c77dc2c7e17df0f5287ffd55e20a710fe48555c2fde0ca129a37782613465c670ad17b8263ece1ea50fff875843e4e1fc90ac28328416c209a72e7b87ffc196a246913fb9099c95e672b3158987cac11560cab0b698274c3ba60cf30b7585ccc3ee61d4b0b65bfa4338130cb512348ca8492b1cc098fff820342c1a0b2d0b31a60242ada1d6d04f18578c3fce15d76c04e1fc43f6d9809ec08b20255013683f0b5b720262ffea009060b82f5c113e0a7f7004e1fc410eda009cff8875843ece15570bf785f7dd7e19ff185db938ac3e4e1f171dd188d2414ee2aa104da89b44fc55a7f19f40b81c55a4187f18538bafc577e31d61041f76fc63d4a09857f787afc63d4af3f104c28c84b17e399f106967cfc63ffefaf161f88303507e1e3f184d19659c2b45c3f1fef8a0fc63ac21ddefef8cd60d03e1bdf18f52834b410ca2da10ed982ecc2f6616d304e98774c3f56176b05f5828ac105609ab0adaaa7c533e316c368f885eb353e317ff04d1ac7c45226175cd8f8d279c1a59d1f185318330cb2ce0b63055eb358303e31d616f787fbc7ede22da1677877bc62ac2164f4bc8bdbc45b41cef1abe49a0257d21f6f18bd9821cc3ba61fd304d59fb6528a21deb2cb37ebc7f9e2eaf0dd78c26942ffe1eb9061f7abc63ac2aaf18f52a0bc560a2096516d0876cc2f6616d30ee985bcd90a182f196098593bf9e3080d0650b51c47c260a1976b8b7d8569e2f4f18eb0858fb69e309a50fff875844cba1e29378098fa410c21e1b068d85c6c1136091b058d87c6c1936155b066d87b6c3f761f5b05e387aec6202bb7155b88773c92b21dd30bd98b684196ae7710fd798bbcdfdde77184d2820c456ea0b654a389ae9b76e3095d34048d60cccb264d2d5b8c2695c6e21fb9041885b14e04ec671045778dc63f5e4def0bb797d742de616d30ed98b684c5dded718f5282694165a17ff059c834e43ac2265d0f149bc0410c209a10b1f830fc3b9e08af0f0d8346c2e36089b048d82c6c3e360c9b0aad8336c3db6093b041385b6c3bb608bb0fdd87d6c178e1ebb1880b19c42d8a360126f7a3e4534e1c6718b78826942cc6b0e10af2769c71f220b2ccd38c5bc4134a16632b6cb09c410a21dc50ae282f8c191215b11f90709c62de209a50b3185794194a08a505f19207c1912087d32dab5d845c11d4719550b7d8328e30b2d271f825a42f72171d067c7e1c64da2690adc38c7ffc196a1f6ecc38c7a94136a5d611a36955446b0276590ec7824e4171de071a7988292b40e3c7610b7f701c78ec20b16c038f1d8417fdffb18ac7958fd9221dfb1c7d887a943ffe1e530ea9beac31f631ea504d2adac43eca0ae52b1f8c404130a15c70ee38246c163609bb0fddb7ac41a5a459f049ba36c43e860d050fbb82b0c3d86a2b14558a92c42f5a1683396c8568c7ac63d68c6d8c2bc43ffe96917228a51443ba617b3066585f2c2e561feb2564832d594a21d5574a8828b43e9a16cd0404acd442da6176b0f5182a0c3d0608f90bbb77ac63d4a0b39069c875dc16ee43590f7e945636d631ea54358826143d0a158f7558824db0d6398b17d58c563c3bee0bdd0446b7243d5631df705ee85a35b9218ab18b55876ac2da61fd30be98f5a4e1d1a2b1b404855742d561eab0ed585b4c13a61fd3055982dac2fa63d69233385dc42f860d316568692c722629f310696b98c47ad268097f98662c61a5a459f049b877dd59a21f437918b98c4d012e3314398a7cc47ad2ff31ae7b90e64e5b217accf98c7ffc15a615d30b698774c14960d2b0f9585ecc13d64ac9065a92aa30e63d9310b6982acc1a561f2b6598832843ee1cb31857887ffc131251e70f26832d43c59e331853187ffdb0a291316c9885b4c15661f2b051685a4ca3ce0b630f75827ac13a61dd305b58574c7ad25cf721cc900e42f85d931853182b4c2dd63d6905b1973dc1586177772e887ddb2263fe310b6982b4cf6b23d69396c7f8c614c61fff0b7987cac2ed60a2d0b4982d8c13d61dd30ae98f5a4ec15e631853187ffc2d5609ab30d585b4c3ba60cb5069587cac13d6ec51197f7c8c615e21ea5053187ffc3cc68fd104098584c2c9a0c4d3f6c85fdc3ba617b30f2582025106215a304ae9a0248a9e16ab0ed5875dc2da61fd3059c82acc2fa61d651eb49d34b10630af10f5285dac15d616d30fe982b4c2b663d690bb889accdd8e0b490bbb87dddcba21d64c7e8c34b563a216d30569876cc2d561d6b0b758f5a4d0125cf73f4d85ddd47a215a306759bb1c17a61f770be1857cdcba25328d1e8c2bc41a5a1fff054185a0def2217ad0fbb87675cba272a726c0b27442ee225510516797463d4a09a5059c834e43aee0b770b6282c94ea7edce11e4d72746e54e351b7b6887dc363a30d2d0fff82acc3e56176b051687d342d9acad10ad187a0c2d0696d10bd683284c801f6d18fe287d45e6a20d04cb68c200413561dab0ee987f4c2f6617d31eb4936a471a632310bb872b4615e268090aae87aac13561dab04e98774c3fa60b6b0bd985f4c2f8608091eb4900e359a30af10f5287ffd2d22e4514a288774c2f661e4b066585f2c2e561feb2564832d42fee1d556528ba544145a1f4d0b6682024198ab3510b6982acc2ed61ea304d182a0c3d06095d340485ddc8a9e1dab0ebb87f4c167217d30eb28f5a43f8a40390fb885dc43eee1f510f1882415e6a34759057c6cd4610020d2d0569822cc2d563d693404973dc13461f6b067582bacdd8e09d305e987f4c3ee615f30ad987dc42ee2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xace9863e8aa9b99d3b4e905b085f7be9d3c629069f6d3a610020d2d6c7485f950a521f235c74be3a67f822594dc74c32844461d8e9f874a23a43e460b612a558ee8b11d3c76146247c3a63d4a1fff45b4b3da43ca609530ea985e9418ca1e650ab2b01443fba09b53cd873da7eed20b6160287dda7aed20b610afb75da61a5a0a634db4858f43c7a093d069eb95a55ad20b3ecdb4f18a55ad20b610aef72da652da503ec5b4c7a943ffee3490ea9b34a43ba617b30655878b4125a9d6956b4822fb3ad30af1226487ffb5ad3780b3a05735a7d52215a2c6b4c31f41a2227aedab4c2ad5aad37d2b3f53be1c3cad317550f5287ffd72d21fc974b46e5a63ffea9690b06ba5a7929217b6d4b4c7a94134affa9050c826143d721fdf13688d60dfcd21d610bdb7f9a6136a52c91eb4ae1a43d7e090d2eb0abd843b423c7105308d1b4620255510f0d8346c2e3656d933808d60412360b1b0f8d830bd30e20aaf0ecd87e6c3db609bb0b3d8311c2f361ddb0fdd82c1c124e1f5b2b74829bcce6643d50528822442f2247f304a2aaf054fe208eedc34c20043ffe1f4d1730878b4132a1f2b0655832042da61dd30459876cc3b961eb33c647fea63a9e0b610fef77ea63d4ac9a9053885614190a16850f42aad25cf528c491d7f79ea62ffef3a904ff82f5c111e089f0faf829fc3efe174f0bffb3124187df3a9860082694165a166363b085ca43e520ca90b7b8783c2e1e1e8f0fbb85ddc12ee16b90bee87c6417b617db048d82c6c2f7615c70addba6a417c61f253bba7a6a6134a09c539f4726a62ffef8a94754824a4194e0c97057b85bdc13ee160f0f0785c3c111e168f0f47a6aa45542ffb0c754c5ffd95520b85053385e5c19ee15ef0f0f8227c2d3e9aa96d54f1d842b3d9aa98fff87c8d55530c0d660472aa62ffe82a90eeb82f5c18fe0a7f0fbfb4d243e4690a8c154c7a943ffe97290f9182614181a9d291f09a32a67b2a2b95118696a9c116e0c7778a4692a6e07e1676e254f1d84146d84a99ac1a84a3f1531ea50bffb42a42c1e0c7f59a4876dc130a094f0bb082f7ba15335834794642a62ffe1eff040b8305c17ae1f0f044787c7c113e175f0faf829fdd0918f29e994aad258e52d8114b94f01458ec21d610b3b71ca62ffe09ff05eb8223c113e1f5f053f87dfc2bfe0c3f336f821db665317ff6da474ca63d4a09857494b94a53a52a1290fa7828fc2ec20c76ce94c767c156e17610627734a61a5a0a63068182c0c3e5a16ad1ed8794a63f1e0bef0bb0822db0a53c7610f6f7e4a62ffe09290f87b1d84131de929d894878db525317ff04da8f1c52252175cd894c55843cedd1298eb0857db22535af32b6c855db42531ea563148329c192eaec915898e98ce56642677a248ab8c3e5616d30ed9a98a42b0a92c8d314cd114126dc6298f52b70a411c20b270fb3abb2456263a6339599099de8922ae304d387cac2da61db37e14856157851fc29c964af0a62ec21f26ee14ffb241432a9c90f52aa0a41a4e155715898e98ce56642677a248ab8c3e5616d30ed9ba0a42b0ac120f414e4b258241a829e7e48559c173e2b131d319cacc84cef449157187cac2da61db34fe4a4b255f919fc98f52856155f9317610b5b73f263d4a8bc90f7385f7c56263a6339599099de8922ae30f9585b4c3b66abc90ac28f04b579392c90bb082edb1793f5c9053385fbc56263a6339599099de8922ae30f9585b4c3b66adc94964a37235b931ea50ac2a37262ec20cb6fae4c7a9416c2176743f88ac4c74c672b32133bd12455c61eb70f95856156591a9c9840082bc43d4a1e5104a88255d839215850bb085c5b839317617e5085c5bfd938ec96764ad3255d9217977b646bb27b7e2f448e764c213ded918ec9d8288593bed931ea55a64b0b25d72232e35d6485614130a32131f996eb27c592a2c939599099c55c6dbf10f95834dd659316d30ed9a4b26bdce49c6f164ff7c54593aa910f4b70b2610020af10f52bc5243ca209510f4b82614fa660b717a64c75842e2db4c9840082bc43d4a0d010b008780413e21df10f5382615e722aa913404832843ac2172779c89f4cc3ee2177147a4984d42dd61eeb0b698274c2ed66d690659940643d618f498f95822ac195696910b698274c3ba616eb0b999fb64b8ce1dd0eda4c2bdc3e3ec76104cf6ad26180217ff0ec0b01c4182db349e3b0875fba693ba490aff64d263ac20a3ef1a4f1d843bfda349932e8218413421e1b068d85c6c1136091b058d87c6c1936155b066d87b6c1276167b041385b6c3bb608bb0fdd87d6c178e1ebb1880a592392931d610fef625278ec20afef8a4c7a943ffe1d537a24645263d4a1fff381f859dc3f921e3f1550826d5ec92bf610497955445e026e2afb24cf5a4fb4e48b7395965926134ac6711b0085b149bdeda714d386e9262ffe09ff060b87d7d1492ca49dbb0821db14931ea50fff87f25a493f8e1340c82f1c3e36171b1e38b0143f8931e0f053fb1d8416fd9c4984d2b1d842d720ccee624e9485f1c18c4985b0878fbe8931f236604b51262ffeee097fc482f5c111e089f0faf829fce14ea8497424e1fc4db4da8498f5285ffc3ffed0490fe4b8023a09317ff05b085d3c2ffe87f15984821dbff1309a505968598c3d72cb890ab6875b413c615e30aebbae250f121ea50fff87f25b0118789841f8758416c21fb7598482d3bd7131ea50ac2b602397130c010f5282cb43ffee689040a830542c2a085f40c487f242cca2da10b5b876cc2f6608730b698774c3fa6176b04d5877ac161af98934048c84bf31309a30ad1b3a243e86f791050382dbc12360bb1068385fd3a3131f710bb887d443c624f8105ba606263d4a8d6105278261560a2b3090eb085adb9d1309a30ad19719c150617af041882dd3cd13890904da87585a912da8905b0825dbb5130c010f5287ffc19420b610530876841a6e3aff0aa78233c109e09970fe489b4410820cb52b6c8ac4ce56660730ec76322617c6310117508580ba9131ea50fff82615ea12f889784487c5bf113) (ReplayFast.packedGroup 6 0x1d616d44826db077316f10f528598c3ffef7390ea987a343b1a178d0fc68778c3dce15e7046b82b5c141e1e0f0b0f8297c3cbe1fbf043f825fc2afe1f63555c87f2410ca166516d082edc3b660bb30bd9821cc2da609d30ee987f4c3f56176b05f5828ac105609ab0ef5856d42fbe8ab9069fbd12535528bf17b78aa7c35573e8b9695c82edb15730c8d0b8a82ad5e971d2b98f5287ffdee721f230ea985f7c191accb9045a82ad5e9d2aaa9069f732e7897217157a5cd607dee721f230afd8281c118e5e0ae25cc7a943ffef7390ea9834fd355284a8f45cc7a943ffef7390b0685614554217df0f5287ffdee721d535f9ca12a41a7dbf398f5287ffdee721f230ea985d54156aac58fb9cc7a942ffe1fff661c829c43f92b32955a4be4a5dbb2fc490f5285ffd5c721e85419c827fc17ae088f044f87d7c3efed2490aff60ce6180209a50596b77a5b27217290f94822a419520c970b4b85bdc13ee160f058785c3c2d1e1eb97fd8b7ec3b2739bd96254acd2507d2e3496d54a14a51292c76104ef826943d721e3f04dab55a4157e1fff76f482834916dae398bffad8e5547283e905eb6d8e6134a17ff0b7b85c3c111e1e8f0ac7958fc12ee17dd0b5c934fdb921aa398bffa6f650472174f05b0830fba4730af10f528298c144a0c253274608e78ec2dde96254acd25b5529c4904efa7763987317ff6524826942cc6cfd9441c8778c3cbe087f0abf82edc2fbe0b7f06468334c17ba50572f1f620e7495209a50669a1f6507b28039044682a343d6d8039efecbff662c7e1d61053b77f6777b21eb70fb382e7cb3bdcfd98b7b8783c2e1e1e8f0ac7958fc3bee09370646aef630fb343e904da820fb77b30bdd1550b724337b317ff503887dfb57b30aa70eb38785c19ce1eb566ec74f66154e0a970f7bb33a43cedc3d98baab9b6307b391210bf77f76775b20bf6deecc7ffdaad2aea0ceeceb7a4199dedd98653b6e435bb3dc5910387376618020b810ff3ba96419cdd5d984d2a73a43d4de5d98fffb55a5b521c5d98ef787e7c3d6ae6d8dcecc2d842c7dd9d98b7887a942e2a090d57b08f1c43c36171b048d87c6c3f360a070fad825d416ea154d0fa8832243ee272a7069c82ce4135e1e2f0ec88344414a1e6d9ed6c82a9c152e1ef70507aeb67aad215f6ed6cfcb643bca1d670b2b8297daad21d9ef96cc3004165aea59040a83054142a161505b38795c3cbe0b9f0f52ad3642b0a09850b5b85d84149db4d984d2bcd643eca175304698c4042b8e1dc70fe38246c1636169b0bbd857ec160e08db0650875842d6ec52146f48217d7eb2090d0aaa6fd662de21ea504ae857f43bfa095504ea88a5c62ae154d042687e442b9e0c89265982ce412921f2f3953aefa42ee21f430f1885fd3e6b30ca14aacb14843d4a1d61173b85adc2b9e8de9698482ce410be17af395387dc43ea209a504869cd64ecad95598f52825743fba09550527875842d6e416769848217c2f5eae590ae782ce49cb272a745588be6c990215f305e9833ac2b4609a3054187d0da311ae5984d2831f41a2216c50eea857ec3bf617fb048d82c6c19360d470b138280c91d253f2f52cc7a9558b2158504c2b0964588aece9512c87c5d5ad1a2599222ab5a384b309a70aa78593dc242dc59854db2da42d36c908d62cc5bc42cc68f990ec687e342bce0ad70bef85c5416c20b2d0aa7a7e6478e226d10eb08786c15360bb7048d85a6d1bd2177b0afd8281c130e16bf0aaa827549faa29b0cfccc3234121a0bb746f485afb1f33879963ccb9e65af33164f0aabab5a3cf330b6104cbb55a38f33ece904d361e66180216f1050cb246412bab9990f70877843ece2f01066e9fa9c2e2a0c8705438246c16361f9b0afd82c1c124e1dd5063e9d5a43b4e0c93349f8328412aa16550f93a37a5a612d31905736e66741329998ecccc7bed113199998f52826942aae0ca1408c87adc9e4e5aa93eb49bc043c52265d31c08786c2e36091b0f8d87e6c2bf6084704a387d6c2c761efb05e3a22643b9e0b39272c925649b021dd30bd98792c13d64ac9414c893ac1a8a4a0b0b8c94c0489021e83123260a6615e216f10f528269414c616630fff87ebcfd320be3064982d8c118a1d650fe2857943d8a0c8904a4820242c9a0a2d0fa6b7e443bbd88998596831f51ad20a03054a87e741879a099860085bc42cc62f01064382a1c2d0e091b058d87c6c140e0b0705e389b442aa21d510ba885c543ac209550b2a87c5c2aea8de904a685d5c17c617f50bc9877d3a6330af10f52834b416724e5924ac9ca9d15624d8139a08774c3ee217710bd6823142f661e4b0f18932043aca26e52c53857cc16920bd30404833ac13124540e48cc8cd5fc321f670aab8328502321eb7132e98e04f711811985389f4fbfc330c010b7887a94134a0b2d7df4a37a5a612a4190f70827842bc21de1054082b9c3f4e4a190b8a82435af4272711b5a8555419420b3905de82e54e54e08ed0fb885dc4190e1f510f188246ddfd21f9b0f6d826ec2bf60a5104b48575419ca0bb50b7c69066180216f1059685c54fa5615510ea885d442eae1597048685554172aefe9047682d0c16ea0a070b038246c163615c706a39b203dfd31663064382a1c2d0e091b058d87c6c140e0947058382f1c894e8c88fdf4c75853341bbe98f528298c1346e4514a2885dac88b21dd30b69856943c4a1feb2f8cacd4416c583e9e3b0858dbfbd308b50b5aaaba3bbd30b2d0bb6a01c3dbd3db1148a46b7a7c3d2ad693ed3637a7ede2f9e9340485aac3b5616d30fe982acc2fa6f310fcf4f67a47ad24166ecf4c2b4c2ba617d30b698774c3fa6176b04f5876adc7e191e9efd8825dbc3d30a196674687a6143208015a7487c053dd2a1290eab67ba62ffe16510bcb8235c3dae1dd70febab5a3add30801057882c042fe2eae8e374c7ffc2c1a0c0d12ca8fc342f6e8ca8f574e84a411cdaae98bff87c3c18fe177f631487cfba5d31fff06068767c17be176705f787f7c2beef1490aef673a62d72ad68f674c2d843ecd))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaeef692c2bc43d4a0b2d053185ffc3ffef7390ea9b11143d3249590ee982d542f661e4b04f582d8c118a1d650fe282d2410120a89236c8fc843b221f910f57877555a421e7d057787eb4164655c0e712c7a943ffef7390f918754da89196258f5287ffdee721f230ea9a0ee5a8921ea504d282cb42cc61fff7b9c8754d888acbc504daaef14554297c5059e85cf43e7a08bd0aeb829b42e7e17150650a45843b420a610f0d8346c12360b1b0afd8251c3bb608bb0fdd8775413aa36130501834443f2209110426825743eca0a2f051c91b6416722c1b0b5782524e54e68275df485dc419de1f432c0565f163d4a1fff7b9c87c8c3aa6c3d94d626ef16134ac445042b85c7c3d72daf8e5e2c5bc5888a17090ff38339d278b7c3f5f9c78f16180217ff4764b77143b02b5c5060b777162ffe8dc576e2c5bdc3c1ebcc50447637162ffe0c3f5ae2c7a943ffef7390f918754c2fdebaf1041fa4d142bbdd9c58f5282cb42cc617ff0fffbdce43aa6176d0b818220c15c616e30f718245c186e09ff6c628aa8414ee0ca15cec8233d1bd21dbf0b1f87a943ffef7390ea9b1114136ad9d97c44832fb358bc4450aef82d5dcf09cac58f5287ffdee721f230ea9b11151f32bf39045a8593c2aaef0e8de62c3004134a0b2d0fffbdce42e521f290454832a42d2e170f0f47824dc2c1a1eb948f482d843bedd8c5a2cfa6316aa3ef4f15df8b03143d4a1fff7b9c8754d888a87f173c28577b818bc4450baab9e14134a1eb90f52bdce5a68a0a1904c2966ac3d4a09a50fffbdce43e461d536222b0f64101a0c0d0eefac2143c520d39059c822bd46921dcee9a2f1115af3193458f5ab0f63c68b1ea50fff87f242cca096516d0876cc2f6608730b698774c3fa616f30bb5826ac3bd6c54552a2d547c3e2dc545fca2aefc43f6df945ffecba9141432ba4522cfbdce5888ad5855d78b9915a5d21eb531c0950a5ee721f23622289974c7920ca10f0d85c6c92b2091b0f8d8773c2bf608476ccc799163d4a1fff7b9c8754c19426f7cdd22f1114126ea1850f5b7a9163d4a1fff7b9c87c8c3aa6c4455a90b71141a6e093756b4826dd8dd2bdf165c477116688ac4457802b91143d4a1fff7b9c8754d888a87f10aef791162c9ead696222c7a94165a17ff0fff877943eda1567052b87bdc13de165f0eaf82d7c3ebe0adf0b6fbfe143f92a808ffc2c26943d720b9f0f5287ffdee721f230ea9875842d6e160d4254b1763cf0b0af10f528298c3ffed5850bc287e14108a0c6705cb823dc3dde091f064f857c5470a1fc9357868e17070a0b610fc760e163d4a09a50f5c826d5aad23c71136883284adb25e09059c87b3bab0b0d2d0eb0ae6143b5a1de70b6b8aa85e009b98584d2b26142dce1f570607b8613930b09a50696a8614175a0a170bebb86163d72f7f8d0c2c20043d4a1fff7b9ca4a15ed0ad285044085c5c3f92158560827da1610021ea50fffbdce43e4617010b9388c343f921ea504d287ffdee721d530f5c826d5aad2e5d96b7474a165542f7f8c942c20043d4a09a5069687ffdee721f23069482ca4114e08970656826b43c6e2b950fe4856143d7209b55eecb2215fbb20ca1136892bcd3d42a929068c72217eff2d3d9045aaf763610b09a57b9cb44142ece1ddf6974aebc43d6a6f0129f498fa43c524f2731c0950a412ba1ea50fffbdce43e461d5331e48f9744cba0ca104308786c2e36089b048d87c6c1936087b0afd8211c3eb61efb0f5da2265cee21dcf0fd7925641a8a16a90ee985c642f6617f305058792c13d616f30f79981042da609d30fe287c2c2d165fc94070b48e43ea258270bb774416136a2aa16afcb55a411cdc105840082bc4134a17ff0b288794412a20bf105938325c2f2e0a57046b87b5c3bae1fd76a0287a5c3d72f40504ab87a943ffef7390ea9bd32416e20ab30f59856cc2da61dd30fe985aac2dd60cab05759a0259ad208b51ac1b55a43aadf4058fffa1015ee71d40584d287ffdee7216b95c02a10162c1af4c904ab6e0163d4a1fff7b9c8754d43d2ad691ac18755be00b1ea506968298c3ffef7390ea9bdfe42b5a163d0f1e824f41a7a1d63058fb95a56ad20b3efbfcc20041a5ad5f905f285f943fca15ef062f8237c3d4a1fff65fc87f243ac20ab6e5fcc7a943ffef7390f918754dfbf21755055ab6b655bb22594fefcc7a943ffef7390f918754c2f3e1d611368b1ba46b063750eafcc2bc43d4a0a630fffbdce43aa6daf904c6856343c3e167f637caebe42c1a1585051687cac195616d30ee985aac13e608eb065087a943ffef7390ea9826d478e226d105b095b64129e1fcf059c9bdf38df31ea50fff87f2575f31d610edb76be63d4a1fff587c85a7d6ad208bf697c87f2539f1d2f98f5287ffdee721d536fd48d60dc3d21f4f767ca73e63ac20c76f67cc7a943ffef7390ea9858347cb6176b047582bac2da61dd30fe982b4c3b660cab0ad98f5a43d4a1fff7b9c8754c6535b0f9fcbc85c54156ac0f97f10b55a381f316f10f528598c3ffef7390f918754c130af5796ab4831142c8a1e450eb0832dc9c568de969848287c175e090d136887a94165af73906508f1c43c360a9b048d85a6c127609bb0bbd8261d59d2155504e782e54167208ed05a1899fbeaf31ea50fff87f252242d568f2bcc7a943ffef7390ea9bc143f2f309b54fdcafee5a2f21ea50fffbdce43aa684a905b08793ba2f31ea57b9c82864130a1d610f5282cb43ffef7390ea9a81e4136e081f6984a37a55ec2086f049f8328478e226d1053082434bac21e1b068d85c6cadb2346d2aa88c40412360b1b0f8d82f3c6b021e030b01a61c43b361f9b04dd8311c3bb61fbb05838249c3eb60caf3399855f4e54e49590fb88774c3ea217b30585832ac13d66a4b25648fa0570e2abc10b7c82c749701a0798f5287ffdee721d5342546fee7ee721f236ddc67ee63d4a1fff7b9c87c8c3f92096516d0876cc2f6616d30ee985bcc2ed609ab4ddcb6ee63ac2c6e8cddcc7a943ffef7390ea9bc1443d4a1fff7b9c87c8c3aa6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xf73945f285835efca98c50fdbb1f93efcb17ff41dc829fbafcb1fff7b9ca2f942c1aa544e3f2c7ffdee728be50b06b631574899be5fb9c87c8d17cad12915ca62f962ffe9de5049482a9c152e08f7067b8283c1a1e1f0f0547a79942bed9de58bffa17943ace165704fb87bbc2bde0a5f0aaf85d7c19be9e650ecf617962ffe91e505c28599c3f2e0af70b0fb27961a3e1f1f054fb1115cf0a0beec8f2c7a942ffef739557287bfc102e1dd7063f85dfdeeca08777b72826147889f6e58f5285ffd12ca096516d0876cc2f6616d30ee985bcc2ed609ab72bc8f11355cb83b96172828f42fce09d7058782c7c11fe9e650fef70b9799ca09030f0b820dc2d1e169f067fa7994147dcce5e2728279c19ae160f0f0f85efc3cfe9e6505ef71397eecaef655472832dc14ee1f170fdbae91351cbff65053385e5c10ae16f70b8f87a7c134a1eb96222bdfe42fddff65d3b28585c3faee3456c627bd962de21709048ba9d943e4df7658f5287ffdee721fc90ac2a25934ecb0c010f52826943ffef7390f918754d6aca166504c2b7ea586ca1d81047082c9c134e16b955ec70d97888a459f76b28349c17ced5d904737b597888ad8c50b2887b5da80a1e96dab2e25958aca0ca70b538325dc689c565a28fb65942ca20d2771a27659752cae34505f3b799352cb1ed74f328255b12cb17ff6082bb99411c20d2706538299c3dce0be7040b8585dbccb17674f32f1115ab09ee658bffb6715ccca16a70b7b8783c111ed8c543d2799962ffe9a65061f82d843ac217ff5bd2821db34cb166341dca89942bc61fe76c628aa843f6eb7a5050cb5e9344cbc465050cab195b8cabc65dde285fbbb8cbd8c55bd287c5d7489ac658b78b11142e121f6749e287a943ffef7390ea9bde9388cb16f10f52826943ffef7390ea9b11153f4a16b9683285c251f4a1f66e832f111580ca0857587c85fbb80cbc4456c62b5e943e2eb9850f5b67e97888a164f04d38213d67498fa5df9cbde9709520ce6dbd2eee95c789d7a5e3d2a81e4107ecac50aef71e9616c2bba4c3d2c5ffc2d4eedc4ddd2c5ffd888ad3a50ba78553c134e084f05a7ace96132ed584e9d2c7a942ffe1fff7b9c8754da6128de94b128305c17ae089f053f87dfc3cde15bf0486b38943e7e17150f52826942ffe1fff7b9c8754dfbd28aa50f1c85b941172162f065087a943ffef7390ea99ca9c2ee21f710f1887d442cc6c4450ed08298478e21e1b068d85c6c12360b1b0f8d857ec140e0c470b6d87bec178e44a705f18324dda498aa58f52826942ffec4452eb0832843b420a611e38abd843c360d1b0b8d82a6c12360b1b0f8d85a6c3f360cdb049d857ec140e0c470b6d82c1c2c761efb04c3b029416720d390b1787abc2d8a0d110528876445eee46d8e052c5bc43d4a09a505968598c2ffe1fff7b9c8754d888a72a70bb887dc43c621f51225382f8c1926ed250b1785b141a222667052891b643b2209c90b4c87abca65e2aa704ae85954143a68270ffa823b41a46) (ReplayFast.packedGroup 3 0x2ffef7e57c8a82e142cce1f97057bb2793f22b17ff7b9c87c8d17ca9be5448aadd84ad4d8915f30ab8454164e1d670f0baa853c22bf7390f91a2f951c2ade157c74a4853bc2b1fff7b9ca2f942c1a9349063b63857ee721f2345f296a9c3ac20956f30af1115efca0a3d0bf38275c161e0b1f047fb9e143fbdaa15c90a87d9c3ffef73945f28583494e19215fbf2af05414ce16f70f0f87a7d78c9bc15e222bdf95682a0d27065382f9c2c2ee7850bb36d057efcaf8150b4b8583c2e1e1e8f71a2b1f93f02b1fff7b9ca2f942c1af7e56bf2b40543cfe0a7771a2a6313a02bf7e5500ab8d157fc9a015e222bdf942f7ee78505ef6ff963ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 24 (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106)) (b8 : f 8 = false) (b36 : f 36 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b68 : f 68 = true) (b72 : f 72 = true) (b92 : f 92 = false) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 72, 79, 84, 137, 145, 184, 206, 213] := by
    by_contra hno
    have : (pos 8 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 72 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 137 ||| 2 ^ 145 ||| 2 ^ 184 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h72, h79, h84, h137, h145, h184, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b39 b42 b68 b72 b92 b103 b106
