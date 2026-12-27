import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (leaf 110511187435657) (.fork (leaf 118480929112868742923075716) (leaf 118482109776547054372307076))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))))) (.fork (.fork (.fork (leaf 9346855575561) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)))) (.fork (.fork (leaf 97316511015053) (.fork (leaf 97316511015049) (leaf 114908697059465))) (.fork (leaf 97316510998665) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256)))))) (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (leaf 30238650327047) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))))) (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 84122774184073) (.fork (leaf 101715094462613) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 101715094462601) (.fork (leaf 119309428007063) (leaf 101715094446217))) (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 3959676955)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236557))) (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 103914386186381)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 123708011454623)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894275589) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413499013) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291364786691915910))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229))) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 61027123585067))) (.fork (leaf 61026049810447) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64324987412517))) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 65425170161715) (.fork (leaf 34638307581975) (leaf 65425170161687))))) (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 127008023044231))) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 57730333810761))))) (.fork (.fork (.fork (leaf 48933703852041) (.fork (leaf 57729796874249) (leaf 99135754527527676485877828))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688581)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 59928551710733) (leaf 51132727140421))) (.fork (leaf 59929625501773) (.fork (leaf 59929625468997) (leaf 51132458639373))))) (.fork (.fork (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 130305886822541))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177109791426989342860))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 61028197556239)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405666967751) (leaf 114912858267791))))) (.fork (.fork (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 131406606491851))) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434573)))))) (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843434513)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 101553310987325458780586000) (.fork (leaf 123709085573325) (leaf 114912858316945))) (.fork (leaf 123709085573321) (.fork (leaf 123709085573265) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981)))) (.fork (.fork (leaf 51133264076821) (.fork (leaf 48933972254741) (leaf 64327403610133))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 134704470319253) (.fork (leaf 119311307415701) (leaf 134704470204565)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 122609976631495) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 122609976631447) (.fork (leaf 118211661586583) (leaf 135804116164759))) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080))) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003676356763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983244) (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660))) (.fork (leaf 1826911) (.fork (leaf 69825364353055) (leaf 105785658228184424664186958))))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599))) (.fork (leaf 140202699514015) (.fork (leaf 123710025179297) (leaf 141302345441489)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 66528037642313)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835899593)))) (.fork (.fork (leaf 147498100659037338362216616) (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338227769512))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (leaf 70926084202605) (.fork (leaf 70926084186193) (leaf 70926084153425))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 69826975162423))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 2039929)) (.fork (leaf 66528440393785) (.fork (leaf 66528440295481) (leaf 66528306077753)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8523833459))) (.fork (leaf 8523833451) (.fork (leaf 8255332459) (leaf 8255332443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 16846315755) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4243717) (.fork (leaf 4227337) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4358443) (leaf 4227373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4358445)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4243763))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342091))))) (.fork (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4342097))) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4227413)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4227417)) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4342105)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))))) (.fork (.fork (.fork (.fork (leaf 4292975) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 4440453) (leaf 4473221))) (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4571529) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4473255)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (.fork (leaf 4506033) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509)))))) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4424137) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 4587977) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4407791)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4555261)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10201686040)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 286731) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1532043))) (.fork (leaf 1597451) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13691347020) (.fork (leaf 14228217940) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))))) (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1532051)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))))) (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 10201030680) (leaf 12550602776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11544059948))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13691543628)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 116559507521576)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 12550766636) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 16308863020))) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 12550783022)))))) (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 109963242962996))) (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 109963377180726) (leaf 112162400469046)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 1925179) (.fork (leaf 1925307) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539))))) (.fork (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 876611) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 116561655005256)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116561923440716))))) (.fork (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))))) (.fork (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 15033172059) (leaf 15034179680)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))))) (.fork (.fork (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1e201d960f3a2fdd23ffc1e8e879e2e6f82db879fc1d041e940f46078901d981ffe0f476fd781d080f4c11d8be5f08cf04c581d081e76079e03d317cbd09e809ea04f5829d814e40f3e07a597e701e7edc496eb097e45db8d5a28bf288f4e42a2014f80a800a332fc3c728ab4503d390cfd65020f3c5f4e428882a18150e0544029f015001e24076603a117df81e942c8d6fc037ce109ec3aee0f4c11d8be5708cf07a30b2351e940f3b079f17dcd0acc07a62f97227aada543cfdad140f4e43d317cb913d409eb03cd23cd9688cdf4f2fb1a1be10dc40e4e177c05d48200a24f9beae88db02300118811ae195e4413212a11c9e883744c50401449f2bbe08a9a889e022802099b47e12a25df0460ebe7689ea04f583c481e940f4607ff83d1d0ecc07422f9eb5a281e9c867e079d847610f4d6b121e7e87a6b6ab0f1207a517ccd1ffe0e96077383f9d1fdd7cbe0f4c07661646a1d0af9643d180f100f4b03a081e901e765ebe42b303b2cbe32079e2b4511ca01e7c0f4e6f8ea2c7833c16d6e0f440efa42de160e6dadc12440f3c07a22f5e35a28181618af4304036391b1e86c846c92364d19fe0681068301a101a16069006a7835681b540d53069581b701a9c0d0a093605f0424960f3e07a721e880cfc5ec12f62a16c0159e05b22f77a233ca8097392196cd49e2f6034ff50a7c0a2f05190bbe00f388f376946284c41b940e56073517b5814f4dc0e4529019a01e6c8ccf69bba172858f41cf2093c865a465b21e8814cc0a3f029001291198c8912033801249199e89fa031e02859191432ba0f44375d2d770ca5af604144416de5958b6b70ecb03cf5d5f8200a24f91ffe07a203a117894bce284120473823ac08ec08ee04a5812981cfc0eca077523bbc0ef40817020703a9dbd0c076e6ea595a28164e567e2cb603b3d1dee867e2f4383b1d130c086b2e109497daa7c05b003b8a2e4ca9e68e4e4727a1b881b8e0e4a039e0391c23ba4e191b9c8b4b8519dd4282b3175341dbe8b2f2f3997125bce8dd564248821e91bac86ec437101ba01c94072a07190c621b8c5547c77bc2dd8baca3bde0f100f4a1646a3d181d965e2703a0978d50acc568a07a7219f80f4c5e62479ddaec83d1179391d668b270c62163509ca40f5f43d421f2913dc0b2a2e7203bfd1466098a19dfa1c511b9e0e5377b10eab43d102c9c318858d42f23178f48e5178f20f440f526ab281ec513dc5ce403c0228cc1315652aa2057392a7e654932c6cb78d80efc89ee1df707a2b0c10bab465b37469ba328bce0318018c40ccc07616ea683f5d165e5d482eb28ffe82d817596ea34233c0f445dd94679019e819ec0a6b029c014e80a7817c14e4b836d91b6e86dc46dd236ed19fe0681068301a101a160d0f03480353c0d7006c403688344c1aa606820364035b81a5c07662efc21e208c6685b01646a3d390e820ecb079d83d1ad65cb2350f105deb474501d180e940e9a074f01d4529380e8e45bb17496e24c2eadbbca8bcb03bb03f29b8e63feebbbe5de16e8ca2dd87a7571c50fbd746a1dac076c077303bc81db68b33bab7076607a303b2cbaca0f4a2eb303b2c1e240f3b1646a262c1e7c07a603a081e78badc07882e8837380bad48f4e433f176ccb9aec63148da8de5c2f840dca06f381c900e4c5db42ed30ef6d1df48a86b3db0491b72b578842c9176198c62918308da8de5c2f840dca194c8379c0e4807260200a24f90ba891741bd4839391c9e86e206e381c101cbe0736037e01c701cbc5d894543014f80a800a322bfd10ae4b2a804dc05c9953908192883622560471ac6aa29f80a83656a207ab6a206e50ca641bae0e56073501e090b640fcf4883a84c41c9c8b932eb401b88b1aab283471981c781cbe09ef046d0ff0d94f41598bad48f3245bb5c2aae8d216c2ea342a180a81700e165cb2360f3c568a07a501d9aeafc2ddc087971261e8c07a403c417565646c2db8a74171260e8207a62e890f3f83a101d980f4c0f4a03cf0b2351e7c5c0a45bb8efa857302c9ae62c1e881e2411d7ba33067e05bb5c48ae9321598ba580766ba81098a02de454c8200212791ffe07a22e97211d011d40ed6077301dd10eec0ef22a1335588b9bc56732683226287634b2350f4d744208008fff0407039f81d2e8e9eba070741ba4953a01cf70ecb0789174650f4c0f4a03b303cf81ffe0f4e6e5d8f47879f5c0a87ff83f1d0fa80fca07e301db80fcd74121e7c0b6eb8135d0303ea03f281f240fc603c803a38ba0884f6075b2262cb9c1341ab9c17026ad1455622e7c17384a0000eaa073d940041d76498008ec5ce583d1013d8164e07412b3d03c48b9d28f8f07d981f70aaca5ce02e721341913141e021e940f3b07a30c88cb9c1738e092373629a0c8a87b6b954270fa90f3f6b4545558200212790f44047404751608a1184261acfc43cec1e9c867e2e6321244a93c5ccf29f9d9ed8543015001d56d3fd577c040f51b940dd72e01a537a9f9db9583d117214767a07662e5b23d280e845cba47f703f1916ed702ab96e5c4d03d35c0882d85c6f83d1172b41d1e0fca03f303f181f9cdc0a6e34d5f787a737224b9285ca547f503fb80f088b77b8155ca342d85c68ae269726d1e16dc5243d1010c008784c091d7f07a22e04371251e1c8430021e130243b0c24f90f44094f074d81d401cfe8b772e23a10c008784c090e7d5c6903a101e981e95702a19e40cf6029d014f01e9c876603d1171cc1d1e5c7142d8016f02fa88b732927954dd13160b2e84190b7603a117134b89f6cb60f445c686a94971798c6645554515dc5583d1171801e9cd68a2afbb394d16ee45d675ff07a21b4f17d483d1154a4b8ae8b7205bb01d71b8a61d8a0f44369e1d6d07a227319f8c8515ce6387a517029b8921f9a1fd40feeb8150fff07cda3e780fa370a20f4d711e9cc54972b8440f3a07a581e901ffe5c34453b970ed1d140e8b076b970a07cdcb2350ecc078803a081e781d960742b65b0fff2e16a27a81e8e8742079d81d9ad95c1d080e822c8d43b3170951dac0f1b07c75c0a83c401e781d97701a0b2cb2360f440a6b029c014e82f829c9706db236dd0db88dbb467f81a041a0c0d0b068781a401a26068206975acc832d21e88198c8c73420f0f46079d96cb45a5c5bf3424896fd079fc1005127c85d46bcca39391c9e88d70463011840dc40dc72064a1be00df8083727c15b8eb6ab37982df683cfdb7dcd4a01df555210f415b95432883cfd1df4dbc14288828b80a30079c479bb6f801d56bb71aecb049e432d21e88164c5b9d18f494dfd425c8d8e46c7a1b211b268cff0340834181a160d1606ad01b780d380d53069581b701a14174a273d0db0120660a7a4663228fe90ad6e85164c5bbd4218579a83d10460cb73c8c0b1097236390d908d93467f834181a160d160695834282e9436c0691c95e1c1e6cdb942bad240350e6c86e206f5038b81276d17612750eab5db8934b9b71d4e8ea3441e88733839a0052905d28b0f8db582bc3d46ea3945b5c83d112afd185e08932c491460e91bc1e881e7607a407a583d18b65a5b640755a2618b6ee5b814593149b6da6c1e880f408b2f2a90b6d710ca20a2b2a76b6bddb5e16bbe0a220a8702a216d9c0f408b2f2a90a40f52f840dca2d7b81bd01c5e0721039316ab07a741e88164c526db19308cf04c582cccb6bc8a8602a24712adae34e82dad43d390cfd685614565764a7450a3e053d35d728b956d2d0a220a72051583cf81e960f46079d83d390cfd689e1e7c0f4b079d96c8c0f480f462d9596cb4b66a897e054582a1c13160eab6d9d03d390b2d680e0ca2574a2b9ba1e81163d543ab658898626f4a1944ae94573743d022c7aa90c33dad76466dad94413d009ec549e0755a3cd9648221270806a537ad8f2262c166636de47a3118383d101e9023b00eab47a302618b60e8a8b0543841bd0df086e2071716c210ca20cf62ba501e81165e551f4605953fdb8d5659c7a756bdc1e9c867e02cb16c0115cc31e8b10f07a0481ea5f081b943188037a038bc0e420726b55707a2067b15d280f408b2f081eb53811b9565461516ed0e0f440a26ad1307a20679019e814d60538029d014f02f829c9706db236dd0db88dba46dda33fc0d020d0603420342c1a1e069006a781ae00d8806d106898354c0d0406c806b7034b8b5963d3ab4456b2a1e956b2624236aa60f4c5a2d2d1e21244b5036b0a131619d8b2955abc44678262c64820f3f479f5391ad4d96a741d5692112d54a40f51b9406f4071781c840e4c0e56079fa3cf876d0d52158c40dc2c166d4e6e0800849e43d115524a49e526b046b211a9a6a0d971049f8255ab3ac2c780b2d6a0a150e106f46f9a37d91b940dcf072b039c81e7c07a22d0aa2c78b504d95b249eaaf9d165e595703ce2319819140f374755a1e81abc330260f454ffa0acc124b2d1f169e9119e0b272875d9f8aa4f13419b46e8a86051781e711e7c0eab69feb6995163c0592129bb4a31426211b503d02372883d017c203925a49977c14a31426211b506e50375c0e480e562d2b03cd94a6eda5820f407a085730231ebccc12791ffe07a204e7969240f40d9682c6ba15c40c4c10a04881adb7e9becf67d0ba88e4e4727a1b881b8e06f8037e01c701cbd0c62172c45fa0f4405b277af5a2e5bcc11ca0b294da35079f0bbe2cf941e88164e10b408eb8cd5911acb792957f4728b42f0c4f0c5783cf86e9cda2623940165ad0ad688864820eab44c5d3918200212790f44552029278484411ac846a69a82255820d4dc665a5c0f3e2cf9a233c0e845a0303a083ce80f105a092d059657079fc1598afd43bea092209862cfca3b2c0f48079eb3f1097e04c503ce80f10074103cf03b2c0f480efa6cfc1659c79fc1e880acc0b272b3d021aeca5c1d081e7407412ccca1244a93c5972453f01504336c9e17190103aad3c50878803cf03b2c0f4846346cee81e810b2566e20f4411b529462460c1b940e6a2ce101e85a7fa4c564605862bd1b1c86c846c9a33fc1a0c0d0b0348034ac1a14126c0925959b4ace00f3769b8879c82ea239391c9e86e206e381be00e3c0e5f037e0397a1ce41e81b350d28c46e5039a877b08b9329fd239390dc40e5f039e0ff0c6540d5330463463083d101e85a7fa4c564304062bd1b1c86c8467f834180d7006d1035b01b702f8365e6b2d4597242a08785c1d568742077d365f879e88dca0200a1b900dec3299049da24e9b30611b5023822168104c91749cc10401517d820ec9cb8cc3a08ad42862318a460c1b9406f6763507a2061782a680c548c3f0a40a15c5b66c1d0aca541001093c87a2083601161bbf41e881ddd4fda1314098b0ea90c3fb1af059623c3241bd76868df646e50373c1cac0e6a07390c621941d654877d4395aca6c27bc09f11696163d4fce1464493d6c3aabe78200a20dc243428cdb61c375c1c5e0721039357aaa49eac6195f3c1e8a9bc41e200f3c58d944f5027ac09ec0a76053903cf81e74593908ec23cd90f3487a0422902cca2a742b98b26a11d84789587382b3016480f4811d843a083c481e6c8ecb03cd364a41df4b6a3ad1704912c8ab4fcc175687a2081ea37280e480e56073516458a7fa4d066b3c8302c1e6e8cb24659a301ccaad642065b44761165c103d46e501c580e4207240735032d91e240f3643cd36405b02c326e69f58d1154262043029f88ccf85d5a2cd8a7fa58f9668322ac918160beb196707a20597040f51b9407240393039a81e240f3643cd3636c9a0cd6790605862bd1e6e8cb24659a36390c7c0a47063f031e819fe183c10e121e850d20079c42185670865b35a0e9fec3ce81e7d6356175487a28e450f12b19707a22aa3a5d290d288d2b4697233fc1a0c0d0b9aff58722c478f3f85d5219690f440986292794960aa52d2892c55961f124228cfe434021a0919fe06810683035680d7006d1036f035181a560d3b035b01b70b10404da08501620ea0542ea90f440d16468ba34691a368cff034081a101a160694069d035ac1b6c0d7206df035780da804da2c4104280a814862a45f901858fa941e88185e0893a84b30430717839581cd4493d55f3ac6200b2d5f021e6ccde842cb02afa9c542fcac2142ea90f440bd302f5073749ac429ea0f4408d64235241b0111e0892022c10b785d5b1e1465b4dad079fc1598aff2584803d201d041d96586242181619c9a0cd861a7fb18af46c9a342c1a1410b49c93585b4248d85fa9ecd171a9f995f04a2948c0b8be707a229fe93419181618af43d0a3be91b1c86c8467f834180d200d2b0936159c00f38d3f303270dc6c81ec2cdcaf88582303d201d04b0823bea3df2c972b0700ecb03d114fcc56fc0eab44c3159ea9bc54f7ea02c10010f4408660435021ac1d96040a467f21a091a148cff06830342c0da206dc06c9862bc2180330c25f9938603d056086be1d59cc75341d04165c103d46e501b901bae0724072b039a8b02a4d064605b26e909881751acdc8e4e4727a39490dc40dc7037301be01c66071e072f81bf00e380e5e037895fe80ae445fd1fe182e4caf328b17446302b1c8c5918c285730c62163c0b2702c9040f51b9406e406eb81c981cac0e6a03a095fac9a0c8c0b651757e969ed2b89a9feb39356dda91b5193721005127c910745c9839391c9e86e206e381be00e080e33038f0397c0e0c071c072f15ed8af32857202150231c118c08265fe1918c10950883a058ba325c8a18b2d945a94e758248d674a9f98dc7481ed4fce9ed42ead65068c9a039b217a10dc40beb072702b690b542e9e0802893e60f402e4c09b857a00413220d80838579f4238b0cec80e410051816370b059b02e4c157c0b5b456d22158107421eaa742100608028bab441b820e8858c507a09ed5e5a0802c54d5f35ce7e83d102c980f3c4c095097236390d908d93467f834181a160d1606958342a47e53942683412790f4406060607884b91b1c8d8f43642364d19fe068106830342c1ab406b8036f01a701a8c0d3b035b01b701a1404da28f22299c0a6c462a4653946bd29028c4b045983369170e1292a6fe8c0b0755ac90457d08dca0372038bc1cad1d2e425c91c81ab50ecb0200a2eadae888a8e0549815280e8c0fb707dd948751f7e8cf62ba335d2864b05ece0f4404f605930261a936c1e88ae581e020f48572f07a581d041df4ce494467813d8130c5738458f15485db441e780f445731692c1493c1e9ca12eaa5307a04597d52183d1012441e975cae0f48569d03d303c481e7c56a4196a2302c0f105719458f040f523060dca2b4c23aad1c5e0e561b9a474c83cf15a610acc37340765847601d5687412b73a2548093c8f4e43d0233d8425c8d8e46c7a1b211b268cff0340834181a160d16034e0354c1a5606dc068505d280948b6c0691c81e691496065a465b2b338606c054642940296c0a60079c589e8333d6444066806632191a90943d391d9607a0467b0303c425c8d8e46c7a1b211b248d93467f81a041a0c06840685834381a2c069a06a7835680dbc0d3306a9834ac0db80d4e068505d286d80d23918f3138950f428dca037201bd8957a093b449d223bc121e04004200a12790cb4848e048d0b139104cd414041383cdd1336086f639395aa09cf4084a04238331909489cd30a190a3f053d227f99cf47f6ead3c0788175322c780e820ecba80d05966d8708cf03d301e781e2456976dc7121265a9040145d5a2a4c0a940a962b46b5a281f7e88c7059740bb83ea2c962395c3cf977cc159ab3641001093cd3f44495224481226cec6676605d442d2239390c785ef609ec4ff54c57b50046c9c13da806d18cd315e8d935924b75daaae08be82dd514782488adf5323b554e144c5609814305b06507051467770651067b018240f100baa432d23ffc0f44563443160316818b60cbe033001d381d3e0778077983cbc0fa00fbb03fb01ff0175e05da032e032ec1fe6d64603c322628ac9007606319a16c0aabf403a09ec0b27aab70a2b05b384e685ec4c1a306d7a36c90db4cd06467f834181a16098b067f01a301a4e07604593d39f83d2158bc1ffe0f4747a355f78248828ac16ce56142b11a13d8164e0986043581d0463a02128a6f90fff0753039ec0ebc8ebb075981d840e7c0ebf07539582cac2685b624c0152526834233e9bf41279ac0e89860260825fc0eb88eb22a6804a4827b14df8755c24a911ec6742abf8482c21119554cabfc075c473d9534024975356164e0741962b074403b5125151d648b27949b0f3f5bcc03cecabbc84f607a501e981e7c55e303b301d041e2407422683216c41df487a14755b557ca183389e0b6055621d57040064f60cfec20543be90e8407662ad581e980e820f3e2ae7157410b6055d2478953ad87891451eadd43d280b71341a164e059202dc157191e5c0eaa43c8b436274fd56e9ab7a8ebf47eb33fc10a880a8a2ad98af36a9e53419ab664d239c9b55b52683350410b62555f0eb90fdf42d8d001aad6a3afd653286e1437102e4ea72c460c65323aae163c07412ad123bc81f3e55a405970761a80682ca87ebd55ecaae085440806a2e7c0e6c8e6e4739334190dc40dc706e7816c41c8c0e4b06fb1562cab1a55826abf21e3a8a241d90a8161dc208028bab454981528152e05e107d722d299fbb51e2aafcd1446ab502cb875543c98aabe53ad0eb90bab45e5817980eec07ce2ab8940050b6005b128a38fdfa806d28baab5a1e380f8c556042d8499e87895569a8069808aab221db0aaca0b2e0eb5500d3125556042d855618467c6038597554ea8a3d41d8806b348d655c39be084c124aaa9a065446d7a36c93d868cff0683010d2881c1001093c84740475124d4753416e2621c16c016ce2f5968a38786a61c33114908d2cd82168534d46c721b2119fe0d06068b034adbc64261810d74a36165655325d8703779209510421d6c875c43aa216ca06ac2e6d967c100508e488e66a93a11840df088264371020eddc2c2c98130d496a0802893e423922399118c04612f010f3baa3d0c4fa4d70cf6a9e95516467902a2c0cfc4de76a7a23d181816dcd2aa288a87aa1d550447a30dcd10ca20cf60605d4f49da1b54091b940651067b153d10dc80e2f072b0302db7ac3d1894263d3a76868dca1b9a8f4e85b3084b91b1c8d93467f8342c0d200d0a0908824ad11ed21721e8d53c60ba28a8b0ba1079e03c401e881e740f3e2a73a144414560f3b078953aa87a583ceea70439382e8c10050854085704efce84aa6c213d009ec07662a4f03c4823b0d3a0a9870f122a5b81d9aa60c1001093cc0ad0495aeea849542ea90d288d2b467f834180da20daf0364032ad0cac8c6b0fc9918945df513e4201af67ea928103d5b9a237281c5e07210393039586e100b36a8d9074103d201d98a95e549f45531525063d3523ea950549408c1951a01df489862a3ed497aa4a1341923065468076322d980ee08aa6a91f098a6ddd549d44c58eaba6832460ca8d036de03aa22d983ae41e85154c548f4545841bd0df086e2072732948200a40f523060dca06f381bd01c5e0721039201c981cac370b6a3382e4ca87288560413220daa2542d98a8f4c22324230b662111ccef867d840350e6c86e206f5039180e60093b42d22120864343be9131551aa17568abe7649118307890c69a9d141005106e082642b0021580854544b45530dc2d127c8bab465b22e4c2de6d0d80a5a248d86f52213102f8016010b1c895f067582429a8648ccf453dc5a785c9d43385d5a32d9461c91080a92284c416a605d45b94a17c41c9c8cdb02f421b88199e85fe2a161f8a85d5b50cd6e169524455f017c4a5a42cda05cc24f90ba48e4e437101be01bfd258a196c8a5e0298833b8a73a5bce8c661d6a8c663a9a14de174a434a21a5919fe0684069f81a7908ac18249a0caf5617ac8bd4c0b62541043b8140369ef41005127c8480047f13d183049341916ce05b1274f875ca8a38ec685d522ef90c14b6cb1b1d11d8079fa3aad0f48079ea1d10d0b0685042d28a8d4fec75b41e850b643bea93e14f7619648cb3464d0325db9cc13d8a01acd86a7d0364ea7cc8b2e23b132500293141102264aeef509905d2a288a17286d821cf21a1632488143074103cf01e901e960f3f479d143ad119ebbe216543f3e1db607e203e44c39a836d3d785939451c08028bab465b2312879e8918306e501bd80e420726072b0396c1cd40b36228614ecc4732b25402ea239391c9e86e206e381cd80df8073a1941a333d5dde0c1a48992326817fe4e755788a125a568c1005172c091a22a7a2d6d106f18b6164e514702d887a1877d22628a74a874203b336ee83a101d98230533c29bc3341a08553a121316c65209ec098692a30401442b04908200a24f96e300abe1d4cadb296792864e0215012e82484460c79e8b6de06e5038bc1cac318876670401433f0f3d16d948dca0465838bc1cac082658c4020e856d537ae6834182673b42a6c822c33d80c12499d20924ce887a5d37085d5a1728192e06784311041846575243e94641001093c98c429a7229ac0a70053a0be0b49ac66ac9c9706db236dd0db88dbb446b233fc0d020d0606858343c0d200d130364034b8315e4c3829a8224fc12ac08be421331ea820034af824f54a2a9a451dd06f5cb7a802352de4846b41e811e7c0f122979a16c0a4be8c0b0304862bd1b1c86c846c9a33fc1a0c0d0b068b01a408ff28d2b0685011a911acc9c10288828981116378a07a5032d91e760f3647a303d391e6e879c655f81e6914b6067e052394c240a8c8b9e0837a1be11be48df346fb21b881b8e0dca06e7838dc1cce0e73073d039581ce452f90657a31e8199e8c470cf107114389238990dc40dc706e501c100e540736038301c700e740e6a297c832bd18f48b1217568cb6464d819300bd0c0cd199f52ba428882a1c0a88054007a503cec196cd2b94328828c81e6c8f46079ba17511c9c8e4f43710371c0e6c073c039d14b28a5a498af4304036396ebad2c2467f816c81b5452c018e70cb6670c8333d19be91b6061381e698ee8315e196c8c662961062bc949c85b203d0b386592ec32d96ef08668270c8ccf82522226d12d6082e63d552b608ef83d3916cf497e196c867e07a503cd91e760f46292e237280e480e6a294f9497d0b6407a145c9817411c9c86e2037c037f80e6c073c0837cdf98605862bd19668cb246c72364d19fe0d0b034803428a52685b28f8747f964e0828981e6e879c431f185d82d9525f9da1903d85950fd6a921cd65a92014a0924228cfe467f834580da346ae1754d24006178224c8ee8062a446b22fbc1a2c8d1745df233fc0d020bd728bca34e81ad60db606b90628939ba26daa4b0212ea4b50a6b029c014e82f829c97036e236ed1a0c0d0b0341034b82422de3263a0499d24e0c92183940ed0c2ea4cc30242326461b1c86c846c9a33fc1a0c0d0b068b034ac1a15491214d60538029d05f05392e06dc46dda34181a160682069704845b60462bd1b269046a2a30d3f4350233fc0d020cfe068b84845baa430bc1126522d290fa33fc1b1c0db6109706270a420d19028d3d1728200214d8a43e8cff067f034e81b1c0db6109711ff16272b02f442392cb04db43458a3df484208028bab4549815281f6607dc07d5b31103ea412910c8c322224f6072902864100111a688d644238deb51056041628fe233fc1a7e06b8036892fd16d9e862a44db22c1c1a7c857146858d6f869d035ac136c4bf4435021a850d020d0b0369035cc0c54b6cf458385718200234581a7e06d10e72a234d0c54845802750deb510572fd2093c865a68ec146ed0ae20a56052b81291198c8892030b02e1c57b41001116c0c3f0469a11a91124088f1bd6a2128109651c1467f835680da2062a45750185857a6b6dd46bba29981a1606a463b1049e434a034e80d4404a4426d4aac82002127914f4d1af4459822d808b004a442b881029095c0416578104004469a40a9111f2fd6185e089303152dee8469c12790cb48a66052b0295c09488cc64224030b8a33008d344e902758138e962e0c550d17468da1a041a1606a0036a0c67913a618aa093c865a429101484198c84a4461f022cc11a684de02700837d28f418aa0d288d2b4697233fc1a0c0d0b036881b201b76212e6f5d0baa45e982f5c2724100515be8ade42102b88a59e0a7a83d203d2c127c8cb668069454d16fe05c107e921005165405d147272393d0e5086e206e3837280dc2071e038e01bd81274893b68ab0209910768af60802885a042f058ca691943ad5c4c36390d908cff0683034581a56174a9fff2cce17618b285941c2cdc0e820f3b07a51439c9a44511d6897a302c0c120608060711ca0a1fe0baa43ff03fe81dec0f32280702ef90ec48d93482310b4a891144a50f48078826833403a878d39910dec8dca081ea3d2c0f10500ea2050a331900a1e201e960b2ea2050baa432d23ffc0f1050f74328828cc64028b2e288013419a2048cbe065f819800ef00baf02ed019701976076045b5a1b051b0c8cff0683033fa714c1e901e7543ae18164e6446f5237bd0dc40dcf039501cd81cd6c9ea0f48500e08ef934191e7450f047a5cff3a73221bd91b94103d47a583b2c0f440eab6806b2238218141b4a1908cf202a101510201a8e6f46e501b90653211df2864879e8a1ac8b93059510e983c401e901754865a43d0342d9197e066003bc02ebc0cb80760685c87fe824150b3a8608477ca17acfe92855b42600a2341c26532d03e437221728f6bc1e200f4807a047a5d0b697b1236bda11b2ae61e740ecb03d150ac8200a1bd809388856048f14041083840329ca43aae9ff84fe908ef9422c0ba48e4e4727a1ca10dc40dc706e501b841c8e0e5e037b14260a1321e7aa0e10b2a96170baa432d22eec183c0c1f0330819881dd60ebe47ad2df30629c33fc0d285d2a172c05ca2841237280dec07242841a120a839541ac200c24f9196c8df306fd01ca01cde0e76081ea12a1199e9f232744a2be819be864108ef879e80f480f4b03c413f9e683419f81467419e093885a8042b08c3a80841005127c8bab465b340c8a07c233446e501b900e480e6a193722e4ca08a0ccf431e0174922648e4e4727a17c80dc40dc719daa1be01bfc073a047f8120458062eef42543404114f6c7866d821cda1756863c0899219610be40b4f0b490cb6594ca1b850dc8918343710372811bc0df706f9839bc9d12333e196c8cc7064b81728a058aeda65331ed70200a24f91756872607350c9b98a18ab9b432c217f817fe05a205afa17491234085607272393da02086e206e3820d80df01f8a437e012a114f612ca0802bbc810f711df9d3f4e524c57a36390d908d93467f834181a160d16069583428216923f28c063afe8c063ace08d4b120045937868599118c59fe40dca1ecfa1bd8150cc6e2988a10b4987105119fcf0b320f1ab29985d5a32d917960611061303afd16650a829eea31619fc90f4e479d033da79b53de10dc406e106ff01c100e6c0f3e9fb3093e424b023fc2d562d6e127ccfbc18bb214f89f9205d24727a1ca11b8e0dca037e13ce80950891a025f2232a72c41005127c8b960254223fc9e74893746fd212380b500dca041321c9118753de9150c053e02a0014601266049807a501e980802893e465b33e599f348b9602e5012a1199e88aa279d218681bf48dfb437f237280dcc0dcf038101c901c1c0e7704e72bf1c0838134a127ccee3087707a9025443d280802893e426e13e180ba48e4f46e381bf00e0c4f3a0254212f908540826441b115b849f232d9172c05ca02542333d11544f3a430d013991bf686e61c1d07a607a54f6a849f237dc1c9d3dae127c8dea46f5a1bd90dc40dc706e501be00df80728279d317d8200a24f99eb64f6302e922e589e8a12a2127c8e4f43942371c1b9406fc037b13cea73ec1005127c8837024b023fc09508b9602e9239391c9e86e206e381b841c94073a0413210b008540b5b679c843cd0b4446da9e748df7437e237e90dc40dc706e501b841bd60724279c049c847fcae18525ceb68247016a228b419691d568ecb07a721e881e241e340593939480b622f0a5d5681e810f42974a278c242d119fc8680662292cd851caa8d8467f81a041b5e0d9f195c12aed5810ca720802893e591182e4c4262118302ea2c5846f52103d5bcb85f0820d00e4e4727a39491ca68dca03710371c0dcc0dcf06eb8381c0e140e1e0392037f80e08073c06ed81bf00e380e5e039d038480e284ede18dc22a180a7c054027742232c08cc0826425421205818c24f98c48cee308771184c25441005127c88aa022a07a9c25453b109d9e8a7e0543027b8957e89b7256e91dd023f60c56461b816396f4c85641367093e6763214f80a800933024c11891097c4ae109514b0b275d8f378200a22b80854046a443da6271106c083a0613b725a75ab388c9d488546445501498879c10051754879a44db91dd018ae8c564617030ac186e374c05df213c509e48bee042b8296c4d9c24f921dc4e230254247dc25f432d9119e4633673e23d281e9c8efa4789016c4653287a14370a1b91230686e206e5023781bee0e4e06f9839bc3e42893e4f6b22e5809508a4e8957040145d5a32d91894085602163dcb841b043e95e0849c878903d2a7234196914d4052a1dc20cc685b3c62b85d5a32d91894072103930396c1cd40cb242f883069178c0bff05af22d7d166c85ca031e16c595e6b17685b348ed86e501c99d4cc1005127c847e041d918f8200a24f90dc206f863790401437201bd8104c8481126f174d42614c09598610b4858f044201e7e8b2702c913921150c25371d574e450755b389c77d42d9c0b640f4e4755aca316d440dca07350adf977b08a7e02a0827bc09f00e4e4727a39490f4087a143710371c0dcc31611bd48397c0df80e5e0378c39c869585d2a553c94dd150cdb8e127c8df3467b0cb6453d814c03eb2ae5f4667a22a8236c861a05a3b7258623b2d188c1840f51b94072407351380d4a6cb20802ea2c5846f520a7e02a0813e01ecc8e4e4727a39490dc40dc703734def865b23ab90eb8a13102ea22e4c1c9c86e206ff01cf08a2246304667a297c08cc063c025f244c90cb08b536e5d0e5f037e039780de30e5e0acc4de107a72165a6f3419f87a7440f563d00dca07178395a38ec19449bb084f404f50165823b08f36509a0ca98899c16589b84cdcc03d0240f523060dca07178dc200f428b6626920efa85730eda19b8a8b6603d0a460c9a5d34b61df4cd2645453b6ea6be22b980f440f3a07a583b2c0f48330c26c0136c116cc07a148c18442077148dca07178395a6aac3be99a464d260755a5d2863d04d8e48e8134690800840145d5a40f51b9405d44717839581c9ccd56437102aa815564725071981c780bd08826456f215c8108c05fe020522c69111e7b821e6cb1e8268d240f51b9405d44717839581c9ccd564371038cc0e3c05729aa54bfc0cb506d10364036edbd741e881e740f4b076581e909ade07a0477d335b99ab63a851d5685d29d76d35b00f40cd5b1d5708cf04c30ec440f40bb16455f02a9a62252f78988a1211986b049e432d2299814ac0a5702522db40663440f51b940e2f22830dc226a5d355056fceccd0802cd0e1757040145d5a2aa8155605e844132232d11a410051756903d5b9a2460c2f840dca071781c840e4c0b36269b017a13c7e8bfe05ff8155016bc8826448f8216a34341005175685f002f902b6d0ac40826444fb725854532af881ea37281c5e0401455f0db292dea506e57148a864a6f4d1a42a22ccf82a2040350e6c8e6f473921b881b940dcf6d410bab45c982e9d1c9c87284371037280e400e4a0395038bc166d2be617260abe18f9adb292dea0bfe041322168b79d315919e405440545040350cfc07364737239bd1ce486e206e3837281b9e0dde0717039681c7c06e406fb133ad163c4422957b175a0800c0ad02053217241243d2c1d9607a299bb0a2b04c30db9d99b84bc64a2f8315918ae8cff1a4b83639237c1e9266d428ac24232586999e89ea027b03cf899a60f3f631591d882b303c489984b6de23b14cbf266521d698c66325895d70f122661b33196dbc3aae9988c62b1d573b871d6d320d1d5732410755a7c2079b43ce898da4c0926423322c99484cb40789132d495be1e06634c3bea6598336064ce92e982e944bc665b9a33fc0d68a82e46c7036d81a0c0da6062bb2fc47a7426181e9c8a2b0b681088c90584a4d23fcac6017744496124f1024ad19fe483a64ad8315918ae8d8e06cf036d83facb7aa195fa7d89b56410051756854a054b03ead98f64c3995d7040145d5b31e91526054a054b03ead988807d445954c4fa62c2261898e60f3f6490a475c0a291d260acc4c3907a721e811456370876250430079f1316124228cfe434021a091a14a8d8486c8a395988a0cff0340834181a160daf06cf81b701b2632bf1e9d0f1216670efaa3a212a3d09220f4b258a03cf81e25310e97e032cc19b032674115c4ba6058d25d28186e282e96e7498317550b2f2f67065a65f4b30ed0cc20662075f213d89652b9ea97e4b4ba0dc4376a9813264a98384bde24bd010011754c76e0235222c808b437862610233fc0da20c56518c230e81b6e8dbb45df21a041a16333e0689834ba6054100119fc0d12034a4c0a8200219e80a7817c1575211db81b6c8db746dda33fc0d020d0b068b0344c1a5c046a445901168912e102a66184bff429e05f051b6c8dbb467f8342c1a2c0d2e6d81065a64c8a5d290d288d2e5914033fc1a1606d106dda2fc842537ad861789c6879d3362a0923223a5e40baa829e05f051b6c86dc467f834180d052f1a23b04b52421812d981d56cbc44288829cc0a740ecb25eccb67868b2346d19fe0d0b036a495b85d532674978c8cff06c7036d81e7407a2196612ef096e686b45417234181b4c0c5747a72a69450f62efa1a2c0d6696e70ecb03d103ce896e24bbe4519cbbda5de12c5a5b3cdb081e7eb39019b02475c6598499d045703cd90f40b797081ea37281c0e07160399039a8974c174a046b32e556f152afe08008baa434a234a91a568cff0340834181acc06d1035901b2015aec9e3062b217e8109e157a196c88d6444592dcd1acc86b4467f834186ea80da602ea2ed380f348c5747272393d1ca68c2703710371c1b9e0dfe039b01cf01cbc073a038a1184914f60a5f02980333d8c60189695fb056c65550ad7829e05f051b6c86dc467f834181a2c0d6603411240c23072b7e1754865a460f0307c0cc20662077583af996520c5343f221b450da8b6e5067f8342c0fd48cfe034a0346e47e4ae250a220a860519814600f480eab65a4a33da39441e881d960f4e479ba3ce8962a36ea1739a5d281e7e9e9a1d9e8ebb43d0435691abc8cff0342036381b4eca4619fc868246852a39519fe0d06068581b440db80d936f5504ea0205220ad68742ea90cb48c1e060f83bac1d7c8c534368a36990da89ebc467f834181a160434034a01ad01a362b2e0ad90f4e467b2449858f040f51b9406e4071781c840e4c0e5b257b0eab8200a120809388856041330b11106c041c041d019086e4a891e08dc2291c80650e806e4ac370430d1e979d4caeccd17fcae56164e4ae3451992bac1e240f3f5db42dd41634c3708059b3b2f8200a2ead18940a9302a5017840bc840ae0fa90f3e07894ae084554ade95c4ac69879fc292c25941005127c8c4a053f0150413e4cad0024e221580918087b4254220d82594100517568cb6441b82099952889af0465810b013ecb7a66067823f8188c0ccf4455903342f441e6913dc3cda1e9cc5c83cf50d9a0368ca9586d7a1b611b648cff03408341819fc069406cd81a301b4c36c01baa4a95861f829584edc100111acc8fd08d50400434501a301a5606ce03680369811ac846a484e8db006f1406180629aaf300c40840a58904897830c0c578200a20992076891b042b8a1ba506214441e9611d8252da2c78207a8dca071781c840e4c0e56077d21e901d960eab44c302c9c94da84300908b1da40d048d06036e03ce8941a07a2211183d3976d08f3f47890c621b9a41e881e744a65467b05f051e9cc75105190f37a52e03d3990143b68479fa3c486310370b059b3718a111ca3685d521969949c8c1e060f83bac1d7c8f0a4629b27ec130c06d149c9c961879d4a4b86ad2ebbe4ad43b2c1d568efa44c312844943e495a03d111fe593220cff067f01a501b1c0db624b08315d6f5410c023ff128d1774449e23f1d0f12079f03d3964460f3f43d0228c82f84103d479bac6201b9433bb471781a456e34868123e1218e018e40d9b0c3104300908a21ac0f4449f019861088c1e240f3e07a723cfd0f40b7344be13188a50724845309d28360f4526a20f445f0692808b1e24f3a3b2c93f64a03475923bf910d65bf693fe876043c3221ad770525ed93e68eba443594a585d521969183c0c1f075f23c2909ec41ed242349ed427b125c12422886b19864992a4f5875498af840088ec0bc0d2496b30c641f49cd427b01d801d7d260287e82eaa0800849e64e9024ad1254891304890102908f004a4434a233fc1b5e0cab432b23238fd6c349d1a1606da0655b23a832b41001093cc9c3423a023a809440946077581de063acbb7e937c0f4b934d05141b918db699ddc2ea90cb48c1e060f819840cc40ebe47852314d130c06d1436a233fc1a160cfe034a0346c92c2b6c0029d1264d565c524a2f8293718ff349844539814e892f6851424a1126590b2c0b2a929f0cfe4685233fc1a160d6603688364d73f52601924249919325372d1e7f05963185065a59861261919fe0d1603688db0118ae8d2e59140185899341a501b6d1ff292f926021a14a8d8599f445f82cb02ca81d6cc1241d6f496c0783c9708ba521a511a568d2e467f834181a1606d10364036ed1d8ccd5d16540596206a878184c3125081654059624a79253521aa11d0086c8dae8ba0c12f8254436990da88d06068581a481a3725467530315a1ab486ae46af233fc1a0c0684067f01a481a34092a649d092b83e42dacc7c9d1fe519fe0cfe034a036d82f8247fc23ff07e0824f21969146c785a0b2c0b2a92770f12079d01e8a49b439581cd4c6da8be41f8a080088d64235220b8aed43b2e49a42c9da445241914e40a73029d03be914560a26028a124341e960f3e0755a3d390f484921079ba3cfd0f3891826f3f0400424f22c9c66c091d719660c740322a88d6449f841a812ac430215bea1098081488be577e068086e5039aa485410c01d56886b91e10cb34659218f818f460f21e9607a4247d8efa820022c9c66ac88d642b622b5d105ece1a2e94db0291d684300755a13d810d612114341234180db817c12111923b93c791da68e9c3d3a19ec3b3d75ff11d891d30c8e3f7104004200a2ea90cb4c8112430a1008104e489903ad01d8919ec16d02056920b01d5c903d46e501b901c3c08266460249b10d288d2b4697233fc1a0c0d0b0368836a81b5e06c806dd8195919569f930663284b00ce240d618ed0baa432d2ee881256892a4757a11e0121e48a6434a234ad1a5c8cff06830342c0da20daa06d781b201b7606564655a7e4c198c94104338c0d6824f224f909488966048901d6114b609af02882327c336c17af192b04a884c3122447a741279094884460835223490b2222fa0800849e467b05b4090583ba20495a24a90830082e023c121a519fe0694069d03638094889b604b5823491a2e868c468d2346d0d020d0603420342c0d400d5706d5836c81abc06d4032b232ad3fac9f93052327ee4a08412791a2c47f944692164412d608be577e84a48755a261890b8313c2051484e8200236390d908d936050a33fc1a0c0d0b068b01a401a560d0a04953212420541001905a040a6423320b07a7412790910480f0949092b44952122012260f4e5dd11209090748cff068b01a38901e23ee093c865a434a01ab0094889572407a1a311a348d060342036c81abc7cd284463d3a0d208d274fe9833fc1a1606da032b27f2cfd8c2ea9903e8d274fe98342e06bc12791754892b4495223cc091004a4434a233fc1b5e14860655a2ef917e649a61d56898690050400424f2255808f015da11a50401440d0207c207a8dca06eb838bc10f51da68f060f3e23f6a475e3c3c908563a0ced20cb4b6c05967189c8200212791a2c0690046b211a91256892a44ab020b8084c096b216f0f3663c411f7d2f828db663a8833fc1e6e8d1623cb2235908d48a471bc9079aa3d3b18686eba475123a483cfd8f9a07a0598611f4c1256847a6e7906904349233fc1a0c0694034636c0857305f08207ab18806e5039a88f320cb3463311f0864dc1e86093c865a447b824ad0d2086914349233fc0d020d06068901a500d1006b00360036280d180da6046b211a918ae8c56518c0ead1127e096f1da5089b879bb1e59148e079a481ea37281cac0e6a23cc83cfd4792242158e802cdde49caf9d6310477c196717c2081ea7d651b9409520735064541e7eb1880d4c032cd0a8c863e029817e2859383cfd2f851dbe0c7c0c7a64e1476b4be1040f51b940dd7079f11dbdb76c2ead8ee84777079ba18f9914cdd748ea217c16f5d06d1436a233fc1a160d1b6ea9318865170591045b0474023551d548ea11d9208028bab45498152815b61f52207a8dca071783cf863440f36479fa27b8164e191543cd2112011acb7a44679b2cca3a885f048ea047498e9f3b9a1b6d11d7079f040f51b94c8c276e08adf63928ade85938c7404842b23f423e092b8467918cc1e240ecb0200a2ead1e96472a454981528152c0a97040f817840bc8325803ea31cac1894328c46e5038bc1cb60ada6061860c821e17b3a38b22a1a389c8c3c77d418580a40b41a08028bab455fb19d8629a30a8185e0bbe44d390ca8200a2ead8170b188055f8158063582b7e8c7c4710427a03cfd166631944a6f4634079fa2ccc0f44470a5b5136de879d03d390f480cf62366819591b5e8db2467f834180d280db60357035e81b4c46e55b510ca311b9406f615bf219693c5099b6461783149187c0cc65db4814880f42957658dc82e1c1df490734936152b832d23ffc0f40c0b7081eaec9c0f428dca03cd2379c0dec40984cdb2ed503d348efa42ca249b0187e0c5258d9030ac198cc68523bd0baa47ff831988cf807a04be10460c6e68c0b7081eaec9c0f428dca03cd2ebf918d6063406370379c0dec0e1a0717883d01e6ebb64077d302610a8219b6635585b4124f00594634dc09685d521504336c96d0493c119f58d0a469b094702ef924d80d8e4364233fc1a0c06dc2be304004200a24f917568bee0934817a124d80aa705f302b6d141688ef0493a10903464882704132242d10b6094a22d785d4824f229980a4209be0b65a117009489269292d137a2e9f2b89077d2ca311b940702070d038781c5e0e5615bf22ead14fc0541027c078a1336c8c2f093c0edf81e6ec65145378148826f4174f45e9031ac297c05e843d0a32ad3c7e8abf064502aac15bc84d103000c8b91416851044778243c493c1279281046420629230ec251c1fb14936033fc1a7e0d5a053d2295813a62781094906d1467f87ec517dcae568c680f3f459983d393cf4b13d451583be976e21182206336e21e7f056607a5c62b8599103d849f21751647845920858209a192eae6e0f49189a14ce0a27027625c2c4d75180d646c83d0934c2ead196c89b72068a13c9188e0c060667a17a118fe5dd61ab486ae467f8341819fc0694034933bb848d04be849f232d96e58054645258149809508ccf42e70311c097c867844f327c3814348c0213160b2e22f7917c80e8240d50f410401449f2231c42000471591e020d809508826421642ee989c2d3e874981fa10b24da9615cc4554428881d981e760f4a03d3117510cfc067c067d83cf80802893e465b23d18199e8e6f46e501b908bb08887022240c6a2a9b1755238c28ac77d43c4994cc3d188b7a874222e2a28a81e7c45c70789016e0207a8dca079ba40c589ec3c480b710a1a1e240f4e42de0460c8ab2329918aea150620643be914560a26028a1162114fc0541079ba3c481e7c079c47a721d0883d7164e127c8e4e472921b880dcc06f803788ff1025442e9942645dda207a91831da70dea40ba88dca07272393d1ca48716073501b881b8e06e6072f81bf01cbc06f18a290bab45b7840d90c9c0b9319472dea41b942b9b42ff02ffc2c7515540e84103d48c185f081b9407160392039a8769c05d447272393d1ca486e206e381b980e080736037e01c180e380e5e037890a298ab20f4e4789024f98572079c479bb0f348740455e0254211440a48047142c0212c944650dc20a5c08c602e6045f88a2411c608028bab42a502a5a17c42dbc7a741d062a8c2a28899440360e8407668a970a33093908c708da84718bce049c8200a2ead8a2e84f404f5027ac8a7e8a93054b01ec522c208c77c7d0f12229683d288a628f3b079b21e980f348452223b0cb090dc406e1194cc1e8a26801e981e763be07747093e465b22dfc0b820fea07f701ed11eae845205d5a231c08e28dde46efa1b881b8e071e039501c7016368aff4623215387a3451591870826879d4504a1ce10dc21d14227e064c2ead64dc8c971968a17f95cdc2ead0b940c9705ad232c917feae6e151444f9201b44684679029fc0a840a8a033f019f019f644ef421803cee278c24f90e6c8e724b6ca1b881b9e0dde06fb3d96a26503d2a24a432d9892644aa43b203b580ed80776077903bd9199e87364737a39c90dc40dca06e7837781bee06e406fb0ef6d65320ec64a39103981d9c877044639031989623d8e89890e4e472921b880dcc06e10378c4a9839b239c90dc40dcf06ef037da14541005127c8cb64667a1cd91cdc8e7243710371c1b9e0df706ff837d8896240c9423082158818c84be252f0401449f2227c106e40c64259101c847f84b2879dc4a8a1110401879f03c48892cc49b07a503d39858287a6077d2fccd2da0089f223b0f36865b2ca650dc887a607a517cf87a50c8340f4c40360ee40f2703e603ec80fe80feb0808a3fbd0e6c8e6e4737a39c90dc40dc706e50373c1bbc0dff0372037d8127cb20d623aaca640b980f0742543063508a208c7818d0401449f2c83565320f0760c6a231c08e2889f02288209909508856097d07a22216a10c0885c0f3b0200a2ead88480f4a88bb0d0b061d1948876583c480f4c040148c1840f51b940e6a02ea2ed386f52253747272393d1ca48a7e02a082a1813de04f803710371c0dcc440c072f81bf01cbc06f1077d2492d0d048d06036e05f0484460f4e61b810de51726328e444f8114408d83fc3041324f3510bc163a841f088285d80ecb2202a3cec0b70040145d5a78d48840854a054b01f700fbd0be21e24428742a082a18881c440f220623fed77b090364727237280dc406e4037b01be06532b072461a3ffa1cd48dca206d093e48c18ed382364b29902288c87825443cec860044016107c231a1d4a14f02f828db6436e236ed19fe0d06068581a380d200682069743f2856bacc6996943d28877643ee61f60f4e877d2ef5c3d0c2cdc20a08e4e4727a1ca11ca486e206e3837280dcc06e1037c01c780e540e5f039b01bf00e380e47072f039a80de243c9078710f31139e43cd453f01504150c04f8873943184a6f077e4ceb10ae4fdfc1001127cc1420495224ad6772040a4487823ed12260952025424f350a5c1e7208028bab44c9026580f30077c4799a40f577ae092a4495acee41b940f26447783c5d1c340a327d55434a453f01504150c09ef027c03c4a1ccc11b86e4a840145d5a20e8609c156a7fa6c397444fc35287a510dba1c9c8c3486e03fd3444fc3798200a24f91e9c90365dec237281c9c8e4f472921b901cd406e206e381b98461a06f8037e039780de2437021bca227c08a2082642542247c9e6c1005127c847044630118409508826425921081b94c4338237044ca08028bab446d040d917260dca05d3a39581cd40e4e437101c781cbe0f4e51868ca2d7f86058e4563815900bd0ab9b6064a5ba8219c05ac041b84fb89e6c1005461a3fd3441d020dc6e4a94c2486711b887a50100586748798020602078207abb4e02ea237281ca48dd7037301bc4087d0a2a1496272a17568cb6529bb0cb918be063002f002f1c1e1c8ffe5f010f5003f8c40f52f843b4e02ea237281c9c8e4f472930ae40e4806e206e381b980e6c06fc038e039780de20efa47a730c607a801e860802893e45d5a31287b7a889f0557820dc6e4a8471457f25309676a0be7046301628162c32740fc5230d909508a7b5cbf0400617b8baa8200a2ead0a940a9603ee01f780f00c20f2057c2f282c80ccec8196333f19698ad7849f2ed386f5204a84463017302c64100517568651067b1088c854642b8216f10b750a940a9603b601e0180aa5ec2841e3bea08028bab61652264c0994076403be3026d6f2e3bc604f783c99402e88c707292277d0dcc053e0378be24a16123b2c336c96d01df5058045f391b8824202abc2d350af929bc3b2c0f42bbc61df505d4476583be92da00f364463c1b18200210051dac0f1e07c783bfd82843fbc5de30102913de08c707cba805d108c0e4e472921b880dcc06e10378c22e824883cec1e950a260ba88e4e4727a1ca11ca486e206e3837280dcc06e1037c01c700dec06f1194c815f915feb3da455781144150c419008e51421127d427e2139c284994ca537994ca1e988c1c40d91b9406e4079f03c486532adfa0a820a8602dc040d91b9406e4037b03c481e7c07a6194cbb1aa13801d040b71084284dc85b80ef907a6077d23cf80802893e45d5a32d984863bdb500e0c8341bbc8ddf4378a1b881b8e06e6037081ba80df00710039501bf00e38073a071382e9984580b9702e6017a1199e84a84527011442eb4892f049b011f8400e0546441327c5c299424f96532849a0370a1b910dc40dca06ef037dc1c9c0df30737908d1118c08d74fa9093e4238a11450c4c2dbc787c3bd90b783b1a104c889f08e3093e465b22e99172e05cc0667a12a108a240c8819b421c843f04724f9f08e682dc0efa85d5234292744652617548cfe4685233fc1a1606d106d78364c195686564fc9817b09a6d03543c1412441e74078805d52196983d885dc05dd01d301dd60bae05d9832e80cbc07e460ff02dbc7fd433d8633617014368a1b491b4c8cff03408341819fc06d606d581a481b64124b0655a5bec32b4da90629c1d060d642368118c04613c23093e4463906c483be86e2037c02e990b98129777cb0401449f237781c6e0e730238a227c08a204522064a215c83948e6e439c239c91b8e06e606e781c201c140df67b25093e45d5a32d9174c8b9702e60333d09508df246f9a1be91b8e0dca037301c201cac0e0a04db813c513be8b130623029ec0bd092147abb0e525ec6a1b98113e06f108e30baa432d306490bbc0cbf03bc03f2d83460b6f0ffd0400424f233d85ec4939a06d7a1b6928f28cff0685833f80d280d270936024a90b6c3bab0fe10b6f20c70f3f8200a853849f41e8a0c645bf07b3c3d288308c18620c123c7c1f1d05c60ec80ed682e30f3307d34171867b105ed24969e3609d1104c90b24bbfa8248412a5de3105200b6c0fae03b881fc41e4c0f97827f415b4433021a81d96079e02002102919fc86824685233fc1a0c0d0b06d781b701b2617c107a722ea93c6c13a21f610656a092104a982acc0e602db0770a0a823b680fb00fba02db1048c3eb50514828ebbc620a4016d81f5c077103f8c13f82db0fdb82db103b03f9433d877ae05b60fe5040042010209e04a433d82da04132209ca27bc0b6d02920802bba902db103511ecc88460b68bbe5867f24e8819fe12ce46d781959175485d626cb0faa03f623b7819ec3bc602db0fcf85733e66820021279127c8baa432d303b1151e054807df22b5919ec36e146b321ad11ad4859002c905b8c19fe0d06034203ea90d280d3a0351036d80d5c0d2606d9849b0195686564495a24a918cc0634047983319094886700296019c412cc1fd644b5831490a3c0c27093f84fa413b604a84cdb01ec108a2ef9677ae40e81f330ef183f642b98778c3d3a0800849e45d52102408e808ea077b2c74c63a486904693a7f4c19fe0d0b06c701b688ff417b062941649b4f41001081488277def07040707bb8685cb8311c2c744850186416020b20333b77bb16e80803093e4258175a85450403567b211c60de8072605c98ea6516b6c0bb43270231824842e4c4620ef62157c2d6e16ecc67e0ba88e4e439421b881b9406e107178db79b84411448a54183056d423d828f240a105d52195918d6063405df283d0a33c1fc981323d9a2da03d3a1b1c86c8467f834180d200d2b28cb0f3343c5233d8b684f67d2306ee1e177c91c80d790400424f22ea90acc40344679033d814d60538029e0ef5c2f828db646dba1b711b748dbb467f81a041a0c0684068581a401a7e0d6606a301ac80d90069e0697024ad125488ef023d0106008f0082e0419012910ad88ad644b3025ac1224059002c903138156e055e4fc701390673c0bfa0f14040646750403c47a72100517568f46202a22a59f20c231df1d41d080f428401449f22dcc0ba88e4e4727a39490dc40dc7037301b840df006fc0378812a108a204714473212c908540a4b0789882683c883f5c1f560fd21f6c03f580fd8be701f9f3fba4545029f8150c09ef027c0f9c515cc3fbe43288ffa80f428b7302ea239391c9e8728472921b881b8e0dca037301b840e3c0e5f07238375c0de2400c200a83cee0034100517568a93054b02a5c0fb805e102d2218f0bdbc1005127c888702220206c087c11c208028bab465b2ffe90bcc06120613033381dde082642308ff2058d41005127c8cb646250ffad16fe05c1077381e500cc80826423082c6d0b188aca0c4907667fd33d3f336d0bab462502dcc20a08e4e4394239490dc40dca037301b840df0071e072f8396c1cd406f111868ff4d0bc40bca060d32688200a24f96526882642308ff0c7f90058e42e602e5c647812a20802885e021604f3508a211c217568cb64625017f87c4aae6e1e9c96d0336d0fa64b680f5f8200a24f917568cb65f7ba29fc0a88067e033e033ec7e1c8ae61fc6a28ec1d160ed7078f03e3c0fa20fa65de303e5d0b6c0b9302e8a39391ca486e2037301b841c36071e0725039980de208264230815900b1c8472442b0215c14360b5f430086508200a24f9196cbf811fbda221c0888094f074d81d4008e2b3d9199f0fb303ee01f781f7ebbc61f988fae8200a24f9196cbf661fa9a2dfc0b820ee703ca01fe1778c0fdb42db017451c9c86e2037081c78104c846102b2058c8200a2ead196c85e60309030981dde0ffb5de303f7d0b6c0b9302e8a39390dc406e1038f0209908c22c6e7e9c877a077baef187e621dc67e92bbc61f9983c980fe2fc8a0802893e465b23ccc1ffc3d474667a1cd91cdc8e6f473921b881b8e0dca06e7837781bfe06e406fb0209908c208567e213f3043cc016d88844100517568cb65f91218c00c6205b605c9817451c9ca01c437101b841c94f8120802893e465b2333d775207364737239c9641a882643710371c1b9e0461042b037781bfe0df60238a1144bb8c10057ccc3e73076f81e441fae0fab07e90fb601fac100d439b239b90e70b20d43710371c0dcc0b9306eb038f81c6c3e68087d0f4a0200a24f97d9884110443811101114094e04a781d4008e28dde46efa1bc50dc40dc7037301c780e6c0e2b038e039487db08ae61f6c81d49778c0e9242db05d48328bed79f3307488573032d90ba88b7307492f4fc1d0ca1000667a2bfd7b7c2bfa7d12926c434a233fc1b5e3e7145730f4b81e7607667d831365177d0f3e1f5a03c481e8c07a15f51a3ff92d8607b6500ba16d856fc88c77b1b0bab465b23d187d568c5f031801780178e3e020fe30f127d530c7e141507a145b9894dd20a0bdbd5ee33d8d8200a24f90b6c103d5ecfa460c0ba88dca0413239391ca487260215010b010ac06e2037301be00de204714228812a1172c0b5f4645032ac7a741d980802893e465b2f9d116fe05c103ca03ecc174c8e4e472921b880dcc06e1038f01bc4104c84610239210b02c643cedf394f9983e54f9947ccc1e8208028b7308c18209908c20b93100ba1591b63c118408588abe0b24dabe08028bab45730f8e11526054a054b02a5c0fbc05e11f2a0f5441f7e97b047d72231c0b6cf8ea189406511f2103eb916e61050481ea393d1b940dc7039201c701cbc05a4457f215f90c780452186d3c8003d8a231c16def8ea08e28ddf46e381c7057f4dea4172616320802be1243cc020787c620f265de33d33849f2f87d16e605d4481ea45d01ca48dca03730375c0de2043e28430ceb0c4908c704efa11c514f604513eb30f33500ba16d8206c8e5246e501b981bae06f11f09a231c087c11ca2d3a1e2a17568cb65efaa18c00c623dfa5413a1005172605b6081b237280dc807260413221582d74312816e605d44394237281cb60e6a060d0cae83f8af545778c3d3e100e3bd89ef72273c118e2b035ec68ef607aa2f63e7bc8201c02ea2a09c7bcc8b6f1ea885a743f943d9916def5467bbe3d9307b32f545778cf4fa08028bab465b231287b8a3d510b4e81fc97b8c3dc7437101b840e3c0e4a072f8209910ac042c05c9816d816be858e4675818043124393900bcf708200c19447a7e3dbd0f4304610463020992dd4f4f61864156a0802893e45d5a312816e611830be10175122e837a90413239391ca48461042b010b00dc406e6072f81bc408e28451025424f350b98053e029881639650285fe0c49093e42ea250b91c9c8e52437101b980df006f1023922399117e4a5e166ef63e136e04a8452f89df9ec0ab038228bd888200a39397ab886e2042b10ae8200a24f90b980b971ebca12a110ae4f420802bba9041322158085407a1479b2f57100bc24f917568cb6422901144095086f846f9237cd0df48df643710371c1b9406e606e7838dc0e100e560705039c8136e0ccf4278a2c4c188c05e84557030c82bf424f91c9c8e52437101b980df006f10238a114409508a5f279b0b370c9321648778c0fbf07d301fb11e663d401df1bbdb865b219f80cf80cfb079983ff83fce333e7a7c3d3a7a5cf2020cfcf3ee127c86e1437221b881b940dde071b839381be63cff095104004201023d8153e3d254260849b10d288d2b467f834181afe06c406bf3cbd85d521969125699265e4001a410d22869246932164019fe0681068301a101a240d3a035101ac40d7c0db6035001b001b140d9b06d5836981ad4045e056b21668782c055e42d022cf90bac05fa066981860629411442f68847142c50ba68200af3cd0818081e021f2375d1b94072832bd04005e5c2130424d886944695a33fc1a0c069006b3035fc0d88068206bf01b20797a040a442301001175487a61e688125133a0085205b781e7115ac903d451781938153c0dca1896ab9b8200a24f911de08f7079ba2dbc77b0918308ba0393d1ca4882646e381b98113e06fc0378811c5118c148a0951065a47ff823d8153e059a329d040043d30f0dd79003c93434821a4919fe0d06067f01a500d5c040a442301005093c893e45b78ef61230611740727a3949104c8dc703730227c106e06fc0378811c5118c04a844a90129109648a5642110bab4495a24a911ee090f0ce80ca580f38864e05b7840f51b9407210393039a857368b36110922ffc65941001093c8baa432d2100811ec0a9f0c93224ad291c06904348a1a491a4c8cff0340834180d080d12034a034e80d4406b1035f036381b6c0686034401a801aae06c006c5036ac0d5c0da606b502b59788a04da1e2382ef9789a04a4444d0295808348a7a42f701330148c866c0b43049e449f822ec41be8b86063785a185d5217e8b6e412791754865a47ff815790b343c1642fd01681167c88bb462923348127e2e2e08008f365dfa81e69780c8402047b02a7c324c892b42c801a410d2286924693233fc0d020d060342034481a7406a2035881af81b6c06a00360036281b560da606b50117815ac849e45d5219690abc859a02eb017e817f405a0459f2314919a41fcd431d2256c132e40a67808889f77e904004200aefbc0802892b4495223dc121e19d0194b01e7114b6064e05b78460ddf541149df3c231c08e286f1437303949dec41a4119fe0cfe020522118b7442099207a8857653708c7111b84718463811c50de286e607291f73839b2849c0dc484260b200aba15af08e6423921184fff42dbc83841001093c853c0be0a36d90db88dbb467f834181a1606900341034b81256bbab12550826481a8dd6820021279776a065646d7a1b6928f28cff0685823d811e60cfe034a0349c081484a4493618008200212790c680c6b107a04b3927441467493484e4511ec08f3270306e1437221b881b940e4e073784034fb9c19697724375d032b27de418d40cc6502721b711b768cff06830342c0d200682069733bb86d7a1b693e8c8cff0685825fc19fc0d27422907a1479fa2dc881ecdb7879fc26dc4efc37a849dc127918d40520030b03369170eb2463c6c12781068a31a80a40065646d7a1b611b648cff0340834180d28838a2e9c3bea164e0b260fc13b68481ea37280dc806f676cf05c276cd174b0f413b484a6f063402911576828c024ed12748480047f0c4ed0dc40dde0379038a81c5c3b5246e501b903e04b143454501505d90437cc1cde370948069e3586fb245d11b9e0e72201b0a7a466b991b82a2040352f3a893a50c90736849f232d91be607280837a2dfc2e842ea90cb48daf46d9233fc1a0c0d8e06db0369865ea315a08028bab456fac6b856f4ae5508028bab4f1fa2ffc17fc055411ac0b5e8229013e0236ac28a15b68aa702f422ff9d4cc24ed23648451044f8243922e6c4ee0802893a48d921238b68c28ac755a126c0755aec043d0c436423a010d576050401449f237a90dec86e206e501be00de008e6423921144113e406e2422e9b216cc3afc032b218d018d6b47e1b5e8db25d78a33fc1a0c08f60479833f80d181e070908846a86d7a51e519fe0cfe24233ad303d303d181e941183081eadcd11b940e2f039081c981cb63abe459b82cd808028bab46250eb50104c8562056da2d79154e0bfe0c1905546e0f07a6079b23d181e941183081eaead51b940a8602a2014f8145c051804970374c1c5e0e561bcb81e711e6ebabd1b8407a18200a31b875220c565d48030dc0f349f0e6e0d0f4a750f049e45d52129163ee8446146ea2f682a8c2ea90cb486944695234ad1a5c8cff0340834181a160d9a0368836bc1b3e06c806dd8315918aeb7aa118c3a9685c9b03086c7036d918c4cae00c308bbe466902fcc6554dc09b8bc196918ac8c574617030ac5ee4af65033a04dcd8f3cb338201aae26139e3a2c03d203d39733839a00ba50e9b10860059603a102ead196cba7545e703329d32410051756ba6d4549815281f1e0fb303ee17b387a53a64824f211a920d8045802522de1820d4212e2a35043003b301e981e8c0f1203d0210010802ba2e084a03cec2306103d46e50379c0dec0e2f03cd23be9746a8a8602a2015000a303a450469a105008148846041327a54f2a410010802849e449f222cc08b004a442052dc2022e8095204138243809508826448b89378200a24e946b085540f1f8ae55151479f618160f3b6e6909ba0200a2ead6fa0843003d20e86d1526054a07c783ecc0fb807de07d5a1e01165e098a2f670f4e467b0e6707340174a1bcc010010802849e449f21d98734e84100443811101114094e04a781d211d36075005978e780326632914368a1b4919fe068103500e7cc11a6888e0224054690948884a052b07fe90cd0e4fa0800849e45d522ead116604580234012916f5a8521041581391184e0c2b05df2dca5207a8bee0553b1a08200212790cb4a12e46c72363d0d908d93467f81a041a0c0d0b069f835681a660d46037001b701a1439b644598116008d004a45bd6a148410562bbf42722408013a404ea06138331914f48aff465301c7119d48dc702e30393c2e8c1001093c88d35bdb22238089005c602052129110940a560277230dc163690e96f530cf61c4da151019f6067c1cce0e6691a2c91d0467f83639097434ad6f8a43560b2c0400424f22ea91894390407890e52c11a688ae0459811600948b7ad42908209c1056396c0c998ca450da286d24f6aa33fc0d0204e804e9013a81b2e06a00b18240801856165045df2c51517dc0c8b05fda1718156e05d1472721b880e3c0e5f6fa30401432d2302c181e212e46c72363d0d908cff0340834181a7e0d5a037001b70204004e14a408331913a40a7a4653033a90b8c05d1472721ca10dc40dca0370838bc104c856015bd0400424f2222c08d0088e02240deb509488846042502958727cb9171df50bab4625064cc21281f295948a26fc137606d14369233fc0d020d32035107fe91b2c37b642772171821408bd2063382f7d0a9805d147272393d0e5086e206e3837280e54071c072f038bc186c1e3f02c003f5c2f4410051816212e46c7a364d0d020d0b0699834286f6c85c602e8a39390e5086e206e501b840dec0e2f70a10400424f22ead196c85e6030881848184c0fd64785ae359111604680447011206f5a84a444250295871ca86060607884b932fe8d8f467f81a041ab40d4604eba1379c6f464cc3e52b291426f0369d0d080d5e053d228a8144e07bc47c3a40c51b940e3a15ff0400424f2234d115c08b3022c012916f5a85210413820ac716c19331948a1b450da48da74f6aa33fc0d02068404e9013a80d400d5e053d258c120400a27061583e1d713eb9e60cb48c0f1097236391b1e86c8467f81a041a0c0d3f06ad01b800db8102015dfa5204198c89d2053d2289c194c0f874675240ed0b8c0dca071f8b1b9c26a302c425c8d8e46c7a1b211b268cff0340834181a160d16069f835681a660d460695834281e8c059603d303d286ef88f1202002127970d208d34459811600948b7ad42908209c10562bbf44e9029e90ba885110513839390e5086e206e501b840e540e2f081d8dbd47bfc10010802849e5bc502238089037b64205212910b8c0846042502958174e89d7472721ca109bc06e206e5029e90dc206f6071781444104c893b42100adf8c998425021aa11d01948a1b4519fe0f4602002127917568cb64625034c80d440d9706db043010da48681034c01a801b140d961c06a222c6f14088e02240ded9081484a442e30211810940966052b07fe93e5284ee42cb019a0185c09bb061b84281174e8bd20633839391c9e8bdf43710371c0a9806ee071981c781cbc08ce058da30980ae48c366e4b0400424f22ea91756865a465b23ffc189408d34457022cc08b0059602522deb512a405210413820ac10541ed548100139112bc84e8027502748198c8c27061581711628a8670033902ef90ba88b3702e302fb817f68e4e4727a1ca1156e06e206e3837280e3c0e5f06ed838ac0e380e2f045582b7915b685f2055b22bfd184c06240b1d37c447fd233d8325486d1436a233fc1a160694068d85d29baa448710974df0039ca98ac1ba691d0826105d2931788d2b468301b21ba6c2ea9214084ea05eb9fb982002127911a6888e02240102909488424630f37aa18af04004205268bc437cde9c32d445cc38f4de59bd24de58b26413c514fc279e0cb48d164c4e233fc185c7d3e17568e5607350af9d63100c9b0caa8cb384c50efa88b98e0f85d52315918ae861c329706dc46dda34181a1606820697378a846b211a90800849e422402238f01c1001093c86c846c9a34181a160d2b06850129120d4102a1dfe0f0b03be0dd403c141001093c865a46c721b211b248cff068301a101a1e0d1603480353c1ab40d2b036e0353811ac846a46632841c14f48a3f051f012911136896b39f30d8e43642364d19fe0d06068581a401a560d0a677708d6423521120111c781e6e68b6e51df518af1e7f079e6e75065a46c721b2119fe0d06068b035681b340d2b036e023590c308cc64224028f863e229ea0800b7230815212e1e9d0bab465b231ec0c7860e21c5ec68a165e17c2081ea460c1b940e2f6deb0aae0b490b2f0f410cb6467d033dc667c16016e4a8e374b54100d82ea243f42c0410011256892a59dca10983e821a521b940dd76ddb229c1965370b0f4315da092537101757065a4368a369919fe0d0606db036c989fc2af817260ada45ad22a9d914c2a98157c2b6a0a30c892154c0abe15b7082642aa0799808a8108a0da286d246d32369d19fe0681068301a100d2806a806d90357857b632aa08028bab456fa2b79154e055418dd05e888c1b1a68200a21fd102c21fa0d289f6c467f9f63851582d9ca2d4c699165e460e165cae261666dade1456060962eb095b171531920803065a453d255908e3c12790d288d2a467f81a041a2c06900689811a96d5a24aa170e336a185e08930af5061602e10af2867f86cc855f02e4c174e8e4e4371038cc0e3c8abe13141183636b10e50ba50400424f211a911ac888f04491e03824f241b021f8235a3bfa31941b50b1a28599b2a987ff83c681f1636a51f35079e03c436a684b588be824f21b6128f2868104ab8355c5234b2350f44da7a27261b46653286e446e5328c86f5037d99ed4d72109e809ea04f5813d814ec0a77029a029c823b08ecb03b303ce80e840f3b07a301e981e940f12079f01e691e6c898b1b26210c06ca885441b26a2ea90cb48cb659f38492d6888086a07a7233f90d00868246852bbe0145e0cff0340834181a161fe7046381e711a1e06b8037001ad80db80d930239215c41bbc86e2071981c780ae421000667a19a0198cb65905df22a6d9bc4323c0c380cea42e302dbd46d4d93567ce0f4e577c019f869140b6f425b353e1df5363145e902a6c0ad88d6646b52d07c19fe068407a7233f80d280d26033f0d8111254892b59e40cee40f428f3745b9828c818fc113246e50bbe081ec10011754b60046b32359d1ad4b41f067f81a040d080f4e467f01a501ad606ba06c7035c81b140d26033f02ef917dc36044495224ad679033b903d0a3cdd16e60a3205238d82c0814891303ce2296c22b4c7ca093c847819b9241cd0ae2896e04b5b178877d228cc6b44b48a65330baa42b622b5d1534054e177c01e8569648cff034801b441b5e35e605df2364d1a160d0a197083be90b740b9308c1841a06532344642a231768200212791754865a42fd02fdc157606284655810290c2c0f4e45c9816d80d008682433f0a36929de068106830ca640d8c06e0036e03be9198c892a4675225b95bdc3b2c08008baa5a8f210c06ae4356d42eb02f4818540a9b0569a212c08008766079d01d081e760f4603d303d281e240f3e19c80cc301d56924b02052262c1df488270415010501056357c1ad0a33d86ae82ef845ed0bab462ba8e24689686d143692369919fe0681068301a501a6406b106b581af81b160d8e06cb836fc0d300d720360036281b2c0dbe06d9015c517be8b060633016e056d20f4e433f028cc5d862e9f225f1e284cdb264cc21aa35741a432d56c67e49c6a0a7017882f830d66467f836d81e7417c165ff0f3a19c80cc3024960eab43b301d081e760f4603d303d281e240f3e077d2262c6aa0354b5a9f266d93c508c2f0c998315d0da286d2467f81a040d4406a068b90cf2067b03d390b780a335df304005a9d010290a9c082b1a9f266d93c5090d50617864cc690cb3ef4ef5320d05c9816e0201aa36a08008baa44258212815a68a9a03d0a9de80b740f4e433f028cc6a4486d1467f836381b2e0bbe45f70c71d19140bfb48500c82479b4315d185e2ef80f14227b820022ea90cb4b4ae1a4583ce86720330c197f815b115ae8a9a02a702adc6964840a467f82aec10a60852042781a381a5e06d106d5036bc177ca389062ba31591b1e86c84617818580af00aee1432852040d020d061a552af84673c19db06998354c1a560ce7033a0d3685df03369028603d391d568742079d83d180f4c0f4a078903cf81df4a26103ce219f813160a336559049e4288829cc0a6c2ef804b98129112bcb4c34513014501e9c8eab43cd23cd90f42879c479ba19f816e6098b08b70296cf8a423e909f805120f3d23aad1df48742079d83d180f4c0f4a078903cf80f38867e11308262d9564100117548cfe06c733aa8679819e8693a0f3a020022ea90cb48cc65986036d90db88cff0683035980d90056c59d58ad7854d815b11acc8cff06db03ce8be0c2ea91acc86b446b5233fc1a0c068406c7036981b660bbe49bd8c56854d949485970231d9ec413d810d6c75a65fe0c574368a1b4919fe0681069d01a881aa40d6b06cb81b580d400d7206c5036f868b83471454d0d0740ae2d12e1754b468454d8d14d21400bbe45330295c4f40c0a608008ad35a25a212c0ae28b0619f52105010560af7481009b24b184100114ce05361a2982b4d109633ea420a020ac272410011536054e0cbfa428067d484d4042384ee820022b4d5cfa84140425b3ea8597046d4fc3c2ea90cb4924b4433021a819fc868043412342966188cff0340834181a1609ea04f58343c1acc06b803688344c1aec06dc06c98cfe515360ace05df230e80c50861602bc015d0198cb31642c222e3845d4cbfd14e4cdce08008baa432d227ac185e32ff192da2b4d0da286d244258157019fe068119f528e240d280d32069d01ac40d7c0d8e036b036fc0d4006c00415010501056059a05df2408063b228f7198d082a041585028569a2ea90ab80bbe46150cde1160c18a213d433ef4615315c832d28509196e2d1f4635a00a8200210d9345e102a2496886a067f21a0966988cff068302a6c66660d0f035c01ad80ae2cde20b74cac22d50377a127c86e146e321b910dc40dc706e5037781c7c0df3038d011c50ae404501080322b85c98b5b854d015b11acc8d6a467f81a1019fc0694069333b4849f232d90a380a3a0a8d092a4495a1001093c88f2023d1381831e05a699d8092a864b817285ad44d9820541001093c892b4479864989c0c1538177c8abb0815093e465b2147014740eb347d32151917260b6f05971f548200a24f908ec08ee0753a1dc51dee898b059702dcc1726067e100ba44285adc100109ec330c085a0ce1465fe336042b622b5d0a9c084f0815053c0be0a36d91b768cff0685834581acc0d2e046b22b5d1124088f222d049e4615041152206895b112d32f21755040047ff81538324c082e023c015e915e686161715065a5970a492c6606b247030b0a6686634cc31911c2ca876fccd352e9486944695a33fc1a0c0d66036881b2173f42ca83c1414f02f828db6436e233fc1a0c0d160341042d02354cb3023542ea919fc86824685233fc1a0c0d0b0368836bc0db80d930655acb985df4ccf15d48861451cb124b66350d66435a2a0b919fe0d0606c7036d81b4c8c621754865a42eb0cc8d19fe0d660368836bc0cac8c6702f602f6c0c50856c430f07ec8925c33f82496331a435a235a91a0c068406d3036cd8f0410010ad88ad742a817b985d5233f90d008d0a467f81a041a1606b806bb0364d9824a3950c2c065a43412bbf951b08d06030e2b5e99593252862baa3940da2946965c30baa432d235990d68a82e467f834181b1c0db606d30315d1854061648b10d66435a235a919fe0d060342036381b6c0da606d9832ad65b48baa432d22fcc19162b6a0c5104004925815b115ae8a9b02a7050602054c7805df410050dc8072404132241c2d34c4e18bf41570824c15705df417280a600c970cf1061619038cc6868b21a311a36989c467f834181a160d8e035a01b514c9c11481bbc08c708e30baa432d228ac65700bbe45f98187194ec2ea90cb485d602f6018810ce232aa1874055c1615320c1277320d201b0dca0372329988c182478653299ba63281dfd18d190368200a39bd424e8dca043b021c8a0d438cc0e3c057216370cc646690caa82882372870f410050870043a104d0a2f05190f6f85c985d0859505f09940c315d18ac8c2b21410b2a0be1328b8597103d85c982e9d1c9c87284371037280e6c0e6a06592c9e0659c4141207a8e4e46e501b881cd4073606592c9d0659c2ead196c8c97064d318285d5a32d918f6063c02f423258667c2ead1cac0e6a0659232cd19344186196c903d500ba37281c9c8e6a0371032c919668736064b818f0667cada83154315d18ac86165a8d075a459987d488b701519196c8a4e2d8b0bbe46151103863d018f01e6e87a1447b816c815345eee1a160d0a24970a760936234ad64508d06036418af8755a2ccc79fc645563a008f712570cb642ea239391c9e86e206e381cd80e740ccf4527018f05dde44ca1c5e31a21e7f070a070d027dc503c7dc914be12a2193417a20d28b1fe467f830a8f954c83849dc2ca83d041001093c848a04b5b13182e6023182e189068048b824ed08028b2e05d3a53bc1ca488264373020ec0de211c216543ade598a24fa165c7f9e127ca30b047f84a88597027bd29b4346d352a8d0b030e01b5062b427bc755c40f51b9406f663710baa434a234ad19fe0d06036881b2118d4100111ac88d3442388be82cb2b9583272b9b82002127914d4052c0252211000882234e130c124a634c859623070c6e19550596081ea460c1b9406f66373042a097d0baa432d232ad0cac85ec0fd8a19c4314431c82d0430fc116c13ba1d8cb1d258e8214e98d54249914e612520d2086924693233fc1a0c068406c7036981ad4b9fa581e0401449f2ae6d582c0dca049d224ed1be608ff0240812a1122e209a158c209a634c093b447fa31298c40cb398d3077f42304c68a0cb48cb7061707abc629415840ac405e842ab0826829e05f051b6c9411425104014439821dc413437281cac0e6a632118350bd1318815bd0c2e138f05e842ab2b8b832d219840cc4074c077585c05309649b2080291830439021d841342ead63102be74659a2b7915be8c0705f585e88cab8bab852b097385d5a32d91936064c02f4231dc667c2618242224aa62f8c56e62f212a2127ca34b11d304a885cb05d2861d015702c344150200c10011754865a4547815201f160faf07db03e9d15a6a82e46b321ad11ad48cff068301a101b6c0da606d99f28837c21b8967a4109010941432166487f20c2cb47e5712983e049f21be01bfc04a845d5a2468172c093a567f237a90dc40720072503998166c0b5b460382c3c097c90b962750c564a3d2e798200a2ead104c885e608d0cc643230caa8513879c867b0f4e9682893e829706508449ae85849f2252812a4311f467b0b235625e3d3a08d4a81a11a72ea65761b12c85f70bbe849f22ead196ca337423f023f809602eba02f4232685a288cc75e0b10b43123093e465b23ffc60908a7b02580149014960a4e02588b51412768dea46f5a1bd91bdc8def43710371c1b9406e606e781b841c0c0e0f0390039280e540736039e037480e380731037801ca00e300e6b0667a19c0614285661878227ac09ec07ac43ab22ccd68b4100517568fff1870a2c785a2c304207e9abd990aa80aa70413217a10ac0308c15bd30d7186f0c36586ac3ffc1fccad16459782ccd816c3ffc61a83e6a1ffe1f231fe730d342cb2d168200a2ead1ffe0ff203ba03ca80fb407ac47bb2c2b4617eabff464b017a1182e0cb345f5817d80adc842257170baa47ff83fd9145430b31739aad7d1b6485d606830b47d1b4c5e7a1ffe0b9b055f02da961548b37166d065a4360a5e8c6c34100517568b5a45ada3278091c05e85812082682cc08e687ff87c8c1fe40ff3074b81dd01e540f9a03ed03f980f588f7647e3a27ac60a03086184583fd9192e0cb2560b22e6c8c0c2ea914542b5f42eb04e8982643ffc60ba0ff6451502e6c60f20f6a462387e2909e484f0464f0327d827c10010802849e47ff8436421aa11d3025221d7914ac08e6446fa2cac08c20b1207e9a20993f148c2f041383228193e0c57420521f090da2848a04d3304a85d5a3ffc0ca20c9706592b0596092860002ff02cdc09e00b6b581c0f6a858f2e5e846589b385f5817c8659cadd9185cb47e2374143246062eae5df6aefa60830ade456da17c855b4372960042c797384bb0c604ab03602a3214a0591aaef617a28c08180ec1b055d1e361a1c4caf4346e5011f80dec24ee114e12ca157c2d6a185e0893604d2ef547ab21fa111263aea0cb48cc64a409f4a8c4e08d39744093a85d5a155808448be60add0401424702d5d76dc1005196caf7a049d237a91bd686f646f721b881b8e0dca037301b840dd406f807098386c0e200e4a039601cd80df8070c07158391c0e62073a037801ca00e30072e04132333d0cd02ff50c0483ffc1fe607da17f98ff687ff860247f943ffc5fe098091e550fff17f6a60247cd42ead1ffe2fc40c0483a5c0ee80fe607e3a16c40fdc88ff17e3812c90bd08acb05afabf3c5cd42e5e17e9211440ebca3334f0c0bf151ed48a5b13ef0ab302d321905199c8c99169c2fc71199a19040b4c8cdf457d8ab3890a031fc2d3419042824127917548bab432d23ffc0acc05621788a2d7d166e08ff02e302da9096486c14361236191b0e888b067f81a041a0c0d0b06c7036d81ae40da6036d0be7116f60b7e07f328bed5ebc0b2f058f017a10fd08af645f7103e832d23ffc198caf9517c3a289c17261f0a1ffe0a5b05c983da913d40fff07b524179187c0b1e06292b9e55cca0c2b0f590bab47ff814c9172607c243230232c1954885f4633013600b4c8aaa0bd1040147ff81238104c86e143710393830123d1e0cb4af650655236bd1b648cff0683036d85ea08da606632339c62b479e02c0419690c8c2bf1198d0baa432d2316818b632aa1756921402b7217c40be083fa0ffc87f042d88fcb83e923e590b621f221ff487e442d88fde85d5219691b1c0db606df82ef9198c861c06752b9e457d23e2a196c8cee5e8104014388a411071341005196caf32049d237a90dec86e206e501b841c940e2604132151919de522e08028fff0247020990dc2abcd03710bc8d1c9c0b5602e903fd90fdc85b1055f0fc78200a32d95e2286e206f501c44127485464247033bc104c8dc646e5aaf341b8e06e6072581c88c05410050dc20720072502099166c048e16bd07a403a083ce81e961e341e6d0401576eaf0282cb0eb685d5a24e95db02b8d1bd51aa217550d2a43408d1397452bbdd646cba99165c3aae5dda847e466f049e432d22dec16fc07e857410f56863b8433866fc32d95d4caeba17712331c5d568c96168a223f81276ad070ded2ec5576f2ed882cb0fcb82cb0edb8200a12381726082642e924394370c100512748dea437b21b881b9406e1037501c401c4c07280413215190ba48aca02c40217d2ef004d80a650bab42f421ca91cac8e574371037281b9e0dea06f98373960e42ead177e2eab174c231dc5d3e10ce066fa60541ce6873a43710371c0df00deb58390cb646638b42119dc06765a191e350bce2d1a832d21a0951b08d06030f2b5e8200a399d1cd686e206e781b841bde410208028cb64667a1cd91cde86e206e5037a80dc8410219fe0d0606c7036d81b4c42b25cb2093b437b237280e50b9fe185e0c574b1709c786178315d5cf62bda3012b2365326315e18ae857a4a4786d282cb07e485d5219691b1c0db606df84e105df41959195686365a050fff059301d7911cc84724230978487ff827a809ec0f6a4f84075e87ff8b97c1fa68b2603af21140473422a825943ffc0b240b2707e9a83d43af423bc08fc08fe047f8b23508008baa56d0ab8685c3a8a2a16f30b8b05c882e15454782a480fac8c6e032b246f02d042ea90cb48fff062d018b818bc065c03f8219590db08db24340834180d5006c006c5036980a0085a0459fa29b817168aeb05770c5785d521969183c0c1f07ef231b80cac8db24683036982e028628427b02c7844043afa1ef40f7707b92e15820022ea9098c04c80f90079296d30b5bc0b022d384595016585c0e8a72051501ee00ed007ba07b9a3a1d5b5cb7745bcc2ded16f9a13d81d5e875c475303ad91d6e8c6e054d019591b5e86d8467f81a040d7c06c002cd05a0968fa3b2c5a04066815bc0b4b5612c12790cb4851a051b83e590f708c6e405d049e432d22dec0b7c0fda43dd231b80cac91bc167f049e45d5219690bac2dd345bd816f81fb487e2454f143196df0517c5b848ecb024f2196956d88a3703a203ac91f2c87b84fce2481d0998105c509a90b487b9a1f810c6c0c2a28b9040044f5813d81cf60eaf43ae23ad91d6e8636054f0481d185406564a5c220ac1b5e86d8467f81a041ad6068806b9015c4112c440e08028b1e0f1a820992f3840fe08028bab465b23bd80fa407fe079903ef85ae48b1e08b7078d40ba8903d510101519104c8e4e4727a37280ec4979c03710371c1c5e0e56039902c9c164c093a43820383c0e20071e039b01ce81f9c87ec442d021785a6a8adb456f226dd09b885f2029828df96b7213d80ec48b2e4405040145d5a32d95900859608b7078d40ba8903d42a3220991c9c8e4f46e505e700ac006e206e381c581c5e0e560399024e915b68ade43820383c0e20071e039b01ce810b405f2169aa2ad90bd08c8704dba438c236c333e4a82196a127c84b00525824ed136e8dea43710704881ea37280dec093a449f245d15e0c78d42f380f125a350bab456da2b790be405e84871817f968f4165879fc37280b2c0b2a164021f815a460cab568fa36c90c2c782e144e0a2a163f240c47b9c9c6d5ce410051236042e0278853282ea239390dc406f85839093e4258179d968381bd80e640e6a049dab3cc32c430bc112658c20a8c871446e78394c2e94ae6d1b94b0960c70838e0dc206f80f6f84a886450aef857e20f4a59e5093e449d237a90dc406f803900392809508b3605cb05ae87271050847f8644965b229fc5986093e465b23ffc59c08b7f02e003f9d592a067e03fc2b1e40f82891e049d2ae1c2d74100517568fff1668a264c132c0f2b433f040351e668e6e563c8371c0f18870e0a1d2c961646a40350e6c8e6f473921b881b940dcf06f501b901becb0723dbe08fe09510bab465b23ffc0c6407fa433f03ff958f207c442dc0247812749730143d0bab465b23ffc592e8bcf03188332c1fd607fa564d0b284461a0ffe563c81f11123c093a46f521b881c940b930b5d0e674735a1b881b9e06e1037c037bd60e42ddc0b782c320fcd2c9342dc2c8d87ff816e07f3c3d181e24b23e09488a5320672c2c164603ffc7a3c2ea90cb4ac7805df236391b1e8cff034081b441b5c0c564338ac7c87f78b0c87e743df90f80ade20c94ac7957c310e5174f0a27579d0baa45f982fdc18ac86d146d3233fc1a0c0cfe035a0b1ac58ce8c8e1e9d049e44a38b0c857143a3a58622c3207a7210050cb48cb64645833190cd02c435626ab13812748dea437101b840e400e4a039b0333d588a05ca0413216b909022cda123c1e72196c893b46f521bd90dc40dca039b01ca0f90c17280ac42d7e196c8f7e448f024e91bd486f64371037281c94073603940333d0b940a5e05d3a2d7d161c7e2a0accade217262b89546d05295582e3aea0ca22c1f160d2af8517dc2c0f160b2c1b865b238980e500e6f02a3245082e9437cd1b942c185737093b5601893a849dab05917dcaf8621682b5e17568dea46f7a1b881b9e072a0735ab9885d5a1b851b9c86e206e78399c1caeae6217548d0a546c2342c17e665220802893e42472be482cb103d86f7aafe91b9e0c1607358cb285d5a37a91bde86e206e781ca81cd605e8460b8cb285d5236d90db88cff068301b440d901ecc18ad0c8f57c30b33207b0e6a15cda3058659420991234047e09510baa432d22ef957a48d8e43389f49824f214802066863802830294c0a00847c094908b216150baa45df219212992363e191caeb6579424fa116404580c4106e1437221b881b940dea06f9824ed127488ff048d04a884478af3844704e185d5219690a220a3305170146057580bbe46c72363d19fe06810368836b818ac8671032421e895ce42ea917e60c564368a369919fe0d0606db036c81e9c865a46470322c0cac87c009fa0f6f95bd065a85d5a39581cd405e84659217c432c42ead157c0b93056da2b79174e85f20727217a10dc41caa0ac0209a0b2c0b93570b085e104d0e4a43710dea8fcc824f91726170c4247024683e3812a21726a36a10d60986124d0fff3f372b5f465bab77879dab6c93898baa85d52315d42840da64683036c819568bf70b7ba42d13bd41d041e7cad760c2c331a526a0bdf53bd27ec50ca40c6705398299c0a6c266c19d526af4d7306dc198d0baa432d2ac090c1c0c1e060f818400f2c0ff705d702ecc1974065e07fd2314d19ec06d14369236990da88cff0340834181a160cfe068901a501a6e06a206a5035480d6206d606d581ad01b640d1b1596a80315662924b085a03c294a883afa0ad8ab2e14138ebe95928400820023ddd13e62b0602b622b5d561c2b224ba507af1105e235a08008ebe45970ac5d56322b1a44278214c4ed426b89d9c289c14a4ac3e1ed6a11e4525084ed0a500a5b07c32289c2220157a08008aba020522a7c18ec0654432b2289c325442d01d7c8b2e100e1f7385d521969519c0f4e467b0a5595350aac746db21b711b748cff068301a101a1e069a069f835981b3406d106d5036bc0d0406c8034f03159249610b4156f82ef94d5e85ec0513819510ce2982208008baa432d21758558405fa05f982b4d19568654420b0289c19a40c7642052133851ac084614e9a225d12a429b7478902cb8b9a42ea9543e85d615150aac955fc28a8555e93a221690baa432d2aad117e6061c0663233480ca88daf467f833f9559ca36021683aae119e2aaf07892a868200212791754865a451509c6d3ec693a213bd27d88196e0cd20617033fc3d5e0656434a035281aa40c56436c236cd0bf40bf605f981a040d080d360354035a815a6841602052266c08481efd4fec213e908f8050c452984a4820022ea90cb4aa6a151c23238144e271b4fb1a4e881956a77a465b833fc1b669eaf06a5035480d080c5644f9835a80bf40bf6050ba2b4d0848041608150400432d243641876282e062b21b450da48da6467f81a041a0c0d3a03510362c1b2e0dbf06cd836ac1b642a4646170331919160a5706752a93015a68bfb420b1fbe824f22ea91ffe0bfa0ffd212e02e442ea90cb484da151ea334818ec86184fa922fe946b42ea90ca8865642fe0299c27641969545c861c0663219a0185c0b2e14d703d28423c3cda51b0124b05970a7cc77d410010ab80c3a14170315915a686d1420b033fc4a7e8d6b2165040045d52a824505c28d8062b21b450da48cff034081af81b1c06c005df22f680bd80ad34425816680814882a02d007a185d521969186e07a154f921850185405ec0663219c4187c065446d7a33fc19fc124b085a03be90f408b2a0755a83f40b7094da08008baa432d22ef91b1c8d8f43642364d19fe068106830342c1acc0d7f06d7834cc0d640d2b06850492c216829ce45670212c0814882a14eb099bc6634196919a40cd60b4320f4430c252040a6c09b609c30400424f2196915a68416054d01029108c084702120a598198ca0f4433a0339c14e60a270515025cc0948895214dba2cb94b2c3aa80ec20ebf03aa23abd0eb08eb74595016e0b9ec1ed90f888f5b47bda296c148e84ee50f6299a14c907a185d5219690bf40bf3030e02b5d198c8d6a466901a101b6619521b6c86dc467f834181acc06d10364091bc62b42ea90cb4a986056ba35991ad4a82e467f81a101b1c0db314930bbe820022ea952fc8abb02fd0a0b851b018c50ad9040045d522ef91b1c8d93467f8342c1a2c0d660368836bc1a14056c462b22a68153e040a44230213c52c28b2e14b3083d11456a59650d0196a41e88a27051503c48b9a47b2d14e60a2b0513811a80ec20ebf03aa21d611d6e8b2a2e1f0baa54728315d0da286d246d3233fc0d020d06034a034c81ad606be06c5836381b2e0db606df835c80d800d8a06cb036f80d680db2149b015b1527028c9546911c38ba509158f5e41e8508008baa432d2a44815a68a9a054f82a780ae0040a45df2211c0848084a14912187017e60cc6431a0654824f219691ffe0bfb529f8322c198ca14245c7818d014e60a67029b0336912e60b8609490400424f22ea90cb48fff05670212c081484140415020ac51f00bbe42fd0157017ee057102cd032ad0af40b3e4feb8299c17168cc6449f910286358bdf824f27ee509c889b64537829980a420c3e02522999019d4859a09f925e6d08b80c9344b9a1420ffd433f90d048cff068301b4439c0315e199e8c87236d049e44ad825582d0c2cb840382e9e19fca85f0d050616054d02b4d4c54a0ba080096f74a4922aecc62c2cdc48ea282514400a0c10800849e45d5219691ffe0cf6062ba5bdd292486d143692369919fe06810683033f81a240d1f034a034c81a7406a206c5836380dac0d1e034c01a801b140dab06d90a244177c8bde05ed82a6c0aa0145f432a2102914e60a67029b028ac14540a2704290214c109e08fa127d819290b881ffa0339026d927ec100117548abb05fb8102919569ffb0417820c810660a730533814d814560a27027201369331c309c50b62830467b0a1d51754861405ed017b00ad8a5c9505d0baa432d22ef91b1c86c8467f834180da20daa06d781b7018aca865465b87d8d144e984e0cb48cc6507a219c414540c760ca90cff068301b440db8a0a21754865a42eb0a1010c4c061c05f9817e815ae8d6646b5233fc0d080db606d98331919a40c2e030b019500f5c87ec47fd83ff80ec48b32022927e685d521969505c0ad745fb8a0c119ec0c564369236990d020d0606d5836c80ca89ffb4ad10f331413876286b321ad119fe0d0606db036982f82315a165c201c402f26a613bd03ccc1ff60ffe03b12a0652f8286dc468301a093d24105020549f34502c27a718af0c2714012a02418ac86d1467f833f824960f0f42dd087f1166425430fd90baa432d217e80c380cc6529ba85293f3c2ea94ff007ec4615030bc177c8d9346858342824969e0217548b3213e9a33fc0da20c5653f328024177c948106c9a3db91a162134068501751249605ba1e1f093e4473237791bbe86f143710371c0dcc06f8039b01bf00e380e5202c022e990ba885cc05a305d6825442ea919fc0d8e092582ef918568bda1754866813d489f1d0c28193f4eff040045d52196918ae86d143692369919fe06810683033f81b1c0d7206cb01ad024960bbe4787a16e843f88b3203f622a6c15a6884b02052105010560af746698bdf93be031590da28cff067f0492c1e1e85ba059721fc820029e61159c084b02ae010290ae204140af504004569a10580814842404238212817f68c9253c3013b834cc850944db08501138e89fb05778cda824f2294c14a404a444db011284e3c2cb917b430b80c2c254e45ed0c3b12540f6e820022ea90cb48cf6138d217582744271b465b87d883ec68cff034a034e80d4406ac06b581ae81b16275642fd02fcc195686d846d9236cd0d020d06034201ac01b4c0d6a062ba2b4d0c2c04160aa50400424f22ea90cb48c564369236991b4e8681068301a100d100d36035001ac01ae406b406d9035781956865645fb817f0191c0cd206350334c15a6841602a921029099c08471393a9cc12040a1404225155d824f2136813b40a5a449f825c8112c058602b88af6824f23ffc14f484ee10a009c7415ec857142c3225a85c94127912a6225a26e0850e1754865a535789ae5196e1f5f138802ef941e81f491b1d040045d52517c4e0285ec032b236bd1b66a3b8067f81a100d620d6a0569a212c2af410011754865a462ba4d340da286d246d32369d19fe0681068301a101a240d37069d01a880d620d6b035d036380d400d5706b9036280d680db206af084b015a68cab432b2212c0ce206720323017b80814855e44d7010504d8ca6c9057b815c01616a6ce4fa925288292c852109b5049e44db022e93f72093f148d049e47ff812b85c5412791ffe0a7a4b1801368221a26bb0585a15c115ee84aa1715049e425a08ba85d521969198c9f63467f836383f620bbe432b2471483042ea91b6c86dc467f834180da20daf036404a6c62bc29cc0a740a67029b091c04aa88a2a051383aad08008baa53298315d0da286d246d3233fc0d020d0606890347c0d280d32069d01a880d620d6b06c5836381b7e06980350035c81b140d9606d581ad01b642548420101050082c082a04158139015a684da133182ef917be8c67032907ec54cd80cea430f055e881b2461049d412791ffe26640252225790b88857a42c1057185c7055e824f22ea90cb48fff02eb0157017ee140d048b0195108bc0c764669832dc12bc0b8f49f9040045d521969184e263d420b02f684a6a8d6646b3a1ad119fe06810683036381b6c06b006d302ef90aa48c56430b2457832d29861185406161312298a818ac86d143692369919fe06810683036d81b560db20663231d8191619521754865a42fd0187015a69893198d0baa432d28e24177c8cc646c7233fc0da20daa06d78315918ec97064b06a60451dc030e80c3c0baa432d29820177c8d8f436421a041a0c0dae036e019292d942ea90c2805ec0a6686548200224f91754865a4597097010bac061402f6030ac4b9225484569a10084b9e0cc646dba36e90d020684068981a701a8c0d9f034f026b80c4084da04e78275d291288ae04b3011c91bbc8ddf4378a1b881b8e06e6037c01c100e0c0e52025423c4822ba05d442dd03c2c1df684dc052584e6832d219c40ca88daf467f81ac42af419691acc8d6a467f81a101b6c0db30663219c432a42ea90cb4a5b10569a35991ad48cff0342036381b6c0db305df22fcc0c38125d0ca9040045d522adc109605fa05df236391b1e86c8467f81a041a0c0d3f06b3036684914869c06a30367c1a7606dc020a020ac135c25884c998136813ae88ae0239237790de286e2037301c780e6c0e5202ea216e81e1c0f0b21c3065a44db0188109c20cb70c31040045d52196918ac86d143692369919fe0681068301ac41ad606ba06c7036d81b5606b406d9015c04a908ad34201095944ace0bbe45fb8195119a431da175485d60abd0baa432d21570177c861402f6033190ca886720585a3be9115c05ba03d022cc80ba897b808e50f3307fd83ff80ec48f0f42dd254d859907ec859707fb842980f8a428907be929a83ccc0ec48f0f42dd2537861782cb9154430e80c3c91da08008c564368a33fc19fc06ba02052211c58542cb8403817520800849e45d5219691ffe0a2a05138922919fe0cfe034a034c81a7406a206b581ae81b160d8e06cb81b581b6c040a44230212c08480847042502b4d0a9824e5062b213b80da48da644db01a041a0c0d1e069b01ac01b140dbe06d9023e849d2099a127ca175815360bda05ed8195149f60cc642e2019c8277a09730949065a465b864a824f22ea90cb48fff05df2154917f686520645833190c2c0cda45c382b9c09488b0a215b24e602a921338fa7493905d54938877d42f6817bc7d22093c8baa432d216e8492a8bee02eb030ec17e6061c061d026d8198c85710fea019a0094889521265233480c2c065442a9251cc36c4315d0da48da64340834181a6c06a00358035c81b6404ce02a9219513b6c0b87063302bd911160f4a125a21d85165c44ae4962848212548f5e849f224ed1bd486e2037c012a11e24233b494f0eaf4597211e8200a2ead12768dea46f5a1bd90dc40dc706e501b840e540dd2070f83898104c85e842a32478421142ea90cb48bbe45ed02f6c18ae8da64683036c80ca886710c95040045d5219691a1c0d5f0368836a81b5e0436462ba315910960ad345ed015490c2c0c76032a219c417e62389198d11d711d8091b048968efa45158f4e85d5215b131ce2b5e093c8cf6029d014f02f828f0f46db21b711b76a14a4435833fc1a0c0d0b11e4834580d20068206970547088b42ef90c38331a08008baa42b622b5d209e082f05df223590bf40d1b4a530c56921083c3d478284341221a33fc0d28174a487f0d66036887d8c209e850e1754865a46c7090bc0ad886b446b5234180d080da606d98315919568656433882fccfd8c10011754945f041782ef911ac868c468da34181a1606b4036a02b5d0bf4315a0800849e45d521969130c086b11e487af018ae8c5651fa0900519fe0cfe0356036381b6c18fa4205224fc48088bda0a0c02ef915ae861c035a2331914b47c2e080091dc4213120e8200212791a2c069006b308f7908d488d64495a2b5d12de084f04ab10b785d528fa40ad88ad745ed017e8283023d14d54033fc1abe154a1acc86b446b5233fc1a0c0684067f063e90d180d260e7988d6824f2343c1a2c069006ad0359811ac892b453d215b109c0095602bc089b820022ea919fc0d8e020522ef912260bda241d146402b6235990d688cff0683063e90d1841aa1754865a4f6187af00cac8c57462b233480bd883d21b5e8db2467f834181b1c0db606d308c6062b424f9175685ba119c08e7d179e07b651d3012a114be8d22080286f846f9a1b881b940dea0372105491cc03c484732a30b46e501ca0b9ac462c49f41005127ca344424088e09467604a8437c237cd0dc40dca06f501b9012748f1246b10baa46db21b7119fe0d06036881b208b3c1005127c8bab51ab812a10df08df246f9a1be91bec86e206e3837280dcc0dcf06f501c440e1006e40705039c81274854651ad28d95132604ca027822c484efc100517568cb6441327c39085c085a03090277d136e85263e7b040143c50123841348d200f14230b46e501c0012340b960200a24e9097c8dea446510af9185a37280e508ce61234093a437b23728f97c24f912768dea437b21b881b9406f8039408ce4254424f912f67b6e0b98174a11fe093b437b237280e50602608028bab4625020990bd089f6060d88ca40a6489b2143f04d8042fa27786054100517568b4b45a522fac463a04b2441f015f0559c32d90cdc0524190d0bbe430e0c5685d5219690c3c0c3a0663241805df424f94616462e2f7e393a14663d3a155e2d2a1756a305196d0401437201bd81274893b448b9051862f818c032c41961196485f10c890cb6464b033ac1366279a4304331a127c895f049da175122801bda45508544029f0150045920f330787a1eb91f7e0518116708b8108a008e646efa1bc51b8e06e6037e039480ba88936096522db449905cb8434093f3279b093e481b237280dc80de7037b08ab8080284724f1902099121c085a126f05ba081b237280dc811b543410a33077da1e000ef8223945790bab465b2333d172e1f8a43108311c87cc108057f48ae82e5c8682127c8dde4378a1b880dcc06f80729012a1127c93cd44bb8ba682b9058c86ef21bc50dc406e6037c03948fad42ead196ca29b11422317c0c600f0e47ff219f80b781036432c23728735424f917568bcb02f303fed1e16867e02de040d91b9406e4037b024e912769f025101037790de286e2037301be01ca41e560951093e51278897c44f6878047dfa3eb90cfc226144b3226c433f040351e1e87f2439b239bd0b7406e206e505e751bbc0dea037207c0849d489a01e1e87f242dd21fc9130840f51b9406e4037b0855c77d4371cf9242dcc0b783c1a127c8f33479321df10cfc05ba081ea5e751b9408ff037b046d422e8093a4239212e825441005166e2187111fa10301e66877c433f016f0207a979d46e5088081bce090e4f441a7a910803c3d1df68780033f088b908a008e64378a1b981ca4657a15940c461635040142308231c3cd4209a0802893e5110015190e228e27437101b980dc206f80378812a108e49e322035093e510c212f012f604724378a1b981ca42e9a127c9e21025421be10dc40dde43410b6f03270b5e849f288011f7e867e02de040f522dc179d46e5015190dec093a44bb0462d127c895f401b21f703d7219f80b78103d4bcea37280dc806f642ad0401449f28799201a87364737a39c90dc40dca06e7837780dc80df60239223993c640450203721df4228023990de286e60729016e02ea41005127c8cb650ce216f0436a21bf0239278c843960ccf50e881519429e1c46127c8cb6425e033bc0950a0000df1093e439b239c90dc40dcf0388837d80a8c84bc09510cb650938452d09dc24f9196c8dde4378a1b880dcc06f8039b0389c3edc12a2127c8bab465b23128198e219d0b97086811bbc86e2037c038cc0e3c0e5f0254215c83e7005cc046302c6d3e7e1632080284724f19141b85732190849f240f52f3a9e8806e5012a13c4206f6037c224e90dc40dde3e05093e48af8239922820dde437101be0095085cc174d054210c083ccc0f5c8fbf42a9061618af0b6f081ea84c423060dca06f381bd80e42072610b6085d00f000b3642cb0401449f25e7542ae84b0040d03d49148e243a0802840c0789a1df114960a470487179d8200a32d942ae0efb42930292c199e9157064b8172808e49e3202d72216841345e75127491b53e05052642a50c330bd10cb64ff38807108141b880dc206f82037048202dd179d86db21b7119fe0d0606b301a0824962b5e41e8315a19ec1eaf18af0400424f2139109c48440136d1f3802a3264911c4e84600373201889c98d668727240d5087c42c439d445cc39b41e0516e43c1a42542eaa421e175217549f794607818185df47ef476341cd91cde8e724371037281b9e0dde0372037d8f844231c08e48dde4378a1b880dcc0736072904035081c26d84e3c100128f2892a4fa3211e8bde439391ca486e2037301be00de27c2225323d3e0a3c29ea093c8a660295014b106a432d9199e8b97174d0b9706238b1b85270cdf8200a2ead132604ca03c52231c08e49e9809e3045111cd0baa432d283a4198c8db6436e233fc1a0c0daf036407b30655c2ea90cb4861c033882ef93ff232ae0b84336a1a9406a8035720d9832d21a881b6c0cc6461f0295c4edc127924d80a7a45290295809f404a44479050085d5219692df8a0b742eb018d84058928e032b230fc24d80daf46d9233fc1a0c0db6035703698198c8c52452b8526414f492a5451f81170a4b43ffc29022085032b232ad409c8c6e067f834381a5e0d5a035e01b101b3406d1062b231494148152a40e1040045d5219691ffe0b1f030c21710147c20890663236dd0db88dbb4340834181a160d760364034b8177c926c05fb855913f2e1fa3447901090493c295c19160a7a4947126c832d236bd0db08db25025a33fc0d020d06034a036d81b3606ae06d3049b0198c8c5646292295c163e0a7a451f0618820022ea90cb496fc502d833191b6e86dc46dd21a041a0c06840689835180d90069e05df213680bf813af442393b3852b87de51916064606c7a1b21251c06810683049b01a8c0d3b0fd6104b832d236381b6c7e6a093c8baa432d23ffc1b5e8db2467f834181a240d3a0351036381b6c0dbf06bd03698177c8cc6462b2314914ae0c8b02ca230bc19d484da0a3ea5c2c097022ee0cac9f100a01065a47ff818d80cac8daf46d9233fc1a0c0db606bd03698198c905e461f016511854314a1ca4a0154373011840de211ca172605b6174f0e4e472921b880dcc06f1023922399118c5e12236a239a1ff48a2a3ff117560cb50c2b0615115f847325dc11bbc891b023081b880dd45de20dc40e4e174d0401444f81144bc2c28a8655c5f4832d446ec6c742ea90cb48c1e060f83fe91fbc87e4467b0182418dc4f4e0802979d481ea372820768816041d9770849f21cd91cde8e724371037281b9e0dde0372037d808e49ee62039049e432d228dc27d431a8281418d02d04127912ce4e0a1ffe42b617548d27493b2342c17e606da19570fff02bb0b8b85d5219690d2086924693a33fc1a0c0d0b06c7036980db41f96195711b53ea7084a08150400424f211d011d4249e1856271a0d208d27467f8342c3f6286da3ee9184e198d0baa432d236381b6c7dea0c8c7e0a08008baa45df2363d0d02069c04d5a26b9109456660800849e4205221b90882088602c80b0a831b1f1282ae05c88fbc8cc685d3a439437c47e14200419c41916129a18a50baa432d2334818ce1ecc18a5079c428b0f3782db02db83f0c32d90e6c073c3e63103649e71f3c823c02579082824ae1754865a4695a34b91a0c0d0b0364036ec243a2efa175486564655a18d819162efa0c8c32ae17262e9a196c8e26073787cc02a34333d0a62151a0cb486944697233fc1a1606d106d7836ec2688315a3e5c196a0cb48cd70335145c832d233980ce80cab48e28c56883a0ba7849f245d009508a5f08b89e818f3f8ba78fa68401832d21a881b6c7bea1b6c331a185e7d2208e488e6423016d186db251e862b4315d2c5c138a093c8daf4a3ca33fc11e467c619fe0d1608d506020c4904612da30c47199f04014239278c808c0209a14be046202a3279f0239429e919568ce614b50678199f0526199f04662ee906d106d78315d19a4195a0da2315e14ac7be218ae86564655a19c492ec1bf0259432d9149c17a40ba508ef047f03c5914547c4e080285b808c18209908fc5e76159404d80465885f852385468637019590a0286d8434086a88200a10b810b4279a1a0c0cd703570a7a8200a24f908e488e6423001188bc04100508e488e6442d020ec413428a818d4052013ff0cc6461f10cb832d222cc098009d743512351919fe06810687834580da20db70469a315d20bc0cc646170185844dc1005165c0472447321184089c209a115c234e0802893a449da245c815c24f912ec093a437b237280e50174a093c86d14369233fc0d0206940350012910890404a17e62efa1754865a4655a19590ce20bf30ba3817b0f58c10011b5e8db246d9a33fc1a0c06843d4704004368a36990da88cff06830342c19fc0694035a0346cf4fc331921ea2efa0cb486d146d3233fc1a0c0db606d90471066342099122e0464097d0466097d0cfe034a01a301ad4040a485a05d2815ae884f08d50daf490c8db288960dde886701910899479a408029e55026e078dc3cc21e5a437101ca83ccc09cb44e5220f8f3c424f9207a8dca037b024e912ee097605d3a15191ca68dcf0e2905423ce90e27437306f187a7228a879bc2ead15be9e3f02f805e882a2040350e6c8738437101b981bd40e0b0705024ed09b878de0e0c8dc7072797358200a2ead133e04210f1f85e8849f238bd0e308dca037301ca01bdc795e127c8dea0727024dd12ee2e9e22e61c120f3c07a6049f278bc2316840145d5a229808fc1e3a0f1da1b880e08072a026e02729133e042102f4278f03c688bab456da2ffc56fc4608717c37dc25941c191b8e0e4f0ba91e31080313a2249111730dc30f3f48eb8eab844f08e6841d820fc4e5410053c420826444f023991bbc86e23c4f04f80f35093e437c05e10095088e6423f13f7849f21b850dc886e206e5037781be608e6422804a8830491d3827c0eab824f219690a3407d2467b0a7a832886590351884f60f05069e8d2b4459462bc1244130c0f4b3c050400424f233f80d28189d0815079c451303ce81d9607413bf50e2f46e501ca0cac41e2039d08a660535829480a540a530ed8a73780f3c0401424f224f90f440f120e4301e903a541ddc441382238104c88d64372234591b940cff06f981a50281212a2093c8baa432d276d512261d3f42eb0771d19fe069406a5035481b6c04a444f98331908900a174617023590bf06272093c865a468b01a681a7e08d642670112009488696469721a101a16069e06dd826d8198c8c2e09c504004205242dd32b633fa08029ced0e7a876a110d61ab2079fa209916ec65ce0f3c1c860200a1279127c87a20e950764d104e0826437226ac91b940df302542254809488d2b468301b20315e6aaa08008baa432d275e408148cfe434021a091a148cff0340834181a160d1603688344c0db80d93023523319117c9cd24c578315920c00c3a177d049e449f22ea9175689130e9fa2fb83ab48cff034a035281aa404a444f982548142e84a8464502fcc0bf006f846f9a31590dc40dca0a91a399c1cac05b002f4218f832c412790cb48d0f068b01a380d2006b8046b211a9125484924459025580948889b447da1a591a5c8b3a02ce01a101a160d6e06dd815c4198c861615e5049e4e97a33fc1a2c0690046b2124912ac04a44695234ad0d020d0606a9836b80d4c74b21a940d52036b027cc0c90285e0800849e45d521969141c1d0a0e7c221381354046a468b2345d0d188d1b467f81a041a0c0d0b034a036381b6c0dbe034901b5009488bbe46632124920c086140256017a866d410010802849e449f2209c104c86e446e5037cc09508952025221a5119fe0d16034802359105c124a17549bf845f91adb8200a716c5d5c1001093c906a04ab010291226124a0802893e43cb03dad35983d6a39a287a203d21ce3846b21120c60c1e7839be18c439a506dc2f830b2739a5086b39a50baa432d22f4c17ac062a461f030fc198c8571033610458339097387891c85832d21e881e2407a40e4301e783944886b04338484508620cfe434021a091a0e8cff0340834180d080d5a036601b440d380d5306d701b701a9c17c104f9829e9395a1adb062ba31590a148cd726870baa432d272900a1485f80324218290ce20bd30c550baa45f904d68200a717938dc0826441386cd539209c8442240148411ac8d16468d233fc0d080db606af05f0453d4100117549adb44d50213808d48d164c4e233fc18564752164e1a901e7f0400424f22ea90cb49b3545f906fe11226084e02352345919fe06940699035281aa406d60252227cc12e68a1643390648849f21b850dc886e206e5039381be61958025423cfd12a40b270d89262bd230685b031b5040145d5a7155132404ca04cb010300f149abf1e270401449f26f75388a8827041321b913564918346e5062bd164e05b006f9812a112a4636a0800849e45d52196937e68bf20dfc2244c109c1c260235234591a2e868c468d233fc0d020d060342035281aa406d606db0355c0d240d5e04f985f0409248a7a4e050a16824f21969164c0591062786ffd19fe06940699035281aa40d8b036b027cc142c9c0704692345d0d188d1a4340834180d080d5703490357809248a7a44ab82919196e1922093c865a47ff870000948897343390b8f8dbc849e824f2343c1a2c0d5a0469229e912b4226e0800840a426b21a010d021a7208009b35459301644189e1be80205233f919fe0d1606ad1bc2824f2244c33728cff0687834580d200d5a0249229e912ae6f1e080084014da922c9c164c05910d5902099104e1bac0cbf012791a1e0d160348035680d821bc24489824a909249bc4044d82349115e6ca61ffe08f30b690400424f210290d0086824683a1a041a0c068406898354c1a5606dc06a705f0413e60a7a4284a2448117c04a444ad08d2820022ea90cb49b950205233f90d008682467f81a041a0c0d5a06cd01b440d3806dc026b25f040bac0bf6053d2314919ae18620800849e4489826a8109c1b89467f8343c1a2c069004692656424941279175486940699035281aa40d8e06cf036d813e60bbe4be08285936d208d24dbaa256812ac0a7a490d8492824f21969113684a44344225cd0d0206720369033190c40061418a5049e468ba1a311a348681068301a101a3c0d3606ab836580d240d5e04cd024a909248a7a44ab823ed148c8b3b059d018505efc100108028baa432d26c4835640826441386cd535b6884e0489826a808d48d16468da33fc1a160d4a06a9036381b6c06d404f982ef92f820a16483004d0c62b41279365089130cdca33fc1a2c0690046b211a9092488af04ab0671425241001093c840a467f21a010d048d07467f81a041a0c0684068b035681aa606dc06a7023592f8209f3053d2142512b466020802893e4d842209c104c86e446e5037cc0950895235550400424f26bac35ec8912048981029216e8cfe4341233fc1a0c0d1606ad01b7011ac97c104ad0a7a824f266e519fe0d16034701a4011ac892a4249216c812ac23ee08008baa4d6da214c109c09aa0235234590d18989c467f834181b1c06b405df22f682b5410011754840a467f21a010d048cff0340834180da2069c036e013592f820bf618ad09ee02a3255b00e2286e2037081be01c2608264254227dc133c0906140d093e44f7015192ad807124be6a281d1b8e0c7e06f301c181216895f139506e1437101c441c9c05464cac01ec913dc3d4e322a85b0207b040045d526a5411ac888f0205233f90d048d0a467f834181a1606d1036e0364c2f82459e0e288dcf0729995885d52345931388cff061511d48200a2dd823061973104d093e4d3e015192ad807114713a1b880dcc06f80378812a13294893e475525f3512be239a09e81a6233fb0401449f22ead196c899204cb01df10b7817d9025421be11bec86e206e78385c1c9c0e720503a2e9d18f45e9208008cfe0cdca109020541d040f100ecb07a581e71336c87a203cf03ce81e240a520d2983be933ec85bc32e70491051306889104e0400432d23aad0f4804f803cd268b43464842404d3066a4108e05094cdca27cd19fe0d4b4353235680d020d0606a3034ac0db81022093605f04198c852214f504004205221b919fc8cff1a1d0baa44330492d328e9995468522b48134e0d0b0cda2364cca5c1005127c88264370a1b911b9686e206e501b980e020e170727037cc1c2c19580254227dc1e7e895204350219824969947485ba33f90ad0097f0489033fc0d2009274477828190a08863e0755a13e0268c100533e00f12041321b911b940b6f207b0401477d216f023060f12104d06940949040142060209c1e74074103c403b2c1e96079c4cdb21e880f3c0a520cf0a2898cefc65cd0b783bea32e685b005b9867503d0c67600eac89ee1d5d09ef027c0f4f83aa227bc3bf4100133a019c94cdf99b582002244c1224040a485ba33f90982657633728cff0348065dd1a548d2b4340834181aa606a6336f0cfe4341233fc1a0c06900695938586a50354813e6142632683aae134c102a0cb48cfe4341233fc1a0c0d5a0368834ac0db8126c0be0995386a92669919fe356a093c865a46a9a1aa90d020d060695036dc1a8e126c0be0829e90a420522025223319116e408a0800840a467f21a010d048d07467f81a041a0c068406ad0354c1a5606dc06a7049b02f8209f3053d214250a420912216f195008010cff067f035281aa4040a44f98244c284c1251125488f304bf9073849f240f50ba88dca07272393d0e1406e206e3827dc0df006fc0bbf012a1120c12ca127c9954025421be10dc40e4e05b785d4867f823ccb7b433fc0890613212ac226e16ec1752182c0c170bd1063e0bd10b6f312b0a7a46292148891bc33f82e14102a167c85a046698b8b86158bbe8c920eab86858364c5df43b2c0e820baa4c9ea1820181c0efa43d202ef9208e492e1df4886a043301d041d568f1203d1064912a3409ef1e6d065a46c721b2119fe0d06036881b7020bc164c22030baa432d23078183e18aa11ec0a9f2f7705464388a389d0dc406e60bc201bc447341a41239062be08008fff0447820bc105c0b8b0b430400424f22ea9130c18fa467f834580d1c069006b301b44238488d642b622b5d109e082f085ba25ac08b409264495223ed0a740a9e062b217e885fc127917548cfe034a036381b6c04a44be0863950d188d1b4c4e234181a1606b4036a015b115ae8c5645ed017e85df41001093c91c2446b222bc12d6040a4417820b80ad89209124d0400424f236390d908d93467f834181a160d160348034ac1a14174a0252211a911ac896b045781029105c09261df50a9f081511d34c4818af859507e082352235920d80458044710b7824f2196921aa04a44836234591a36989c467f8342c185c0db6036a10fe85d521820181c2efa08008d8e46c9a33fc1a160d160685011a911ac845823c50c2f044982359138c984d1a2f08af09490d16468da33fc1a160db6036a17ff863d0cdf8c02a3cf8c43c4dc46b342ca87d5c1168235436390d908d93467f834181a160d1606958342884ec60d008028bab465b261d91324099304cb0601d1b940728073781749301c86e2070b8602c503c1005196c98644733a1cd11cd486e206e3837280dc20736037e01c300e50082642e922418301a12ca196c85960c2e8196119648c7a063f185385d5a31281936183c42f4231e80e548cb343710396860d461291b9407280737845882e9442d436e41a043504345846b451e834a42ead196c8721039303958166c05e845ff82d690b940ccf439b21b881c9c602617568cb643260326c199e85e84737a372872b42ead0bc4063e0c17019610c98609608028e67439a21b881b8e06e1038602099120c600608028bab465b232cd219c0be60c0a82099120c0a0b470ba38690dc40dca039b039d89f0c32d90dc286e44371037281ce60e6f27c30e1b300d041e0505a31e88b142cd85ad42e4c2e942ca83c8c38780c9c143a2f920f3e0bf821930bff41340505c122049545f0462bc2ead207a85d446e5039391cac0e6a0371019611964873c031f017a10b944606196c903d42ea25f891b940e4e4727a18f81cd406e206e3843380e6c073a27c30cb6481ea17511b940e4e489921b8818f40736199f077c447f024ed2f9a90b01bd705bc05bb07818351036d82044331a1b940e6f199f040145d5a2648132c281a08028bab44c9826580c9c050e48c10e1e88c10e56832d233cc850c1b880e3c16322d50333e0910102a0ad8920912570aba081516e40de30c4a038e03978bc4c114457f440f515b68dca1c5f16d00f630cb6437c237d90dc40dcf0388839381ce4054645d3a29280b94333e19fe0d0606db03698198c8c2e18af093b48c2103d87ff81b450da48cff0340835ac1a6c06a006b9036280ae20af642bd2440c1534054e05c521338810430d82bf436d909c88cff1a7f172e104d0401449f21b840df00826422704a88200a37180e180826420f020ec503426c81594217e0c800c3219bf093e46f981c0022d012a20802893e4473237791bbe86f143710371c0dcc06e1037c037f80e6c06fc072902099201a175b0254214b809184f1e08fc0cb6425922e99149c458a17be86ca46cb233fc0d020db6036912388b0f0baa821e0f3f85bb816e83f0c2c98755c1279098404c00949065a4669018d018ae87e14593875c87c981f811d6e8b27213b093e4818a37281be607280737812a1201a05cc174f0f4607a501d080f4c5ca21bd486e21c37093e4370a1b910dc40dca06ef101e8200a24f91e7c171b4475811d81d8e8ed3476922e4c0a2c05b80834049c8200a3be90f388f37428b016e01726091e0834053bc09389143127505b805c98247820d024ea2e04100208008baa432d21a881b1c0bbe485001840281c276e1754865a460f0307c629416583e441e88b68410011254892b4a0c96db88b58c578348092b85b902aac56dc2db8157c0b5f47252392d0dc40dc70727039b883141005107408264370a1b881bac10fa0dcc394a1ffe0da6436a234181a1606b406bd96da85fd13b38a08040a856b05948200a1cd91cde86e206e5037780dc808e6444f88268b4ea261814d416a703a096c3832d251f519fe0daf032b23348a41c175121cc333e1754926c434a234ad1a5c8cff06830342c0da20daf0364036ec195686564b59a2eb8954c2ea90cb496aa460f03348198c8c8b03cf0bbe85cb04a8862921e7885041b8839b410011754898e04c781d00101613c54936230fc21f634aa08008baa4b4b2201c10160bb205db956d85d5219692ce616770b41059b5183e061005d702ecc18a495d94368a369919fe0d060349024a9125684782b570400424f211040884074c0403020282a30156d461d847189d7c2ea90cb48c1e03a0966d820022ea90808040602ec02ed8aabc1001093c92780495224ad2c84847804790255812ae15180aeca30ec2744040a421402148084c143546458592d2ca88cff0351059404ed419691b5e065646691529832d234e81b6c04da46170cc689bfa314919fe06d2435101a0413b48d36026716348200219692bf0961a0b168559028100cc64ad22319c2ab8882e020c056c01a740d8e026d2428009c88c52482606a082002127917548a6609ff04f7c26f4134d0252253c812d609120205220c829b0148105df2314928f4363a0cb494990b072335c137c127f469d233fc1aac0daf0523213f832b412791754865a4ab2057c519fe0694069d01a881b1c0dbf025221369177c90a0052b025ac12dc0c2e0277233190bf833aa2b9c95eb0ab2057c519fe15ab430a15d8832d235681b5e0a7a432b2295c92ec10011754865a466b8576119fe0daa06d78195909fc05ec063b2520411ec15d949d104ebd084c102a2b3254f6093c8baa432d21a501b6c15ab4252233190bac096b255b0400424f22ea92b6e93df02522122012d60912094b056f519fe0cfe0ad5a10290bac083229d3065a46d784dfc19568656433514cd832d2559028100cc64ad22319c2b568cff06ad04dfc14f48a56292d049e434a01a881b1c04a44850029589b3c19591b5e86d846d9233fc0d020d06034a036f80d5c13b814f5040045d521969101604060ac323078183e065e062921b451b4c8cff068301b580d240db2049525064655c100117548bbe493c036391b1e892a467f81a04085009130213036bc1a8c0dae081113cb832d219591b5e86d8467f81a041b6c0dbe066d0cc683c41557870ba1c310dc40dc7037c01cd80e24106f2799049e46db236ed19fe0d0b06ad034b8a9642958252419690c68066a0635054cc47dc1001093c8baa432d254f9101e0441022101d3009400bbe493c04ab41b1c86c84495a33fc1a0c068e06d781b700cac8cc6431a031a847dc1e7808008baa432d2102919fc9248467f83078183e06d118a5049e43472347919fe0681034a0356c09488a5614f50c2f0b29069006d5024ad11e608f218ed0aa62985049e46d321b511a0c0d0b03490346c1256895611ad0400486c840a85d521758175c0baf02ec02ec828e407a2092e049201254892b4a7a21001093c880a0489853c912ae14fa032b236bd0db08db2467f81a041a0c0db606df01ab8929c2ea918ce05ec0a5f05020299a32ae0800874108150400440501220a4b41b850dc886e206e5039381cde418a093c8baa432d249701254892b423c0525914ac096b0489053610bd806140a4c81959255a4dce29908c670a5f032ad299a8c3e062921b4519fe0d37035112ab832d233190c948db743408dae820021959297086da420c0342ca4841699283c8e464825106f86d7a36c919fe0d0606db03698954c195917be86d843408d9685d5a2a9821d205d0472721ca10dc40dca072501ca81c5e0b5f42f422ff856d4342c36a43ffc1fcc85960fc5049e432d2128414ac045c09558cc687ff83a3916663a5e175485ec061593fb824f24a38252416481854056c48b50c578693892b83408d7282c804a4122d415b20ac82d7e0a4812ca13ae84ec461f88bb8347036bc254e195a290213af254b065a461f0428121ea331a0d440d8e085009db867f86d186d7a1b6919fe0d0b034a0349ca32c1a0435841001093c8408023a023a809440946077581de09c9433fc0d2849b224d212760936092b8200220c8105e092b48df88d685d522f6c17b4065648e28c578200212790cb4920e48ee215b112d6044106b32359d0d688d6a467f81a041a0c0684035601a200d1806ae06d3034981b6608d6462b2315d12568cab44ab019c4105c089b4270029e9146c0a0f04eb0a5a8655a2fed1b5e8cff1b2f0c6b032b246f02cf41005207a8dca037202099113e08e646ef21bc50dc406e6039b03948899c11c911cc88c6252f103d42d3237283924118441341b904134244c3254100117548abb042902ef912548d8e467f8690847b011e863b4213827642ea9177c90a005fd04ec84a904a4852b830f818a486d146d3a33fc0d08069406af049b053d419690cd40522032b213691b5e8cff1a7504b246efa371c37e431a866341b886ef43ffc0d800d8a05c58b3e8228812c90b008dfb43730e3b865b21be11bec86e206e7839cc1ce4100d066f8ccf825904a8832d21a511a5c8cff068581b441b5e0dbb062921959187c066a198d0c5248e286568254220991be68dca0dc913ca127d100d0a8d064a195706f806ff012a10b9808c6097d0a6a04bf849b11a548681068983518117640aa0d10069803500257909c41132093c8a560533012910958336a093c89da4276225bc45dc2ea90cb48cab432b217f0191609da43512351919fe068109bfa36dc92ec196919fc8682467f834181b5e137f436e126085d52196918b40778032b2492d1b5e8cff19fd127809290baa49c3a2fcc19568daf436d233fc1a160694069393858934849d824d824aa198c8c8b19d504b614f5040a424404a485d521b441b5e0c5245f98cab85d52196926e00c5245f98187019568cc646d7a33fc6db419690da28da6467f834181b6c0db206632322c655c25ac4edc11e0252410011754865a4633817b017b605ee031b04d342496134049a10102910a40ad646b321ad11ad48cff068301a101b6c0da606d99345832d233f90d048cff068301b441b5e06dc0629232ad0ce2331a080084022649065a4998233fc0d280db6093603319125486924693a34181a160da6036d031490ce232ae0cb486900368836bc12548c524655a49b10ce20d2e46632342c6ddc196925fe130d098ba33fc1acc06d106d7815b115ac8c524655a1640975c12790d2806b1093601291096c0a7a4357234180d684a0a0cb484c1023c024ad0d208692467f834181b6c06ae06d30331914f4867418a5049e453784bd912ae095a0495a10690d2286810d0d065a496e8314918ae85900973233fc1acc0daf056b232ad0ce2055e466321ac90d0236de0cb486b106cf018810ce2055e0655a2b59241036ce080086d143692369919fe06810683034e80d400d570349026d8148c892b441709c68200212791754865a45df236390d908d93467f834181a16069006ad0357c1acc0daa06d7834ac1a14065649360492c1254892b493f01291096c0488053d210290cd404fe047b0c76852b830f8952c40850c8c26ba1754923a0cb50c6b031b08fb85d52276d0d448d46467f81a040da20daf06c7831490cac85ec177d045206ef08e6822884a8852b830f818a489db4368a33fc351430fc0b20315a1754865a434a234ad1a5c8cff06830342c0da20daf0364036ec91e415b115ac85900abd09be09b50400423c023cc0814855204290ad6892e230ec0cb4869043492349d19fe0d060685836d81b4c06da24c3049e4260825fc252419690d288d2e467f8342c0da20daf06dd831491956865646458334866342ea90d2091c945d52349d245a8d0b02f601b6832b412790cb489570256029e914ae0cc64633915882002219810d4102a1754865a467f21a091a148cff06830342c0da20daf036e0364c0cac8bbe42f60319c18a48c3e198d0e37438e21b881b8e06f8039b0393c20de100d174d0baa432d21a410d248d27467f834181a160d8e06db036980db40bbe462921959187c0c67198d0d060d910692468306ae867f834181b1c0db606d310c085d5a17d08fe4477c79fc100108620867081509860593821ac1254856c469321a106b542ea90b62056c46b3235a919fe068406c7036cc177c8c6b0cad0beb19bf0bab4623016390c08279e1756854648f8a31180b1c860413cd040145d5a32d90bd091e50667a47590a4c055804db82099085c277e188e058e42d606788447040a82680267c527c18247a74295c53d42b1c5adc2c9c10d611c248df056c827b0eab859391d3865b233782c0436385df442142128109d468b2346d19fe0d0b06c7036d80da84302177c8cff1b1d0a57198d0c5248b28db2831a0656854f0bbe84c3021ac164e11aa237a1a4a0d688d060d1911b90db10cff1b5f0cff1aa506810d810cb6462510e4830d0cdf8378a1b981ca417520802919f481ea17511b940e4f472921b900dec0dc7037301bf00de204b2423f0209908700470442d093a8200a46690870043a08c18826849f2463420d00ba7449d239391ca486e2037301be00de204a8425d0470849f2462822e812a2127c897a04bb811c1127486f046e506f683722372881ec2ead17fc05fe0cf1040145d3a39391ca486e20373037f80de204be442b0472837c21b881c9c1752127c897b02a321c510ba88dcf1ca70ad746d32341835a4173025f42ef91854315e1a0c369a1c9c904a09510b97199f0fab42290f5283f6211483d74114008a21eaa0838272a1b940e260a8d061419b5093e465b237790de286e2037301be00e6c0e5202542333d17342e9e0a60333e08028bab454982a581f5685d4487e8afe841b882686778ccf889f893e86e507288727239491ca686e203730373c0df006f1038a012a108e284bc0a8d100d0ba90bab472b039a80bd0865845ff0cb383710e0f85d5a32d90c640ccb033301d400ef407f147bda3d6d1e1c84820523813e00a08911a46e50e1a849f21bc01be6101c08e30400424f210290948884f0260046a82002214c10a41426187e0aba04d704ec872721b8872542e4c874c41401d6e8b9305970ba7854d857a82e40cea832d241782142315e20bc331a21621c72112412920d020d4609d905e8426e0139917d4272a0d908d060db9093e465b21be01bfc073621770a4b047f812c90ba490b10df90a8b0806a17450e6c86e21c9d0cdb186d0b970310858e832d232d9186e0c3e02c723319172e0668199f0baa432d233f921a242521754865a434a2421519fe0c1e060f903485d5a17c017ce32ce14ae13b220bc0c564853229ac1b6e8dba434081a101a8c069e2097105e21590baa45df2157920aa363e09508ccf448d014c425f41001200a127a1a0c1a0a08008432209b05740ae10dc71c9f0dc70e1906e20370882685c7897385d521969214c8c1f08502418066342ea90cb48c53462b230780cf4331a1754865a460f90758200212792112040a422c010c808d4906c026104a485d52196919fc86824685233fc1a0c0d0b036881b701b2641ea093c84340835041b025242ea90cb486944695a34b919fe0d06068581b440d900dbb082f033190cf41060062b230ec5df41730254412790f440f3a09490b93174f093e44c38131025441300116611aa0984044611ad0dea437b21b881b9407360394040345d3c31ec2f4419e80c28315e19e60c3e18ad040042b622b4d0864040a42af21a010d021aca1274893b42470120441342ca82ea410d00aa015b20868102a0d021b4a09b413b20dc41be2177c840a46c9a342c685430a857941b881b9406e1037b02099091c24ea18542efa1cde100d206d0401437201bd8104c891b127507280ba906e20dc306d118a7052002890a7a8200a1b900dec093a449da246c0900209a13d4275e0cb489eb0810028f8198c84e144db2295c187c13ba185c052209c90df3023922318254412a1117e209a175484ee44eba30ec09b48bbe461584e484f584e185bd01f300fe80feb08008cb68200a1b900e140e1a0413227dc0900281a081484a4434123418695c19f019f6333e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20420 24515 == pos 20 ||| neg 32 ||| pos 43 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| pos 43 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| pos 110) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20420 24515 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 11 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 5 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| pos 43 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| pos 110)) (b20 : f 20 = false) (b32 : f 32 = true) (b43 : f 43 = false) (b56 : f 56 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = true) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 86, 113, 168, 193, 207, 215, 220] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| pos 43 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b56 b84 b96 b103 b107 b110
