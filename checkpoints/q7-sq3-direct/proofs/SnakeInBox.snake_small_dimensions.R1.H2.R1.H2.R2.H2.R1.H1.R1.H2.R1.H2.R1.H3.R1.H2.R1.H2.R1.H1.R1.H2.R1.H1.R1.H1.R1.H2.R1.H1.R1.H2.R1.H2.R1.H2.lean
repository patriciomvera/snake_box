import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 22541129293831) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863667727) (leaf 96217938911367)))) (.fork (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 44531361898509))) (.fork (leaf 44531361882121) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 29139004465157) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 47830836371463) (leaf 47832447049751)))) (.fork (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 119307817394325) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))))) (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 12550643867) (.fork (leaf 12550660251) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677893785) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 55528357404677) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 57727112241189)) (.fork (leaf 31338833174537) (.fork (leaf 31338833158153) (leaf 57727649128457)))) (.fork (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538124898317) (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884133) (leaf 129363770408741611182047396)))))) (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026184060943)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 34637770743823))) (.fork (leaf 34637770711055) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64324987412517))) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 134702322573477)))) (.fork (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 134702859460757))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424767508503)))) (.fork (.fork (leaf 34638307680295) (.fork (leaf 65424633258023) (leaf 65425170161703))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841239) (leaf 135801968418983)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))) (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 97926090784102505085681668)))))) (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 136617030286623793684693124) (leaf 1630279)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 56630151012359))) (.fork (leaf 56630687883271) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 119310502125765) (leaf 128107668906183)))) (.fork (.fork (leaf 128107668906181) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 130305886871749) (leaf 130306960662733)))) (.fork (.fork (leaf 130306155323533) (.fork (leaf 139035177109791426989342916) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 53331750412305))) (.fork (leaf 132505178579145) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 51132995625029)) (.fork (leaf 51132995624981) (.fork (leaf 64327135158341) (leaf 51133264076869)))) (.fork (.fork (leaf 64327672078421) (.fork (leaf 64327403610133) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 1761367))) (.fork (leaf 48934106488855) (.fork (leaf 52232641470535) (leaf 65427317907539)))) (.fork (.fork (leaf 65426781003847) (.fork (leaf 65426781003799) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 135804653084887) (.fork (leaf 135804116066455) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 103972048106303450790821912)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568904) (leaf 142662397308512430458568856))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144476007398866557538582734))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 70925010329693)) (.fork (leaf 70925010280529) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15772442819))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 134706081079523) (leaf 130307497681093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500754985) (.fork (leaf 66527500738601) (leaf 108807751488355205487820872)))) (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 128108474212521)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 67627415068771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429613) (leaf 110016824881924623630630988))) (.fork (leaf 110016382146554406048989228) (.fork (leaf 110016824881924623630434348) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 61029808201775))) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))))) (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 149311710744885116767158446) (.fork (leaf 141303419363565) (leaf 132507192107217)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 132507191877809) (leaf 141303419347177))) (.fork (leaf 132507057660081) (.fork (leaf 141303419314385) (leaf 132506789224625))))) (.fork (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975162423) (leaf 69826975031351)))) (.fork (.fork (leaf 65427854778423) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775456473)))) (.fork (.fork (leaf 136905641107641) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615675) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 17114816699)))))) (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261))))) (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 141304358969537)) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4210951))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4276503))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4358447))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925))) (.fork (leaf 4211007) (.fork (leaf 4292927) (leaf 4227393))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4260167))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (.fork (leaf 4342095) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227429)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4276597))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4440461))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4456903))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4538829) (.fork (leaf 4407763) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 116558433779736) (leaf 117657945423896)))))) (.fork (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 116559507521576) (leaf 117659019165736))))) (.fork (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 116559775957036) (leaf 117659287601196)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 98967723868206)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 116559910174766))) (.fork (leaf 117659421818926) (.fork (leaf 11677687854) (leaf 14698266670)))))) (.fork (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 136351119769646)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 117659824472116) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 116560447045686) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 131953610063926))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))))) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390))))) (.fork (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107921520) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 38387613732))) (.fork (leaf 38924746820) (.fork (leaf 39193231434) (leaf 39327498320)))))) (.fork (.fork (.fork (.fork (leaf 39461732434) (leaf 39595999320)) (.fork (leaf 40401535092) (.fork (leaf 5374525) (leaf 5456529)))) (.fork (.fork (leaf 5538459) (.fork (leaf 5620389) (leaf 5702319))) (.fork (leaf 46847615557) (.fork (leaf 5784249) (leaf 5800635))))) (.fork (.fork (.fork (leaf 48189956681) (.fork (leaf 5882565) (leaf 48995361355))) (.fork (leaf 49800766029) (.fork (leaf 50606170703) (leaf 6259443)))) (.fork (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6505233))) (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x14a0c1eb40a6747ff94ba0a60207ea071f81c800e800f6a07c383f2c0920528ca5d952f7297e238280e280e46a5ed5283294f94be01eed4bd2a5063eaaa5063e9aa5060e2f294183d6ca5060e2e29770529a976d4a0c3e8d4a32973d4a0c3092d28303e8d2e7a9418ec7a94181d90a50652d107d594b81a5063e9e14ced2832945a1920a5ac0eee450f130f5a516d2d0a5a705346968013a261e41618161f4b3ea5061ce2a5063dde14ced2832945a30ec09c80e2e074f21f252da48534694194ad0a58089cf29508f068533a14d1a506528b461d81920a3be988e4513817440bb22b011e5f0a67429a34a0ca51686480c1823269194c8c9b0653819b01a6c236b28e19477d144e05110797b4a807a354a7a945d4a5607dd4a0c737c95110ca00cb7033102b6c6b14a475064d2326dd01c299d0b4cd28b43089048d16be8a3f049d10492942d4a0c3e943ffca50607d4694214a0c7fb81f5a7368966a0ec8d18c42c301620161c52702939b49dd7fb88926075f01d841dad47021ffe076c03da03f2e936c1ee00fd00770a4db0a67470781242067c10010b4c8fff292b215240a940a96054b815300e280e67073501d840f540f7b03df01f041f0e8f8a07c583e3d1d34aab61ee70a67429a23ffca48207ea07eb01c800e800741076d03da80f880fbf03f001f981fae8ea743ed21458092041a17f9f0a6768e0148f5092107f614ce84900533b06c8986441a720cf930cc834c412520ff0f76c81a2962343e401f71a386521d456d9487d14dc0539053b814f029e4a5d10bbe0353d194e0cc78255521a450b51df8c0dad4082df314a20a6884b8056d9477d0a220a2718a823d3d3236520e0c180af75d2e411b114ce85a64627a3ffc1934864e464fa1945194c8c9b064f019400ca40ca70338819e019fe0d1b0695034dc1a7606a806ab8198819be06a60677834681a6c151428f0a29a814ac052a062b223a92a480c0f125f211480af084f25fea02dec2f34299da3ba29ee0adc316584050a67429a21699189e851118a823d3d72ca0a3f209421e2118ac859e02d222b9c0ae8056e0c4722f5c0ba205d905d58728581a805ec1d2d8b5f829a215104b4704f208028a67429a22d39189e892e024c0393c1d7e0ecf03b403b5c1dbc0edf03b8ac53c1d8c8e8e42ee0145880f089bf053f013a0139e04e602480ff6d1d5c875843ad33ee90a180529025401939193e86514bbe232780ca00652028f014840a400cf60353033bc09d41cac462b231f84ffc299d1ffe513c43230192014dc0539053b814f014f441b220ef93ac483d2516e472783afc0ec20ecf03b403b581dae0eda476f03b7c0ee2977c27dd014d19d7f2d561ffe513e28b5306947e5c2b6ca296cc3220fe8f76c834e419f26199069883c0352e03e4081784ba214f26759a3529193640d168a9a14d1139e183052ed040042b7060c05e3a844a42e8825f946708e461ffe07ea07eb01d000e820f6a07c381f101f7e07e007ebaff49688303461ffe41250fcd046c4533a313d1ffe5113423a028b8145e0518070f81c440e600732075d83af80f5007a907af81ec40f6407b447b581ed8a2288c3b024802b6c0a68d11b261c83b9d09d048e81d2f0a67429a22858143c0e974773a13a244e4ff703dc411b1189e8fff285c21638163c0b1f02c801c681c6e0e76039e01d981d9e07b007bd83df81f740fbb07dfa1f840fc450e9686f2299d0a68849005a3a34a91a568696464d832780ca00c9a034c01a3819b60d47285d34370144c1e6614ced0d4686f21240168e8d2b434b232780ca0068e06a3d0dc8533a12420d3c299d0b4c850e03030188115d6862242dd4e1a83cca299d092041a745a3a34a90d2c8c9b0328032680d300cdb06a3943150adc3e5a0a688adb285d213a01f2c8a6765c2a2eec14344c3b20ae0f4783bc262d2087c299d1ffe4fb4450b014e814ec0a6f284201fa81fac0e3f039001d000e82076c076d03da81f0e07c403f003f2c0fcc508507ebb42741dec8a1b83f50fff0753a3ffc9dee07da459b1424c2e1c0fff27680f9b856d0a2d46a5c282f5402034a91a568c9b064f01a180d100d4a06650158626753f38533c299d0a688b4e4314341c90b6c0b6e05ff818000c02063003188391c0e88410e450f01df109d1345e14ce853443143417518ce0e36038e039dc1cf4076807bf81f781f7c0fc620cfa30ec143c0ef2427411f7915b5338214ce853467e613f58a09c8bbe071d01c781cf60e7e03e101fa1143c0ef342744c50a82603a2a822c299d143c5045470501cd00e840adb9f3308da4533a14d10c50d02c451b028dc0a380712073303d581ece41fe450f014381434074c43ba23ca91e7e87ac427402eec82b899388d75502203f6106c883be4eb103f483e3c0f900e8b1feeceb48533a14d10b4c8a1e028702868a02885ae0390839181d0e07c607e793a7077bc14d1a014843103820389c1c760e0b4385213a015b723a20a688b4e67f9a2dac1c7c0e7f03b501f040ef48f4a479ba13a01f348bbb27fa065311bd68dee46ad0357c0d580d8f29c30ada972d053467f122b68516a352e27f6213a26d2d3f98882c8549038a039a891f83baa0e10072803b011aa43ab414d19fbc4fdc67440756829a33a20775414d1991a84e804e783bac1c2d369214ce892607078393c0ec20ed6076f01dc5143c0adb972d0534461d8193083be4eb11eeda393c1d7e0761076b03b5c1dbc0ec642ee02b6c6a5c4fba2071c078829a213a0139e0eae43ac260c1fe9c299d09200400423623ffc9ed28816040b8225808e20e0a072781cc40e680e77073d81cf80e80874207430101808dc41fd456d93e659f2c856e0e6d05344395213a2412530c00e6c8b4b45a52392d16564f7f262392ab10ba22a7e0815a753c0ddc8d5a06b982cd88fd80739431122c58306606061cb70534427301cb10b4ccc3012b22352d0d4c8d4e606110389193c065003290342c0d1240af4687906d8171e056102210ad6823623ffc9b464f56439083b780fd4c1a64ccaa1a891a8e8c9b0328019800d2c0adb05a5a2d290b2c52e60800853442d323ffc9e26892604938125012540e0e038401ca00ebc0760076701da40ed4076c42d51077d18764f3e03ab213a266a412e09e640eca666a214d10a8c054403a321d89162c25a308159635a79682b6c73fe8650066d9b91856d811b114ce853465b5aa0bd0ba209770695234ad95588c9b064f0273c09cc06600673819c80d3c0eaf43acb0d410872088a04752295c4d7c14d11ffe4eb020d913ac49d960741076d03da81f0e07c403f003f2c0fcc0fd7676ca2b686a5c0ea7428b13bed30600a6742723f1487ff83bd99dee4ef50fb50b1720d13fd28533a14d11ffe40d14b89107e90b183fd24547894350dfc8dff6265035681abe079246b981b181abc0ddf02711043411aebfd907a5a227c1e1c85297c650fff07cdb03700a688fff0b8903bd914560ea7429a216307fa48a8f0d09a50da75da3afc0ec20768076b03b5c0ee2b14f206d814d11d5c84e805dd028ac80f0c0e31d8d41a520928f76c83c04c3303e41037015b6419e23ef0efa8707c0cf829a21699189e8fff061d93a1d16b60bbe05df817801c74071e073f03b581ecc07c203ef03f2d9d3484b8027402b6e29bc11b10a688ef36745226fc139e04e60785a1e4115b628f002210554c0890c200421c94b983e622b6e113413a26704100108d88fff27392102808620432043301c101c1e07100713838d81c760e3f4705a2b6c812405344385213a2474410010b4c8fff2729215240a940a96054b815300e280e6a03b081ea80f7c07c107c3a3a6915b60534671e915800f788f73672a21510144e4b174795a17440c0c188a162c4c278a810fff26ed01c800e820eda07b501f100fc007e60753a14d11ffe4c3d077b228a815b628b52340938ac9c7a41559c7106a246a3a326c0ca00660952d05a667162326c0cc00686034c12a590ac20b5f43280351c860e18861a5463de9c264b6402d32313d9c340b4a45a5a31fc16561991462b2326c0d4c86a20328018890d34823e0b4c8d2a434b2326c0ca0069806a3aa9582002299d0b4c85b80605137f116560b4b4695a1a59193c0650065d81a380d520d470311216e816e40af26628a62dc497d17d6189ecdf85417a3078b9c411b1169c8c4f47ff81f692a280f9b458b061f84b460b6f554202abc157c8a9e0c7bae8bc1a548aeb464d8165833220660034301a201a9408ea42b0831590882aa6a9b624db526e7937409ba48ada02b712fdc3bb53235987a1dd2987a1dea169c8628425c1371d16d60632063311f7e61f423699b7a4dc226dda23ca621c2b68970a1763038b136ea54ac3d58546f338298a088da44779338115b4056e8fc30ed725aab311117763b1a0a6884e804e7936b1987a3aba987a0eeb070b1369d15b72ff69b184da442b70776856dcc2285a7218a11ffe05b605b7017f017fe06000300818c00c620722072381d100edc0f8b07e7016c80b680fd660873362c0ef8cc3053690534427403aa99b0c856e1f3d0534668d13591151e0a860545047551af48d7b435f235680d5c0d5f06c381b181b4c06de06f5836ec1abc0bf745eb930f40ef8898747cf210057a408b16046706f0c129c881a02a941be87cf334709a3284b807d5b35549ab60fb7456dcb6b858b060a853368adb2099904b079dd34e513b44d0d07a7335301f6e8b160c15104cd4cdc16990c244d3d46050301c984c8b8e14dd0299d189e8676033d0352809d43a0413ff062046a3a19400d2ca6d21e768606269103edd162c182a14cdaa6d115b618224695234ad8d02433b1d178231c19360c9e0a8a03d391a9406842182cc4f94da22b6c1a548d2b551290cee51d414d1145534669a304c3d0ef90bbb1f3d0a67450b028780a1c0a1a075521df11e768f4e66860f9ea6850534829a22eec99fa4ce8667d21ab11ab685400543835680d5c0da606d5813e179da283e09640462199f9481829a333a10d588d5b46af235680d5c0d5f06b9836980db20dab035f047544a48853e052f04a7529cc100529c2841446c7222bc128c06ae06d389f282002299d0b4cccc44493812500e10072803b013351143c4c8e0ead0a6766222174429a084e404bda19b119b6866e464d819400ca40d4a034b01a9015b70d26080085a66646a15240a94054c038a039a80f7c4c9107b9b311c1d34b1652622217442056aa7e03772753c1ab40d73265093269156e2adc03d022b6c86760621430901ef130660f2b60960f7682ae03dd915b629df209601ef130663cae1ee6cc970c3e055e8815a1bb91ab406de055daa80474d4299d143c0eea456dc6a98200a2d3998868a9a054d815381c540e6b07bf81ee914ce853443143317d142c0a1e0287028681d368eeb43cb21e8517764c5b02af21b791b7e86e146ad0357c1acc0d7a06d501bf81b6c0dee202e01b2423aa0bf744c3a17a80c688a5f02a4227992925317415b72cca17764c3d1dd70534464b8403d0dfc8d5a036f01b901bac055e45f59c9585959904856dc7de82002313d0c408c1f062b22cac15d6951815dd06b2622b2359a0bec2b6e5b1d30f90e380e7a261e02b6e60f42b6e60a42b6e5fbc2b6e54ac1b192fbcf22a14ce84e40b25a90244738983b19ff3ddb1d170b4e45b7410e869521a5919360650034c035281a8e40af51b5c18892d1902b82d323ffc16be98e00ba94c1e260e307f997ee1dd2833ecbf71de54c161eed906790f10bfd34bee9830a5fb81df25dad301d1c7c0a676604a12e00e2ccb85429d029bc95d44b951c5f0a6765fb0e1685a7218a1976a85e105e302f1c1cfe0c5a075332fd47d3c299d0a6884e825f6a1de9143d2a7a14ce8a1e929b2822145a92fb40a68c0cd03bd228a897d63e6a0a6884e8979304014533b2f2c1e6e850e030312f2832988deb437b237b91ab406ae06af903340d580d7a06e50375c1b1e077a48ea8725529028552020a212c826da8f4a458b01f6586770dea97908bbb2066877a8533a65311bd686f646f7235680d5c0d5f206681ab01b360d8f03bd2f5d829c227ee07a521e1914352ae214ce853465c3228580a740a6f050f0143814344b8a65cd239590e5c8e5f427412e787492cb9f073722c580e70a8d5882d352e0e710d7360dea35680ddc94460a68cb94427403bb9504428b5882d4a9503bb2c59484040eef5cffa9f140ca00c9f220b0eee829a21c9832b684e88d534b8296f90534427402eee59ec14d1929a0e56427412cf5177639ba0a68cb7344df813a0929a3b744bee891a895703bba967aca9502e892534867606224310b2d907774e7fd505e865006952351c19360d4a839f413831ef040145a7323e8967a8926024b024b81c9e0ebf03b083b3c0ed04b55601dcb54a06d8eae8533a18a1097004c143632363d1ab40d5f037f037b848d417dd080782fdd17ec8bd702f501d610c6885f103ad2138095701d9208028b4e658ba152415340a9b039a01d801eac0f7e07bf8299d0c50aa3703dd215790dbc8dbf46ad0357c0dfc0dee080782fdd17ec999c02f501e0548d417dd031a217c40f1884e0258c212e095703dde929a3bae080288da6573a10d010d4086b0479023cc1c140708038a038dc929a0e166583a15b838b461f00e2ccae92575038bd516a46810383329042a280719458b058910ddcaa251d17863dd1ab40d2a434b21b18193606501d15019800d0c0d4a06a3815861cd4d4b8717c14d114541c1a080288da6556222581136044e0477811e00e500e6a039e125341cacc7e142b701c990a688a2a039c2a088516a4aba072bb04808352046a4467a261d130c8b160547812800e74999c43972e7fd1bd686060328035681a8e06ee031025cf40c24397e14ce89c70533b105931ee8a6a0290014841a549f7f554c0326c088242ef08914aa5439881d780f5407b024a691f783ba52a510b1c0e77076701ef8952a494d1de50c9a464fa3299193606500653834a80d45250a0d2c926a09711aa693284a8e07cb03dcc930684b891fb05346538212e091fa8e7603b3091b90f328d2a45131063c19360676033d013a8915607504533a15b8929c25255e45111201f5c995004c323c791e8e894f0309396682362313d93404a5e458f816440ecc07785237234a981928c9b034401a6046d64a5f0e619cbaa49605a682002313d949c88160395215b830f80e4b64a701ce51cdec0c22528325846a3d073d50508dae94960e8f43a3494d82b71115830f8316524a70a354946a0756077723bbd73fea82f4328034a91a56869a06a38326c193c068606a501aa635dc1001080288da429a21699169c8c4f64a6a249c0928092a0495810100b540b5a075b23b1d1d9498b205138e7fd505e8650069521978197e0cdb067b834281a3c069106a38326c3156897b42a80339c0d0c0688069f035280ac241d503ae32751201e86fe46ff237fd0e028d5a03570357c1acc0d7306b50377c1afc49d924f092795180e49de462b22a9c166e055e42a88154816de841444b581188085ca4ca443d822b82b0808f6444387598627a188115e48c1e21a7089f0453a23dd798c313d180e061e062b22cdc2c0c236908b441e252652242c81e4753c166c49b264e5818810af8056942b521108c9fc313d0c040c07062b218f8503c49be08c42819817ec875942f60110826cc14d10c508deb437b235680d5c06fe0703018d10bd40a4a12979d478236223690a689ce7430f02bfd08b441e244858236c088208f64453811210a480576443702ca9799c10010a6885a642a502a58152e054c073383dec1e568e9a4513c5408200216999254493f24c221528152c054c073383dcd0adc187c074d325381eecc5600f794980039b01d88929a1dda0adc187c24bd01d181c96494d1d1f040042d33253892d289270495839381d948ec75cffaa0bd0ca00d2a46798351c19360d4a83b70c4f64afa1ca90e728e6f6061018184aa68650034b3d0aa4a6816991ddc8eef43030e7fd84d4a82f4328034a919dc0cf3034d0351c1936062046a54429858b3a1f8533a1390842e40cd464d2327d194c8c9b03280329c1a5406a6069b08dae1a4c11b10b4c8c4f458f816440ecc0f7b03bc291b981928d2a434b2326c0ca00688034c0954d18160b5f42e502e3c2b4c12e091fa8e7603b3091b90d2c8d2f43280329c1a8e0d06029a21d411454490e080783e590adc445614398c59484043c8a03c223eb90fa28987424cc37f8533a1bf91bfec4ca06ad0357c1e3c86c606af0377c09c4098744c32548444a2078455118f47a4124556873383dee354c100108d884080204810280862043204330239c0e080e0f03880389c1c6c40920385212e01c16846c429a2313d1454485c4517814600a32051a244e11f8814ce85344314322b00f28c8b908079232d138e04e2077f21e2917ae17735b04817c00be219d26af90a6742d323ffc14f699fb434021a050c0c0c9e0328033c81a740d4704efa18810c448b7605c585d48533a1bf989940d5a03c521b1809c40987453da67ed09320680430318e9a45530644807c299d1eae856e222b08c0050e6444805fb21e292f6405ec0221029ed8252136a080288da4533a2d390c50850e050d01e511e7cc87220de9057132a006c646c7a35681abe06ac06bd01bd00dfc0dee153c8475455b8918842b7106b9118e24ca60a8222bc115c0582030e030dc082888f658d922dbd0c6888872daf0401446d214d10b400bbb1288a1bb91bbe86f146ad0357c1acc0d73036301b640dd006be06ff81ac823aa2adc4807c8138200211b114cec7de4219021989098853a0224219690cb88c9b0329035281a5c25641c5d483a4533a17441c56856e18b290808817487184807a2cd889940b4a470d234b909c40652032e04488533b20ac089089c702710385d1c34c82f0807838ad1776a2261bfec4ca46af8377d288c1969196e865c464d819400ca40d4a90070400423623ffc102c0817044b0225c0898089a0239023980e620e77073d81cf80e808e8690110b1a446389329115e08ae020a223d909640a5e04bfa13d02a44392d0a688a2a2400a2eec39b4351c1a5d0d26189e8736629422c581cde8739541402cd816948d2a4695a326c193c0d1f06a501a3815fe8c1e154a0315916562bba0d448d4646a3a326c193c065006a501a500d2c256433c30bbb1eaf0f9e073747de82b70f9a846d2299d0c50c6a9423d028d8146e051c03af01ea81ecc0f6e023b023b80c5c41fe432411f2d0b103d6e1876176323b921ab11abc86b246ad0357c1acc06b606c381b181b4c06de037201ba01bac0deb037c037180de2251123d901eb18f583d6e14ce8a160287028681e54c15c1e7f053445a731e110aa2055205b7b1e788d328a8b04c3a2619129c8b9b05eb8bf38533a14d1169c8a2620ae105f0130e898663b623cfd1e2c84a005cf814a41dfe8abf427002c581ebca82f5abda34a90a420442059b0326cac2414d1169c85a002af215818eee0b1b451511d34130e8986479522e7cb7b42d39155e0b6f42b1017a0e4ac14d10f588bbb23b6a28a83a651da43a641544182e045809f146ba0200a14d1088846f1079531cc51034055223a6a1b790dc086e146ad01ac41acc06b80377035dc0d92418444c3a2619151e041e11289061c08cc233e14ce85a64627a15811eb68b16030303d7973fea82f6135219401a548d2b434d0351c19360c9e0310235280d520c1e03080315916be8b2b051f82dc831cc10050b400414638d21b191b1c8d5a0357036a80dc40dd7235583cfd1eb6859902b10181831eec587034b23d790ca00612318104014533a2d39130e89865ab60a878096004b2021603c591e7e8529237da35680dc406ee1fec82dbd1dfe85e802a8889550a3c0dbe51a821ab816540d6b06e5021e8c4f414d10d6c0d7306c381b7844aa045904a72233d151ea1ce080084014533b063c1eb6a822145a91b485066a11d04c3ad5b082b84178055fa1280128c0f3f478b22c581dfe8414429483d794ba084211417a610910561f7f4220044882d001b191b1c8d5a035701b881bae059902b10a89431eec5870695234ad0d2c8f5e464d832780ca0068606a501aa41a8e0561872504014533a143814340f2a479fa6540826886c646c7235680d5c0daa06d3907f1096404620a0d08da4533a18a18aac859202ca03b380f7c07de07e30316c833e8c3b03241155c30cd1a1608028b4e435621ac93a448d5a06b302f5c0bd00d87036301b781bd606f105b7a2fd917360b9a0260a94682af414d10ea28a2a233f8f97868bae7603464100514ce853442d3215b80fa4a8b522c383ebd73fea82f4328034a91a56865e0677033cc19ee0d0a068f01a681a740d47064d832780d0c0d4a06ab01aa40ac245c762f902d7d0b700c0a231aa2a9c15ec057c20aaa30f914d60a6f0287028688bcc8b7203cd21e9112cc24f920c7905713932855e43632363d0bd8055206ad0357c0d5806b406f70105117e68bf64231010b917ae0540043d856103a483c7e14ce85344627b17648c0e8a6b053781438143445e643cd21e9112cc415c4363236391b1e8d5a03570357c1b4e0df206f70305c8c220c56460f02cdc0c8485ec05f9a2fd917ae05400e92017b878fc14d116560af2431ca227c0bc80bca05fba3c29150e6b9e08008a6742d32313d839e862045b902dd815ee0612060f0275818acc1db0595892f849f28af2429c105444ab0229e0b4c8b4e42e2018408bcc41cf431022e380c0c04ea03cd307562f0c299d169c850e050d01e690f48c15c4ca80363916de86ae02f40154529bc169915cc057122e882d7d0c200c3e45c513b18533a1699189e8b4f02dd02ddc3ade8c3e453783078c9bc100114ce85a662daa2a788b6e455a460382cac15dc883602a822d3c0b740b7712b01d6f85539166c2af4299d0b4cc56062d402d7d0c2005c602e401885187c8a6b060387224e4cc299d189e8c0a22b182bbd15d68c5642cb0307882aa853a028710545f8a4299d0b4c8fff036f21b85831e0d5a06b301e690d5806ee03648143884d4898744c3217180ba8c305112887a48200a14d1169c8b161d0fa1b791b7c86e04370a35680d5c06b106b301ab00ddc0dca06bb81b24130e89864a83217008adac184420f02a3e0c3c1005169c86de4370a35681acc06ac037701b246b0c105216560b4b495024c68627aa0bd1a548c9b06a50a768189e8c56460f118382c407d282002299d0a6885a6629ba1528152c0a9702a601f001f1441e0432403dcd17764544474d228a8931c14d18a828a2a1d350e9a429a23dd953be07bc458b01fc528bc8a8f209d100fa2932161884b88bbb2296a30ec0b1007c94b11b14a429a4f76c81a285344755a28a80adc2b5d81030a6761bc914090c900a6e029c829dc0a7841a520ef8f76c81a2a5d10bbe053c917760d4b46a72353d193c0652065381a241a1e0cc7029a2d6291d568a2a02b0815b888ac316521011138d166c1f72898641a520ef8f76c81a28bbb02b71115869340a67523505f740fac98f746952326c0cc006860344015841d56b165210101f71166c44e31ac52271c09c4078860db8f2782002100514cebbcb22238103110540414626b2403d89940f27427137ab8533af22850e6098643c4212c0138e37ab1e4f0a67429d029bc87f8d62a0dfc8dff46ad0357c0d8c0d5e06efbfd7820021699892e87690202020380b540b5a03b12534014ce853442b7111580e8c8a2a18b2908081d8e8eca5411105bc8950843002870d62554f23ada0a688fff1d30863dd0ba80d2a434b304b019360650075b235281a8e0a2614dc0a9e446021d720b4c8c4f6238a2efc0bc007cc45dd815b80ea484004236214d114543165210103e990fb0c211059b04ec51694c2004555034a91a56844202208103119360c9e03c8219804ade0cca2224023a91e6c845055530534621591149142c0a26028803ffc0e948e96474f218186af23a611d17863dd82588d2a434b2326c0ca0068606a50351c0ac20620618390c242ea435791abe0dff0807afee8533b1124888c850e050d01d290e9c8e9642b743f085dd874ea0bc419ba0d20400874f2299d504428b503a7215b887d88af31abc8e8bc544a18f74a8a034a90d2c8c9b0328019800d0c0d4a06a381584873484e204e381d2587361d220a688a2a8849061203080275816be8b7683b7436642b702eec62ca4202146a8299d87d8853a053781438143443f25411011b1189eb5791d17863dd7e288d2a4695a326c193c0660034301a201a940cca02b090ff1167414cd059b02cec18ac951404752301c4950ed420800846c5de30ef2c0890986902208103111d4841611fd0f2f47a32654082b8a5254bef06c6820021699189eb5791d178a8942fba43b0056f054440fa0a80405a52a0ad1a548d2b4697a194019360c9e0653833b819e6069106a3819f80d0c068806a501aa41a0c279d02b082d7d78d4c155455502bec0c242a94060f0103113ac0622462b22dc88768358a5de58611408908f2f42210110483241eb51e0d0a67429b014e032c2aa1e14ce98f74695234ad0d2c8c9b064f019400cc0068606a501aa41a8e056121c905450873484e204e381e391e0ec1a9201705a65ac530bb9860e0b5f4605016e885c82bae14ce85a64627a2cd8839ec30705afb055518140b7202dd0307818aca9b34595893e515f424be05352a878533a18180a3c06204309255a8309062082362299d0a68c1a643e72192083d08650033101a5816948b4b42b701d5114543165210103ea9331c3eda0a688a2a212d9097886a8c0d1539e81f3886b00a6742710271c1e34b5d00f050a6744e381e0917af09e284b8429103e701d8a1a5c313d1ffe099a44cba31bc5e5d034518770d228104188a0f04c2bf1cff30b8c0f928a67545a90bb986500f2e428f01818867286a253f58d4782d321881171605a647ff8d5e474c23a2f0c7ba17511a54869645bb0326c0ca0255a46a54309829a21699169cb5791d178a89431ee8d2a434b2326c0ca0068606a50351c0ac242f9218382d7d0b70415545b7a306c861207a2609fb072d12cc06c64463835687a590542860a86122a2905a645c542fe82d32313d82aa8c0a02dd0307c21a62bae0b4c8b8b02e301881180e4c9214ce995020bc01e891e348529022107dfd08908b3b021c16468c7ba34a90d2c8c9b0328019801a940d4720c4075bd48e0ef1a080288da4533a2d390c50850e050d03cb90f44995020b4b06f4827e88c703632363d1ab40d5f0356035e80de806fe06f7047544994c1504457822b8186e061c020a223d90c688b6f425909f88b6bc17444a2286ee46ef2377d0de28d5a03570357c1acc0d730363036ac0d7c06b203e4b0a9431ee8d2a434b2326c0ca00d47031121885181505fa080288da4533a14d10a1c0a1a079721e89839688c71265222bc115c0414447b212c814bc311144bfa2798c964263817ae40d143b101f3884f017735513a17b048d417dd03e4a100131eeb5d0069523c6919360442066f0339c089084c40415904ec26cc299d0ba2251143772377d1ab40d5f0363036681b2e426507972143882581f265056865006a38188581b4188a0a6884a013f72291c12fe84c644db992c8533a1922068c9cf6068c14d10c8c064c0807a1bf91bfe8d5a06af81b181abc0ddf1288889cc7fb23fd704c32261d129e0499112885ea42f64424342c327bd8533a1e091e5c87a247cfa3c690a3c0a170294829ed5086a5d111a8233fd0d008d06464d83278194e0cbe0330019e81a940cbb033901a501a5e2497124c27bb8533a15b809c8053443a92c59484024213451383cd9842a85d1210b818890c0c3e9a0d44983b51fd420a14f007d8a101108283ec411b119348c9f464d819401a54066251ed0b3609d8a2d2984008aaa0695211041936687e162d045e0b103e9a169490492c233ddb1ee53ddb1d15041444a3212787ff81fa81fac0e3f03a083b681ed40f8703e201f800fcc0fd747cda3a9d0f38858c195dbfd287ffc1b582d32313d17f40bfb02d402d5ca9741001108c22ea7bb63e3e1ffe092603b62f76c3b84299d189e860603102277d183d044214ce8c4f43090188113fe8c0774090c4f431121885180ea7020b4041695288a1bb91bbe86f146ad0357c1acc0d73037401af80d65057a0ab4157a1ae68d7746ad01ac40ddc06c8827f41a97a2b2a990b4d0ebe03da2f76c3dc410051ffe0411208887208533a14381434079460b48f3e836325f79ac7cf76c3f24f76c3f64f76c3f441090084415aa0a688a8f209d250d9eed8fca829a2f76c09d03bea82f886c646c7a35681abe06ac037f037b854f24136094105521bfe91ea54f306de4370a35681acc06ac037701b2609a46564627c14d114540b1611af0dbf4370a357c1acc0dee036494a58603a5488378902b85a72261d130c894730a10401437721bc51ab40d66036301ac8130cb4f8130f065646572326c0ca0066009a8282b82d006540827e970b036321b211ab406b10356035e80dd411d5058d2adc8200a2619130ec1564259025188014d0fc5a74aa702d349540130eaa796b1f358508010401446d214d132a0170b0467a22b8115e413f4363235680d580d7a020a223d909640a5e3a650b4e4a40ad0f44c3c40acb524211c20641bf92d564a5e18140c0706952326d2a44aa11419c1ab130448d5a0463011841ae6129d11af06060e5e18f78c18358a90558cff8533a5e5d147e5df27bb61fa613f625ee189e8c1f20810c5686b9a35d91ab40d5f037701bf81bdc102b080790289eee904512056ad7630543ddd081596bc9eed8e4a851f8c568c18296d9eed8fda82c60ff490a688a8f1286a37fd0e028d5f06b3035781afcab720d4c8650064f860c019b6069a11b5a0b08533a1699189e8c9a43272327d194c8c9b064f01940194e06a206ab81a981a6c236b061fa181018161797462b22d7d1676052a32a7058c1d1d0d4a43532326c0ca006a2034d40c38c8dbfdda0318a678605818100b4c8c4f430803078fea43ffc72ca093a498b0fff20650f9b87ff9024471fc299d09c81830530f3ddb1f3f0d2a434b2326c0ca0069806a388dac310c35290d4c8c9b032801a880d3440af51b5a5148200211b114ce84090205010c810cc08de2048a192015b702b20b4c869a14d82553a04a01c2980f2865a465b2197119360c9e0329035280ce40694069702d2d1c56a30a1e450a1cc1c2ebd0404c3a12644ac815ae165f0a67450f10240533cf76c392413900890865a465ba197119360650032901a601a940d4712a9a34b846d62a810c43040151850901079140560455fa26190aa484667a0811221876403c202b8100514ce8b4e5fee22498092c092e07078393c1d7c0761076783b581dbc04902030813001d5c84e41fee876486c7a1b211abe06b11558218a11bdc0dff05fb286485fbc100514ce8b4e42480f76d124c04960497024bc09300e0f03848393c0e520ebe03b083b3c1dac0ede040d8207c16ce0e8e4763300e81d968b0e0ec93fdc42b70ec69ecc900bc1d5c84c0436421b250d620d6606fd01b84800c2afe32360adb0533affa40eb0bfd3442f860c10c9c8c9f464f019400d120d0e02b08ffe0157e8aa72003237d90df88dfb46ad0357c1acc0d7a06f701af017ec8bf7446b217b00bc808c7023082b591d74b1160445014302eac3ade0c508c4e4313230b8160c08d646b9a35d91ab40d5f037f037b80c68863a17ef06de46df236fd0dc08d5a03570357c0d6206fe06f9037b81bf4183705fbaf678627414d117ae3d2254a92687008782aac437b2235d148e06ae06b70459856dbf468a533ddb8b7e0aabc75d414d1139cff560a6889cb4aeb1520130d3de514cf39fb14cf0fff03ea23a9d0a688fff028b0fae07f668a7f0543047554b92192c06bd235f91ab40d66036301c047f68249103ed22c3814ce8fff1e9703bd909c80f9b5fa3a0d587ffbdde8533a3ffc7eea3de203ed2fde10a74191b077b2271c09c40f0e43c925c481ffe3f810805a235d11ac86c643642227c08b43f3606ad01ac47ce006ac035c036781be606fe06fd03d2d41b206264c89246cc0f388c1b03010fe150ca039ff456d0fb007cdc19a419ae0cf3067bbf0186b9a35dd0d788d5a0358835980ddc06c806fdbd2e9fac217447ee65c4a1ffe0b0e7ee30fff1fb80f7843ed4299d1ffe0f9b55f8a1bb91bbe86f155f7035681abe0d6603ce235cc0d7c06b2050d8ab701e968adb1a970e7fd0ca00cdb0c1825f787ff8a0d00fb48b0e1fa2a35cd1aee86bc46ad01ac41acc06ee0364037ec7d72b2af5ef822b686a5cfc5611ae88d6444f8116815b6352e1cffa19400cd20cd70679833dc0d340fff1f988f9b8200a1bb9292e8d5a021625268200a3ffc7e4c86ee46ad0fc510d8c1830077b2525d0858261a1ffe3f1f46ad01b181bec3f144c183eb987ff81ab00d700d9e06d7837cc0dfc3e5d07a5afc4d30603d9c519904014533a3ffc1decb4c603ce2285c7e108dfa435881b21a2ec1899322491b3060d818087e02bedb53550401446d214d10c508fff03c9295d51b1c8d8f43570357c1be40db61f730105108cc882a0bdca14c0122e0a3b063b865a909e48c1a44c7016e049f410050a6884210215010b0137c8528029881409187485c4095d04004200a299d0a6885a645a7226980a52050244a78256c12b4098645afa10311b1e85b80415020b81abe0b6f420a25cd91b6c0616045f828ec94f483b07a3886265077a1b851acc06c97a5d3d2e1ded053444df815187bc40401446d2299d0a688fff03ed22c3815b6352e1cffa194019dc0cf3067b81a447bee0ef644e70272c1e1c87925957ad4086a10be161f3803d2d0a523e85046ba2359113e3e5b450b81e71115c08af1a5981051117e08f646bd235f91ab40d6606fb01c0506cc100114ce8fff035e2b19c1acc079c46fd81478142e06265abdaf8c918360c8f020b011483084a4f60423010902c0cf9a51ae686bc46ad035980dfc0dfb55490b4e446b2f9751ab406c606fb0189932248619050582dbd0b84130a0d580d7a55b90a6747ff8f90c1e9689d61f2481e710a3c04f04301031391bec8dfb46ad035980d580d7a035e2adc8200a22bc69662c67020a2118846b4100511b48a6747ff814a47c64079c4457022bc69662c67020a22359117e045a047b25aa5f114299d0a3c357b4647853c91a948d4b46a7a326c193c0ca7033203338198e3684421caaa98533a189932248c1b0301014010a0484ea44ad825680a3c25362e6d0a6747ff81bb91bbe86f155f7035681abe0d6603ce235cc1bec06be03590147811ae88d643132644955b8089f022d0306c0c040f4b42948285c0a04973644ad8256929b460c00a688fff199f03c39139429aa0f250d7346bba1af11ab406b106b301bb80dc00dfb15f88d109e8e4e83c0a3c049a32b90fff07cdab1057bbaafc657e23e6e0ddc96ab24fb0401429a22d390c983d8142a482a6815360e27071501cd00ec007a907ab03df81efe07c207c301f181f1c040e05b302b6c7b3a89bf02a301510139e04e8027481e051dd6b33e474da60c163d607ba42ee02af90dbc8dbe4370235680d5c06b1037f035ac1b940df206bb837e811ae9912528983ddd6a5c8b0e07bd215b8306e19ec42f50c1a951bbd898533a29dc0a78e9220a688628453f82a1823aaa5c906bd235f90c4c8c4e46ad035981bd6070105fba842c5fb414d17b043d85428b0e9b874da1ee90b18d01a0bb81eea0c50bd704319031981c7c3d7a42ee0f9a9ebba3a990b183e6a7ae23a9a14ce89c7027101e197a2a1e4658a83e6a0a6886285d0a217707a56858e0633838d80e380e77073d03b381ebe07be03ef03f181f8e0751428b016307a843d5202b70875c7682338943e923c292f7835de667d053444df8273c09d00f0a47792ccf930608c9a464fa326c0ca00d2a0353053c853681f4a0a68bd3144df8151814fc09cf0274013982d2486ee4378a35681acc06de0359015b853365ac22d60856e10beb35a84c3ad4ec4c3429fccbcc2d390c50bd1145ff818c41c8e074402b70f470755414d1139e66720a6884e804c3a66719d3414d10a2c058c0c89237d91ab40d7a6717040144c3a26190960613676d43d08444b038280e623d091e710e4b9cef8b4b90ff05349e7ea10c40e08071079ff0a6744e3813881c2ebc8f1c3505345e718e0b829a2f3dd1c6e073c03d80f38c3a84f3c5145c07110399014d179c63a5e79d48708039401d79e764118094ec1d1979c614d20a68bc8b1e70a1c781cfc0f6603a9214580adcf3160a68bcc419c38edec79b2874c43ba21631dcecf3511c8c0754477ba1631e1e4f33d137e3c940533a271de164f3350adccd1a0adc3cc5074d03a3d791c230a1e162a1cd9b84c6b1e1dc299d0a6884b802720f2e10e240e6603d503db80e98ba0042c63ad4829a2f2b10a8c054404e78e995758c056e1e5723a1de1dcf0ed1cd4e92a794e87140b59015b8692aa8f6518404004533a1699792c8a96054b81530101e05ac03de23a69230a2a1d52aaa29dc15b451f6792697e142b7255582b70d25457a8305c661d358f2017053444e78d1c5dba42b6de4441b192fbe9fc20800853442d32f1850a940a96054b815300e280e6a03d501f001f1407bc474d214580b18126303f8a3dd928bc94f249caa35291a968a7f05430151819360c9e6a750c4f47ff81a201a3e0d3e02b524d850afc8442327b05a64627af0dd17f405fe05ff039181d0e0f6e02d403ed90a688754428b016301f5496d11e1e03bdd10be1830464d2326c1974067806838346c1a540a67459b02d290aa00a770e73a15b857602b281e1f3b6b0a69058c1076087543426efee14cebc2144df81390138e05345e148ce1876ee3c2c42c627ce838303a3d51121d220a688712073301dd11dfe8a2b02b7082a9439c14d17742bbf51e03a60c11934864e464fa326c193c0650069501a240cc43c0e428b0f0351ecc16ae6a5d297777e53c094b59058040adc8dda6a5ca3230fb13bf619c38edec76e63bf05dfc038580adc21d518d60684c41d820eb0c88046cc2fc414d109d09f3a774014d20b0c058c1df8260c10ea4d4ba0800846c4533a14d1775833871dbd81d481d3e87060747a15b809d020aa143981d21166c246a14020eeed1a548d2b464d832780d0c068806a5033280ac23bc61de58112130d204410206223a9082c9ab60800882b044501031084815aa0800846c4533a313d16560596062b223a914b404410bc1164682002299d53688b464beb2323814dc0d4b4a922327808820cce02242b364105610321934864e464fad4b919360c9e032801f611a540689033123239dca3b9c873301dd1145604e8772b05345dbc0ce1c76f60eee427409f390e24ed460a6898305dbc03269193e8738064d819400d240d2a033101a981f4c17d642c4aedf10a2c0f5b029a238bc0adc2bb0107d21398adc41d31555c14d11cac84e876ef058c1d3d0e56439321631aaf45ba029a414d10b0c17e14b5902c382d5c16010777a13a1aab423690a68862842c50eb41145c0a36051b8147014740710038901cc41ccc075e03d501ec01ecc0f6e1d792ebf475fc3b3303ba213a00adced0608008d2a4695a34b919360c9e03290345c0d1c065c0a8a061a4308484160417857885a72d59c42fa3ad244c3a37dd1bf497af035701ac40d8806e019d322e182b0414d176603ad41dff056e0533a14d176208546027303c593060874c464d21939193e86515680083b019360c9e0328019481e7e8626467f833d80d4c0cef0286014a409500c1b0a790e59409d427fe14cea17d07ada1d315a000f3f442f860c10a18299b50ea8ccd053040bf747952d4b90bc804462ead21f10a690a6744df8ebe409c81dd20a688a2b0533a2d39138e356c5d720eff8533a14d1169c874c428b0eb61137e04e202720271c1e2c8774477fa402d2f5e06c646c7218991ab406ae030c01bb81b360b6f42f4812884cfceb541dfeba006a11053444e7815b90ebcd1692fbe85560a68ba405d2fa26fc0a8c054404e78139854dc0adb75810708038a038dc0e3c0e461979870c8533aea6d08620e0a038401c440e280e37038f039181c36870c599f22178306087064ae683269193e88d7446b253c8193606500717a227c118e0671033c033fc1a540cdf12b2238792d48850c0c80ba4c8200a236975188896044d811380e0807280399039a80e780e7e07438e92908d2e9e650680e971d3c8392c1c163a6543b303dec1e3c878442b70a6a448dc8d2a46972326c0ca40c9a032e25d082002217810be0e9a03a301d500ea00e4b070581d480e90874942062573419348442064d8554c1a542aaa2fad0e9a03a301d500ea4e84e0d38a7eb1a7505345d0b21451d2d415b95e8c3099004415b80c50a4040b12215810ddca81e42a88356818ae0c2e037c037d81834312a1c3cba110e1d333e1caf16c70e4d0a674537014e429e4977c12e88353d29fcd62a0a68ba275d1b2151009d00bea14bc84d801cac0e16533705345d0c8e85c1cac056e12020bfb94cdc346d0d1c8c9b064f034ad418c299d09c409c76adf05345d0ea151009d02979072b038580adc16244800a99b829a2e864742aba171cad0534470b228ac0adc903e0adcbbe673f41f2614ceb9fb0e910a6744e30299d189e851e1cb2a126872ce04f2452b0262818ac8c6b491f0a5618ad065a1258210e42254ccf877fc1a99ac04299d138e27cd544f09c6667d0f9e1cc4a2ee8175425904377237791bbe86f04378a35680d5c0d5f0358835981ae6070206c5836ac0d7c0dff036901ac81eae07ce07cb81cd9ceec2d29165645fe1c5607cc1cea2299d09c8534a1936065006950198924d41dd90a68b9c9458701d390f580e6e038b01f290a2c11d54ba90f96029a2d5c41ee607ac073701c580ec40a675cd982b6c6a5c18301466229b80a720a7712e8897e9166c28046b15177c3061046c446d214d10a8c0a7e02a10273c09cc0782478d2ccf930608c9a464fad4b90e9c8c9b0328011184ba80664067f834a80cc406a603e52978429e4396703d12ab71188e253d44ebacc0811d488f702cb023f911eca4ed444f99af829a2e58d137e054602a20273c09d00f7303d6039b80e2c0f9703b101f301eae0f96071581cd80f9c077643c12ccf930608c9a464fa1d3919360650141a034a80d4c07ca4a7902c394da45bb0533c14a44ffc299d143693866aee858607cb83dcc0f580e6e038b01d880f980f5707cb038ac0e6c07ce1aee214d16ae20a675b4001e09138e074e458b81f296bbe8b4e4314212e06d4c3905105502b6c7244392e5c97a1bb91bbc8d5a035701b181bd60df6037d0520517ec8bf745cd832280c68863a125e2282861d49fc1c92414d13258149a46ad035e823aa054846db2357c1b1e25751bbd8f1a83142e4290ddc8dde46efa35680d5c0d5f06b981b180dac0deb037c037d81ae406be0a40a261d17ec8bf7431e018d16fda8c864a613906078d241352a2c95d64fe0ddee11b48534431422b6848d4382944d30d6c4714e853e1c6b2315c14940c77031e0293871c0257543632363d0d908d5a06af81ac41af406d006d5037cc1bdc0dfa047b2275c17e4a4bc42f8030e912bec4460ddc8dde46ad01ab80d8c0df6037d05205497884b154450628431a217c47164b8c10a40a95d50ddc8dde46efa9f7d1ab406ae06af825181ae606d6037c037d81ae406be6fdb06c646c721b211ab406ae035881ae01af419704e92236b81be40d7706fd02519bf6c2d39130ea7fc03632363d1ab40d5f0377037b816de85e817e5053443142e2780c6885310c96095d50d8ca5c61b1f046c446d2299d0a6885a647ff831a870d809874363236391b1e8d5a03570357c1af406d006d3836d823aa05484294014b80a6007a24276023d94af608f70797293d80a3c0a1714020d5ed11d494f2445b835291a968d4e464d832780ca40671069d833380ce0048a44c5358482362236914ce8534424c8e0f04aea86c646c72363d1ab406ae06af835e80da00da706db047540a9085280297014c00f4484ec047b223dc49ec28040475222dc4af60f2e428f0285c6af694f246a52352d1a9c8c9b064f019480ce20cce0338012291314088a132f0401429a21bb91bbc8ddf4c96235680d5c0d5f0298035cc0d8c0d72035f05205096036d5020a210792654100511b48534431423c696fbc86ee46ef2377d0de28d5a03570357c1acc06b606b9835fc0d8c06d6036c81b901bd606f806fb035c80db00dea037d01af81b8c06b20a40a261d23aa37f902a42dc7909180a5e0475814c849948634420f0a88408b28c3a027b0c4b8200a23690a6886285bf12315c6fda8524027a0251811ec99af08290401446d2293d11d604811265210b0082884664252030bdb25c18a10c68863c151096ac829a2ddd91476053e1be5a1ab11abc8d5a06af81b180db806e406eb01be01bec06be06e30261d499ede0e0c50b77b4363236391b1e86c846ad01ab81abe06b1035c035e80da00daa037101bd01ace0dae06dd037281bae0df206f7035dc1bf424cf1bc18de2d18ae37aa540b210e40884112208d888da4533a3cb913ae0a4f4475823dc120c048112652de500f44846642948285c0842357b4647893d82f0ea8043a7b040145a725dd4185e046205b7a312d082885c108410b4e4314218d118ee063c125e22fc90b985cee6ef804420224221b80872189e540b2aa7928704018533a5205130eb6ff5128a5c2829a2dbd91ab406ac035a035e80da00daf0371037cc23aa376246f7237bd1abe06b106c7836dc6dfe85280a9105345bab015214b9206da46db21ab81abe0df206c7852056d8c261e08d888da4533a14d10c5085281b7fa36391b1e86c843570357c0d620d6e03600369c1b940df206db035dc1bf4371e4485823ac14bc05320bdc824680f4484ec031a293296e500f2e422ca1478142e082a1abda610929e4986946a7a10e4194e0cc711d5040145a7222bc0c140414525e227bd1874a09b02e7042e846d22d390c5088f6447b8dc3918ae0c8706450312d17e48b7e0563830690ac808ae121504014236218a10c688a664635093d8500808ea42200112108701842421089f6020a4299d290289875419889441e5c87a2428f0285db48c100511b48534431421ad81ae606c6036c837ac0df00df60a40a261d6d8c8d5b46af21ab81abe0d72035f047540a90b6d244758db544994841e0457012082ed48be7064509f7431a410050858050408cd0401446d214d1169c8628447b214c82f72063452652a884083c51fe080084014533a2d3950662251079729fe00f448a17028f02dbd0a52357b42520323c29e4841446a52352d1a9e8421064d83278194e1842433203338198e082b020b0aaa5b424299d0dfc8dff46ad0357c0d8c0d5e06ef85205130ea5750a4d2a0cc44a20f1a456d03cb90f448a17028f014a46af68c8f0a79235291a968d4f464d83278194e066406670331c57a6046c527b023a908805b0e0e9c8a675af003c6909c435de03bb25ebc6c1211d51b39a1bf96c0e37fe6c28367046ad364a8200a23690a688b4e431421ad81ae606c606cd01b641bd606f80a40a261d0a9084a10251012804ff00b6f480ba37791bbe842c025901ab81abe24ca436c0365c08b284c604758120014cc96e2064383068625c14d1169c8628435601b280da006e20377013182a428d8e46c7a1b210d5c0d5f0358835b80d800d9b06d3836e81b940df206db037b81aee05485b10ad88d18ae0a5f06438322809d80c4b45f922df8183488ae504106285ad906348200a23690a688628447b214c82f720634526522f582dc4883a13f70459846d214d10c508a470525814986bcc88f6431a22b6848d4d80a1af486be46ad0357c0d8c0d5e06ef95219af8a35680d5806ca0377013182a428d8e43570366c08840bd70bb9a112117be086e0ce904d0835b035cc0d8c0deb037c05205130ea7f802508405d08b266be4aa0358f04c3a5485133c19a50ddd35d003bb260c115b6d4ba0a68b59c456d05f7448d4351a451589ef86afe0f1a43c121d39201686c646c72363d1ab406ae06af835e80dc406fe03600366c1b740dca06db0d6fc23aad6ea0a6886284293018d10be25dce11b485344314215210a620530031a223d917ac95f2169c86ac46ada1ac91ab406ae06b301b181bec06fa037885205130e84b104af82dbd0b8005c2025209f9c187492f26b340adb6a350534451582b6c6a5c357f03c12d63c6b2229aa4f8d0a67427127c683632363d1ab40d5f03771530952f84008533a14e814eea246543c2dbe082c229e1114099b44cba16f05e5c53c9415c299d138e27cd517d189d33bf0a674c57282f868ba5f6c34643e5815b607ce039b014d16ae085160e9d355b6a6f0e1b438626178c314299d138e04e2077fa402c78b41b191b1e86c846ad0357c0d6206ee06f7037e9250c236911de04786aa70f9703d60d54c0e2c074e551a852056a90261e0e4c96c7551a835cd0d78948144c3a35681acc06ee06fdb53b8200a95a06a768df646fda35681acc06ac06bd01af023aa08d75a2d88d692b58b4e868d81a404b924dfa6a48b52c071583dcc1eae077643b101f3030608c9f5238a822829a22c380e9c87ac073701c581f2e25bf0f95351e43a721eb01cdc071607cba79b87b981f301c562a7202002299d0eec876202720a59d14dc0539053b853c92ef825d10224a353d10fe0ca702062331d23ac3ffc69548ada1a810d3f90adc1f9a1ffe1712077d22eec7ebc3ffc69ec056e07eb03b680fc0d3d2128c04b008290fff02b707c48533a14d11ffe34d4454582a380adc072003a083da81fae8ef65286a1bf91bfe8d5a06af81b181abc0ddf12ba8a0cc130e898643c921e7144a2051e07a5a14a4142e177c50a10fff1a562d3410adc3daa0a688fff02b701c800e820ef645158d1006972246a66550401446d2b19c57dc34ad446bad2cc115c08af1419a10510d8c88bf412f0fff03ea23ffc161c0ea7562087da8356235791ab40d5f06fb037fd06ccaff846b43ffc0adc3f5e0a688fff1a3881dc40f900fca072503be91fae8f7203f483a2c1fb40bbb02740d2652df23aae690020aa1a49a1619a43c299d14eebc76169cb4884377235681b0e06c6036f037ac130e8bf742e033a69a4202b6c4f9a1933519d162350cc01f71161c1f5a0a688a8f0807a1bf91bfe8d5a06af81b181abc0ddf12ba83c9d535485860d099623829a23ffc2e24343c07eb01c800e820eda07b501f100fc007e6077b228ac689e8a8f1286ad1001ffe1a131d4f098744c3210b0a46c10050d8c06de106aa261d130c8560455fa1bc5107e085b298b0fff1a2082b6c6654a7cd12352d1100fb4a97916208a6394cdc3ffc59201f5241de189a1ffe058c1d4f098744c32251d40fc10050a688b4e431421930682e84960497024bc1d7e0768076b83b7c1d5c84e80515813010d8c8d8f4364235681abe06b106cf01bf81bdc0dfa05fba2fd90bd4063446430322840be062643ad216194d5410050a688b4e59df238a81cd60f5607bf83e181f1c040e020802d9816d40eeb4274028ad9fdc18a1157486de46dfa1b811ab40d5f035881bf81bdc0dfa421f254e436f236f91b7e86e04370a35680d5c0d5f0358835980d700d7a06c5036a81be606fe06b701b101b4e0db606f7035dc1bf406c905fb25205130e894e59eca163023aa08d7427b191283142cf300c688c86064505ce90c4c8c4b42c50279c13d40a0f4bdc88cb846d214d10c508c570525018284a3e8c4e42c5030e9140e0a0a1294a8ab82a4414d1169c862859d0217840bc40e3e073f816c40ef485f84274028ac1bd686f646f7235680d5c0d5f035601b101b1e0dbf19d109878200a2afd0ac0a11d4a35338f42c60ea6829a22d390c50b38a45ff818000c600631072381d100ef88a2b128fa37d91ab40d7a19c58eaa855fa1581423a0552129d11d557ad338767090ef212aa8e8f829a2145814563a3e0a688b4e43142cdc10e380e7a062d83bc90ea284e802c60bbe542fa21d505fba17a066cc8d5a03770957d0aac14d1668c3359473301d310ee8858c0274085f466be3d6e0d8c06de037c037d8157e9912508e8c1a856d89f3459202a2747af2a6094cdc14d1669a84e80273039581dcc8e8f42c60b1041dde8eee458729aa9207884610b180e9e474fa2b6c52f6b24211b48534447901c191c2c858c027421188c238508825c0cbcc0e980fff199b23a9d0a68864c1d570eab43a8b32e836f21b811ab406b10377037e92dbc3ffc6614331e59920ea78224a11290882087f021c010e480ec3aa81d4c3307074701d391d36aaae1ffe0ea7474701c181d360eaa07530cc1c14ceb311453b81d390adccc3a0e9cb30c198682b6d5c54cc1429a42b684f9aa8e21ffe0ea75983217703a742b6d97b4bc7509cc2f360e9308da429a2313d0c50890b02ce023d9168e8524126902cac49f418d24f9a074e42b72b7d8200a2d391ffe2bdf18a80cb5909300709039483afc0ed00eda475ba1dc5629e0ec64533a16300bb83144453b814301d7487645889214d15a00853e053f234d829a22d390c508fff18d4acb190b6c063003188391c0e880fd6432603e790b1805dc58a70fff195701c800e820f6a03e201f800fcc079c595d23e6d0b18b07214ce8fff1957a163057fc2c34453b8afb857e224485620ac0887ff8f9b829a21930654a8438021c8299d62888a6b056da4ba994922b680adc07ba07cb81eb04f9a044a594d21618162ea3561f340e6e029a21c5848d4a5cc42a302fbd8de4c90464e007ba07cb83e680f58328152c821bb91bbe8d5a06af835cc0d7c32820b63b219993f8a678533ac9f10b0c3144453b99ee87972299d0a68b144478d229dc09cc219310c7246c0209aac8933dd08da4533a18a10bb8058c18a2229dc0a18324919300c971146e051c079fab4002d5c67ba11b48628459302c9d8e7cc9691c7cae560a68b25716f4b24d8200a23690a68889e072d2397d0a5c073856800b24039d414d14aaaa448027307898200a2d3915340a9b07ab03dfc1f0c31ea0f2d08da43142269864668a37028e01eb114ce85dc02c60c51114ee050c168b0f5b85a7218a164568b6b0319038f81f3485dc57b10b4e590b21770175405d803dd02dbd0ddc8ddf46ad0357c1ae606be07cb8c76c6434b1f42d8f2fca038b0475457dc3cba080288da58ed8c80c63e6841204798c8350b181c5a0e2c8a6758a2214301c3cade74cf72aacc0c4c861a2d650401446d2299d0a68889e023c01cb963e8314b453f8c5110a180e5f568005804cf74163073741005169cb1d9454d02a6c1efe079658f5216303dd4299d0c50b14443dd21430157487a1436f21b811ab406b1037f037e80c4cb0e8189d0a67453baf36846d2299d0c50b1c9459302c9c62888f974286016300f48b1cc0b5819ee830d0231c497a16126372a4480cf7214d10b0c31bc453f82a180a8c192c12e488639591264420f928b0e141a07ca87972163058820adb0797a1e61161cb24a11b4853446bd01b0411ec8a5e4a15053442a30a9788eac299d0a688fff03e403f281c94079e47eba3dc80fd20e8b07ed0c5111f3e8a770535829bc0a183166427303c9d15b6248c12e821969196c8cb7432e2326c193c06500329032ac197c0660034301a200d300d4a0665019c81a4c0d2e0221091a90ac23179421c2a6a8200211b10b4c8c4f4b1ea5334166c0b3b059d0162508bc08ea462b25bbd11fc8bca022882d7d31c8103215b6c58a0a688a8f0ea791d598ad815b80a68b1564547829fc150c751e0b0c0b160c9981f5951c21f7262a22b5d0d098afb843aa749657dc40ae2dfe14d20a688fff076d219303b8c100511b4882604138226c089c2c6708d30401429a22d390c50ac34584ba1258125c092f024c01c240e520ebf03b403b5c1dbe081f075ba1dc51d8c8a270326017700b1830fe453f82a180a8c11d552e48c31c1af68d7e431321ab81acc0d9f0380860dc0c688ecb502f830bc0eb48eba579b2cc3846d214d111ec852462212c901d9704600a0d08da4314223d9115c09ee46d32369d1ab406ae035c01bf80d740df70c1b811a50c4c8c4e58740466846d214d10c50b09c185e0c3690a8404e603ad2bcd861ce08f65855235e91afc8d5a06b3036981bec070104f7a18990c145d1208d88a6744858c2641d74852902540b4810a4008ea43302326c0cd8b31e11b48a6743142c30d1ab40d7a037f023d912163099075d2c31c0c68aaa0031f01d692ca22f360294ad20829a229280c1425c93225053446b981b641bec08d742a4227ac627423690a68a509075d2c2a909180530046b21d691ae686bc579b0b30c1ab40d660765a1bf81bf660de11b488f646bd235ed1afc8d5a0357035981ae60df606b901c0411ac983708cd05344457014912a541180309e235a0802853445a72c1b515340a9b07ab03dfc1f0c0f8e03e421e590f7485160326017700b1805344314215b815748f77436f236fd0dc08d5a06af81ac40dfc0dee06fd01899189c9837030503de90c688b0e064302fd909cc29aa0f190534578c03f281c94079e47b901fa41d160fda07cfa289c60b6864605470a9f80adc2b5d456dab7d97950be4c5fe4301702b70753c23aa305153e6a168978ec236914ce85345812ac110608c88f70290023d95a4005301e4f0adb123aa4ba8200214d10b4c86604330a1989198c8c9b064f019400ca4066c0338833d8193e0cee1035a19c05da404ea04c503c9d0a5c0f4f51b3872c1126e0b7204bd2266912aca11208d888da4533a14d13a788a3b0292029ed11ec8cff44858be75193604392f31046c4533a313d0cb4a5d1464d828ec0a7205200290819800ccc0ce7034401a801a940d56062b264f011d4b00102b71d47829a229fc0a688adb12352aa1d088216f502c303c9d57dc052e07a7a5b0c2d681f7214ce85280535029b97f6c15b91854100108d885a657ce03c9d5f92865a465b232dd19360c9e03280326819560660066f01a600ce40cdb1035aa8f013140b5f519282e380b8c040c4210893050872284d42f2015b817ee93df42c319ee82002100508d888da429a216990adc1d4f11850751d0a4808f644858be7510dc0438021c823a90cc0866246632326c0ca006520336019c4193e069a1035a19c00818aa3c021082d7d391c841442e201264115e0552104701081533497c31acf0adb08950a67452b814b00a522f624200211b10b4caf84189f040042362299d0a6885a64627a13981e4eaf3617b0a29a814ae052c02948bd890cb48cb6465ba326c193c0650064d032ac197c0660066f01a601a940cbb0665019c819b6206b44752a8f018acacce021c82d7d165c097a447f21718126c08ab4206221f80852ac9008bd2d6a5c530a675690214800a422f374200211b10b4c865a465b232dd19360c9e032803268197c066003330339c0cec067a034c064f00ca80cbb066d881ad11d4accb504b01100095404a9025c812293960840c445f216e80870041c564808aa96b52ed28533a29b80a72b4ae115c16ca119f08da437f21c051ab40d6606b9835f8825c17442056a06b46efa19401abe06a6035f053c823aa2bee42c302b6d4b74299d191c0c8f0537014e54ba414d10a2c064c173da1c701cf40fbe07e381e691f2e85dc02c601f495cf80a675769a3269193e8c9b0328019680cc8066c0338833fc0cc40cdf02b70bbd82ef885205df121d517ed0adb123aa4b08533a14d114d42eee078fa262809cc23255b8d046c4533a14d140e88a5702960b408599c08ea4a920b259087229f342e2023f90bc82332044f82fdd0a8c0b4e446ba83b01ae68c4e46ad030591e74bb3d6cb4299d5a4085205c330a67429a21969196c8cb7464d832780ca00cab03300337819ce0686034401a601a940cca033901aa419b6206b574fa13981e3eaeb312e8a14800a42b7d60800846c4533a169914d42a3c052b814b0599c0b5f44752549012f48b8a02e3010e4126c08fe42062227d7464100114ce85a6573f229a854780b5f4c07224d80818842102b70100542fa041442a90158153040adb48d50a674627a14b010fc0c56426ca10a50992045a031ca11a90c0406bc5537991282362b63c533c2b6d3e6c236914ce853456f2223c81c7c0e47038721c590bb8058c16338b7c05cb08c8e0647829b80a7214f253e6a168840bc0d4a46a5a1a9915b40c9b064f0194052e88671033a081ad09cc2ce21c372e5602b72de78200211b114ce853442d32313d0a8c04e6070dab87914d40a5702960b8a50cb48cb6465ba326c193c065006558198019bc069806a5033280ce40cdb1035a23a918acacce151e010e4165c097a45afa23f9126c05c6044f8103108d2887e022d04298200211b15c3e866c466d2326c193c06600339095084754b44d03a4299d5a40852002908b8445c2a8c9b03360b4e903a4100108d886600673ad718200211b10b4c865a465b232dd19360c9e03280198019ce193c032a0336c40d688ea5665a1100095404a9025c893d13960840c422d016e808702b5608390adb02210aa604ba090832b090534464fa19400d4c14f202b70b5a81c3684e61252838bd59201c6611b48628567fa28dc0a380e6607b383dbc0f5885dc02c603d6d14ce853456c183c5909cc2dab4535029b85b828c9a464fa326c0ca00671066f82628464a056e10ea82fdd0bc80adb1426a4b082002b6590cb48cb6432e2326c193c0652066f019c81a5c098a1192810310842040142b7085f40828855202b02a6094da4b66508d88a674627a1939193e977c464f019400a4005210344819881a1c06a60475231590b3cb62a5b2a8c9b032d02b6d472c11b114ce8660034301a20564ca5d142900148411d4993c0220815b80ac221d505fb217b015b62b5e0800846c4533a26985a5c85390535014800a422d6c43362336d19360650064d0198019ce0cb7047521100111c8438026516dc903a2b5a515b692320800846c42d32b5110cb48cb6464d832780cc006660673819d80cf406980c9e0195011d4accb504b01100129e04aa0254812e41e7e848a4e582103108b405ba021c010710a0c889f06d5235681ae611aa0800846c569d2326c0cc00ce704752b32d088004a959a1040042d3219c4598e84aa0254812e43960840c45b9010e03910223a14cead214537053c940bc177c06a52352d410a8c9b064f019c40ce8b38a5a300a67453da81782ef80cff503a2326c19ceb36214ce8529079fab40059203d7a0800846c42d32b4080818887e02548223912f48439049b8132011d49cb04330a2e28193c72b6126c04384aaf061a57af0534564103cb91f3c0f9a07370b3a10ba2206b4328032dc0cc406a60a790b3a909cc0f1a503a219b119360c9a564d0adb13cda96e8533ab23d162e07c943e52b0e5648410010b4caccb4255012a409721cb0420622dc9148422d82454100114ce8a7b5665a9744485e84a904d5010310870223a095404d411951cb082002a6bd12f4887e2c2f2ca444bd221f8126ea72608008a674254014a459668402043f01170596c8c9b0667819b04580a7260cec067a027509fe82002b29119360c9a033b019e8081884ea049b027fd2dc2897a4613822dc2ca2817a08008a6742d3219b019fe207444bd229ed126e09360290072c108188b8a39590ccf033608b00396081d251aa19334ba10adb57e92c3a164501f25537e843933dd2aad437f237fd1ab40d5f06fb0377c4b6e972e0bb8058c162a0b1f50e88b14e080288da4533a14d15888889b022701cb958ce046942a301ce158d28c8e0647829b80a7227cd42d102b694ba415b815b6b1821ae686bc46ad035980ddc06fe06fda0d9829a2b1590a8c04e60234a39694b66248c12e82580545ac929457e81cea0adcae56080288da45a7218a117fe0f3b4c89237d91bf68d5a06b301ab01af406bc08eaabe396208b0e8587cb0f60a68aa2942a3283482b7244883cc22b6c57e83cbe14ce8c8e0647829b80a7225d1431f053447ff83f580e400741076d03da80f8807e003f301e711fae8f9b428a0163058382c0e4a7921a990ca0206b42e88912115b49f36080288da429a22a3c4a1a86fe46ffa1c051ab40d5f06b3035cc1abc0d7e57c72bfe1605aafb95f8c3ffc4890a834056d01f690fa88b0e14110a0bd52e60d2a464d81981426414d114fe0a8602a304755325825c906bf2afc431368366161c282214b9a8e585a722eb8176c2dbe080288da43772377d0de28d5a06af835981ae606be03590235911ae88ae0457949c8533a286d5eac17700f900fca072503dc9592c16315cacaab92cc4163107642b6d5d3caf4829a410e55aac19312aacadf45714ab5415ca8ae9c575e2b5d15d8014d10f10851612aaa13981df684420224a554c0cb48cb7432e2326c0ca00652064d0337819ce0cdb0341034b809882a9d0b5422cd95accae2c29a414d11d168e57432601458139e2a27525296018533a147809342a4954d38a3950cb48cb6465ba974519360c9e0328019d819e40cdb0cb206360e58414d1169c862842f0817881cfe07e943260145856c617e2139e875e1d4c2b86461d8588d547414d11d56864c029a2a6a0326628fe14b4a66b95b6c14d10b0c28360c998a13c51fc296e43280a5b456d60ea60755a3a790c9828b514b32273c09cca5c20b180b16146a81f590fb884495417aa6f8c53c37ad1bdc8d5a06af835e823aa68360a688a8b05478684c807c3c1d0f10a33a0efd089f08d3045255532a6915a8a8dad524c11b154d2236b159ba19400cb20cb70331033f80d0206960353011250894a4750221021fc0882043a52b7a23ec193605a4433602ce84bee791a08008c9f066d8acbd12fc8604060581270c814169919b60d4704bf212f9187e893a4a170a67428f14ce856da84c82e8817640bb82b1242c30ac750fd8aa3e1f552b180755a2c580fac8adb559b2a3e158a82b6d54742c5815b62a2551bd2b0f47ed2a8f87d5c100511b4ab04444d811381cfe07264815a1bb91ab40d7331232b0143f4aa8f87d3c1699189e902b43772377d0de28d5a06af835981ae606f8038101af81bfe06b208078ab8917f40bfb03aa21fb1187e91d5156e01a890d4887a6464d819481934066e4161060c156183aad0fac91d5056daad9846d214d10a22655614ce8534552481e21559a981942a0814441e9ea5f752c7897e502f410010fb88b0e141b0a3543266097e425f211250938a38a547c0e9e48ea82b6c54d22abb03e822c3d46f414d13032851107a32a9592fbc14d10bb8051624c70df646ad01bb8b52437e831342839323a189a15b69e6a334e2fde0adca6a60adca67a14ce8a3e498f0b4e42f4017a93fec14d10a24062650650c4e8314236780dfc95f64b4e40b60c408b730c430c7e15af05ca155d046c4627a2ceca864823c31141699189e8c1e030803159180c2d7e14ce84e414b72a3f8506c284f03282972823621980331e5e2e169c8baf05db8b6f8627a2d2d293c2d2a0bb20bee02fa02fac17567286201e86fe46ffa35681abe06c606efa2738533a3b9d09c891a21acc37ee1ae6a5b346ad01bb92c8410e525d410010d30869a469b2326c0ca00ca7032d01988194c284908930d7a435f235f91ab40d5f06b3037ac1bbe74fa14ce866c466d2336d4b1e0c9b064f0194040bc8694034b028f8147e974a08d88a67428f081ad0934065004bf260e9196e066212c0a05e82c4205b856daa2782d322dd84654a73c12f50ada546d056e0f75056e545106c646c7a1b211ab40d5f035881bb80dfc0dee06fd046cc32202fca4b7e14d20ec4a1ba326628fe52d706984bed869a8294a4e184af8c3a85a729fe1173c938a12ce5206080085a642a4815280a980714073501d840f540f7b03df01f000f820f8a07c583a6953ae11a5029a23dcd53fa29f7454582a3c0c98100f47c7a684d162c0f7643de2a7ad4da417440bb80bbb07c7a3ba940b63dda0a68a9ee42730a6a878bc299d0a4004391426aa70453dc95541f1e8adb53c70d2a4695a326c193c29c443470301c16562bae1eeca9df03de22c58c474313d505e8d2a464d8a7110c5229b342ce14c48533a14d10c8c064807c7a1458234a0f73429a217700b1829aa078ba139907d4299d0cb40cff0e472a3d04474313d1a9429c0392109ab111d0c1e18ad29bd4220a0758236223a90cc08c9b069529b48627a18890c428c0730970adb31ef0b2b0603852f05a3c30285afc25e9135e84c804c78974444742b6d2f141c18533c5f86193486514bbe2326c0ca4066c033c0723919de6362532e24041185299394c884018e92a2fd90be2a07a0a68854414c70a5e408028726055fa15810ab0541e0d588d5e4359235681abe0d6609ab97e194278a0d851fc296e4328296d836f21b811ab406b10377037e82d4885560e9087544f9b06de4bef961d85870e9f83f609f343c448c75101ca3f023643a3d52da3aae0e92a5d00e910662296b0a67450f26e694b4a3db9466ca5990adc07ce50dd295e42fe091a80892887f022085f5031ee3eae08028b4e54a7a1258125e0ede0763291a833dca8e5043701d6117ae04d04ccc199c8200a2d3952868a9a07bf81f1848d419ee5472821b80f028bd735ad2909149b81f38522e246a0cf72112551ca086e043f8110451e61e0a14cea8e45496a39181d0e28d312aa83bdd0fd88a1e332b29171491a91a833dca8e50224a21b81cae887f0220a8f39235011250894a880443f81104333897d410eaa2d2931ee0b162a230401446d210d0086c246a0224aa39410fe0441038625f5017ae0b4b459528b7846d218a10b24059407e3091a833dca8e5043703c2917aea2de0d4494b81a8f065a432e2326c0ca40660069702d2d331c2d2a132c29ee2fa80bd7123e0b4b8236219690cb88c9b0329019800d100d2e0c7682d2d0b2c23aa50a410020ea8075250f3084b081928d51426293dd417c299d0fac8eee43e82287850568650066d8351d3734a2d44f8a1f420970053454658a3391454a1e651228f5b545a98f482d32313d17f40bfb07b7016a016ae28c003f6215b84aaa1d522a5694b82a5d053443e603dcc51728a2a0e9d07ac07cba8b085fba5f102b3419690cb88c9b0329034b8ccbca2b80f9ca2460a68864c0807a1bf91bfe8d5a06af81b181abc0ddf03b101f381ee60a6747cfa5205130e952112ba889cc44a20782478d23cb90f44a5d0428f014380a5295fa080085a65443a249c12540762543403abd0adc230a50e7286e5235011250894856e11850a1cc0800887f0220810312fa804380c7b8f0692350112510fe04410bea063dc74f466711bd68dee46ad0357cbb6491a80892887f022085f5031ee1f2608d8a46a0cf7211250872198f42362313d0cc08cc754022326c194e04880338834a81a9e0b4b459d031592ca20c6e0999044953ce044a92bf25d0834c264c434d45858533c11b10894a84829752475317f04004224a1129087c043808190a67453da8d4119fe868246832326c0ca40ca70330019701a5e14f61695066c4a5c0cdb858ba5d384c3a826c4c3419801a945f5a16968b4a45958165927b419880d2c06a6492f0698434d2326c0ca00d2a03532564864fa404124fc12804f7425985b7c18a10ddc8ddf46ad0357c1bd60dff081d8bf78236223690a6886284525014900c6888f6431f0242c11d4952403302331d19360ca706950353cbda41981198e8c9b0653834a81a9e14f2169524d716df04b102f80130130907492169c862842d802e6c173c24d745f9218e8625c1b1929f6363e0a688a470250099f864d819400cc00d4a4bf705344298817c432e093b517e5053442980221ccb34377d49925d8a169c8d870381025390b8431ee11b485344314214f814fe0a5f052f018d111ec85ea4a33056e42310a6746470323c14dc0539053b897450c24402c78d419690cb88c9b0329019801a940d2e492f19ff14cf27ab13d487c9820029ed10c0815ae459705cd91056115208d88c4f462b22cbd183e08db047d8140930d222ee0a68864c4e7d053442c402c384f448f9f43e522a192e9c1620161c0f9f43e5296ed2e9c1840ca9410e0c5fc161939d411b111b48a67429a218a10970275342a3029f80a8804e604e783c690f04a48c12e821969196e865c464d819400ca40660067381a200d400d4a06ab095101a5c14f207cfa9d7918d40521031a2974514ae0529047521e8911ee0b2e0617816911696859a02c3018991bec8d5a06bd01b041b9e0e07047b2322d17be0b3612bd07ca82362299d189e8c564296097450a4008ea4c9e011002dea93d208008a6743a729d0514dc05390a79281784ba2177c06a7a329c198e18fa04bd210014e7624750819273842c309ce81f3e85880f9304d41315182b08010534428b25cc829a29ca50cc08662464d819400cd80d2a035101a681694a6e607cfa1458166c97ea4e4a8c9b032d034a8a59c10010a688c9a065f019980cd40676033d0345c1a3e069806a5097ed0ca00caa032f019a419b60cf30685034781a7e0d47137303e7d0a2c25fa5375a980d080426f905a5a34b90ca4065c0a6d810010b4ca6a905afa60b9126e093a0c1598bb8200211b1492a08fa05a5223a908a88d2e445b015c80ca40afe432e01098224c10014cca07a2535189b7c2064169946d618c352a9a1885097c8b7a4a17040042d32313d4bf4a6c904bd225f9301c084e0425810a016be8b7302dd01f2515e4a4950595816580b028c56432024f48200216994d6ea49505a5234b90ca4065c135c09af416be8b76466b05a6425601558097c8b8b0b0326ae0801040042d322d2d1a5c8652032e09ab016bea6a944250449829008fe82d322de816f698c20b4c84ac02ab012f917160b360b030400429a218a10804266b07cfa97e94ce62687441b810641276049c049b03cb90f048a4703e4a9a2015e486020304231a80c688a5f06178972525e46644be0c11b114ce85a64627a25e912fc980e04af22d7d16e605ba03e4a2bc933220b2b02cb0315911d48a5a0220048a8236222e90b38048605a5234b90ca4065c089305a651b58630d0c4284be449da50b82002986c081897d6429a234ad1a5e8c9e065381aa41a0c265407cfa14584ca2a5fa445b97d491b58630d12767f160a6885a6428b097e94c5e04ea1324224ec49bc2d7e08d88a6742d32313d12fc980e05afa2dc816e605ba131ba29a814ac052a062b223a9498818e614ce8c4f453da1401184e0c56431c02bc83e4c11b114ce85a6424e097dd12f4980e05afa2dcc09e484f14535028f8147e09fa0475264f03932858142b416c38200214d10b4c840204ab025e9097c8b7611b582d7d1f3e85c605c5814584bf4845c02c0216050a028ade524a813a913b6055015e504004206210604bfc859c2f83046c4475223e8c7741a58beb497903e5428f8147e97ca0b4c897e425f282c112749636189e862843362336d1936065006a5064f00d2c0c5642d2218f8165417bd0c69074e458ba5c1923519fe82362236914ce8c4f4314214780a42052007972315911d4863e0485a4ee858b981992d9a5ac8c9e189c92cb0a678200211290892843846fb25c103e522c383e4c14d11bec86fc46ad0357c1af40db6324b05290f45053452d2096cc4b788a864b5925ac429a229fc23aa992c2d850b4e462721899182c469e1ae686bc46ad035980ddc06fe06fd92998b1482359118c127d094b92998200212a010fc62c24b2086ee46efa1bc51ab40d5f06b3035cc0d7c06b23047205e0bbe20b0830d0231c507c19690cb88c9b0329035280d045c5a298e2d3a14ce852a4b130ca644ab8329c1a6c2d7e0cd88cdb464d81940196e04494225221fd2b7c10e40892890f11d5178114cf205f0c69059849b908ae4a530401446502c2932c08857246b040145a722619130e84b1025814f48200211b119340660430b0c4e431322e78a92c377d1abe06be08ea97158627a2d2d16948b2b26410a6f0c730b6f46fd22e6c0d6206c8130d0cee0679974a820c044a84bd21358447414d10a2c90420d340d4711b5862286af26414ca441005169c8a9a054d855e846ba7be84f741699189e869806a5251c834d08dad035c10e4111c887e04d588c9420641005141c8a0f4216096e8467a281827c43728565410010b4c8c9f034d01031093c2d7e13d4312e11b48534429f0297818f6859811ed053445250182827c41b184c34944513dc23690a6885484507a1490825414d10c980bba18970c5643070b5f841f894e8200a21d80b30090a441f189e83080621846d2120043d42d390bac05da16df083f491d05345270062885cb0b5f8230048e846d214d10c50853e052f0297c11ec8d7a46bf235681acc0da60380827bd0c1418d20c7c315a16561740168f183d1a55046c52780c4f8236219800ccc048a11d50b3702ce14aa926988f6846d237791bbe86ae06af8362c1b5606be04b7023d908c014260c14312e0a3c29ee192c06490c690957030a0501821e068e1313c84d2422b248e8314218d1183406161897063442f5018280b3031ee11b4862842d00121018f4166623aa233e1abe0d971317059611fd0c0e15d70bce0b7d046c447d023ec20e423a9121e090e0853151514cf18eb0c4d0534428b0c4b8200211b149608c9b064d01980081888ea443f82cecb23411b1195e065a0a8fa1125193e8441032819138236223ec08f82bba162e21931241890348c44313942fc189a19348c9f464d819401a5406a605a5a91c05a542d2d1694846c4627a2cdc0b3853260a68851648fb049a32390b4e45c30aa6823623269193e8c9b0328019680cc4044a4a5d844986f5a37b91ab40d5f037f01bf0162e4a6617ee9c87059501bd90ac406ae06e505668236211290892886f331f06503017046c49aa0c4f82362313d163c0b1f168d065a4bdf99ae82362299d0a688c4f423a028b8145e0518028c814680e220730039903aec0f500f5f03d881ec81ed607b6046f89119142c0a1e050d81ee11d2e87944326091250adc3d5e1eae858c1075a0e7829a2169947fea40903dc21930482884e604e781e291dfca430464d2193919360c9e0336019c40ce8232a0e5822e39199c2b6d20fc10010b4c8cff434021a0519360c9e03280339c0ce40cdb119288ca808189cb04254a3338200290600818a325421c019c920fe112a0952087e0224a5ed44d7c3d5d0adc20b4074ba163108c41628480686fe5047235680c3052b214ce864811b5a29ed2e901a6231261b7a0b142193094ca5be8e92c299d0a6885a651c808e700f70864c105a03d5d0adc23be11f323269194c8c9b0653819b019fe0d36025f229ed16be84aa03c5213991d54299d479823cd04bf212f947ba8698464d833fd1d5c10010b4c8b4e45afa81740b8804ac077f2103117ae199c424e08c991bd68551323506ee16df23ae14cf0400429a21398139e078a477f281ad0ca00ce6067508c94081884a9043f09af856d88e3447628c9a464d832bc0cb4066c0338825f94654093b021d044a8533a8ea012fc8cdb432801a0414f6a17142c60e978200214d11274093b049b81e5108188efe45238108417ae1bbf33390a674324029ed19fe8681464d819400d300cdb06a388da8c61c1064206416181eae856e46f90400429a21398139e078a477f281ad40e886500336232dc19cc0c9b0224a8c941934087e08190534474ba8dd00f70864c028b0846141d65a9214ce8534461d819200b102366104303bf9139e68762db4169a0b4c9cd045bd0622905905a68533a14d10b4c8648053da3a5d19fe86804340a289c0a220c9b064f019400f288f3e464d01a6019e40cdb0c6a059490584299d14f698ad169708da429a21868118e0b170313237d90df88dfb46ad0357c1acc0d7a06db01af023aa046942a4222b8cfb418683022189a0800865a033601125109612fa17141362169c8deb437b235680d5c06ee06f308a6c5b7c1699126e097e45b904cc8e408794849b010e04cbc11b1166c0adb05a3258450b2c663e461a07d643f6053c91a948c9b032d034a81d568b1603ee22cd815b60b464224a1104a92416280b18075445f706ac46af21ac91ab40d5f06b3037ac1bfe06f12311195044f70deb46f7235681abe06ee44e9205e0bbe053c91a948d4b43532353919360c9e0328019480cb40671033c033d80d120cee034d019c01a1e0746111201d300e4c0706074f23a7d44e29d4f02b0889f01d1ea26d02d322d3929fa228210eb237ad0dec8def46ad01ab80d6206d006f381bf81adc06c006cd8369c1bae0de60703036dc45360b6f42e208af85afc62ed126e25ea08008401446d214d145500414514fa10840ab20a860206224ec12f4894f11568663511fe11620c50860a0623018d117be17420800882a02a9010310abc8aa7059b02b6c10fe15aa08008401420a28a60b71c15440bd00c16440d05a642e202d7d1276097e45b908a3c0e908438099d08da429a218a117ae0a4702a4268c4346e198d4d1c0182811ec85320c6906ac46af235681abe0deb06ff91889136882a829348d5a037f046211bdc8d5f06c7852054136261e0e94a24f0747a89a90ddc8d5a06f5a1d68a7e8875908028b4e46f5a1bd91bdc8d5a03570357c0d5806c406c785205130e9521112a82dbd129c8b9f041f855e8200a1544094821190abd04014b808b4e8200210050b4ca22a04eb0635016be9c8e42e2065900932049c03a42103132900421020a22369169c999c45eb8154810ee0deb437b235680d5c06ee06cd837281bae0de605b7a1349159ea20642421afa8200282c144101cb04e4721851063414d1169c85120515814500c480e964747a3a790e94a0b0505d01d2133388bd706f5a1bd91ab406ae03770379844101cb04e472171009320b6f42a88b8782d322dcd061416e0170e8499391d053450d3a87f443f48e8a428b0e4b829a21c910a2c382e43f0a0b40f71053450fa21dc1145686060a68a1f047b9214583a6487380ea405344755a144814560514074b21d5040bc177c0a79235291a9c8c9b0329019c40ce020a5039303a3d0e94a0b0505d01d2143aa66723338864608028b4e46f5a37b91ab40d5f035621af8200a14d1169c85160b7ca289c0a220e4a074581fb00fd0079e47a7a81782ef814f25058235291a9c8c9b0329019c40ce020ba105081e2133388deb46f7235681abe06ee06df81581157e855102a902dbd0ab2105242e20e4a03dc01c901ee40e8b074501dc00fd807e80a79235291936065a10cb8eab8c1516bc8ea7847543420218f0f1121160c5105ea23450adb10c20748856da18485fba37ad1bdc936806ad0357c330006fe037e20d98ccd840c8225210e0087263420ed20edb102f18be90a70b4e85a721ab10d649d2246ad035981bd60df6037882fd9189ca14c0c4d08da45a7218a142308a2e051b028dc0a380710038901cc41ccc075e07b303db80c5c0c5f0a7925df01a9686a6464f0194019ec0cee03a62852c420a0b4e46272189941de8dbf46af837b817ec8bf742e618fb8200a2d390ddc8dde4378a35680d5c0d660363036980dbc06f806fb036ac0df406b202b022afd189c862642e08173818360c1a44ed013a8423a0774509303cfd42520414442d8216828341005107e08af13dd04004200a27d813fe8c3a44ab015600818882a082904014a40a261d128c085b08290628508521bb91bbe8d5a06af837ac1bec0dff05fb22fdd189c8626431d11a285a7283551ab406fe107fa1bf11bf48d5f0358837b80dc05112189c862648d9883bd2eb42fda41d620d546ad035e80dfc11d51076031390c4c9910105182d390ac0a0ce157f20e00803040143772377d28aa4f560802a0d546ad035e80dfc11d5106ca37e91bf693784358835980dc006bc26d50b4e4314231394198189a169c86de06fb01581157e8c4e4313217040b9c2dbe182c060a24590b4e4314230bc0c3248ba12ae049c028121170206410010b4c8b4f05bb0646509e489560453040c82d3212682e5c1c8e44c502dc8c8e414d10a2c3a5e17160b8e13ff0400425f225f912ac049c08190c9b19cf06ac4359235681acc06f129350534428b070686dfa5b605fbc7489329005e403c4212682e5c630608028b4e44a30251ca75452ac47b416990950172e04bd213a816ec09ff45c58b5f85a721bf91bfe8d5a06af837ac1bbe108017ef20791dcf05a646a521a9919360650033601a6840d684be44bf23869095458da1c3e164b5035a1940340c2b6ccd8425f9126e040042d3225f9097c89360255012a50304327c19b6069a04bf224dd02ec37fd1abe0ddf081582fdd0bd0643639ae2d7e0be226ee2e38299e0b4c9cd816bf040042362299d0b4c8c4f47ff87a2139b81e9110152249c12540e0e072702038317c866c466d2336d0cdc8c9b064f019400ca40cbe0330019981a940672034f01a040d2c06a40310a1889180e0c56460f0307c0c800c7f045f029ed16948520047522f2c0914888b133504004236216993f848817044b038281c9e0731039a039dc0e7c0e86023807f143fc02007464d819f80d300d4a06ab02d7d3ac204be45cb0255c0b9204aa0310a351d0ca006810f5aa2ce83214299d0a6885a64627a19b019fe06a204bf212f914f6862143112392d0932049a04a7828ec0a420c1b05cb018081cb68b5f451381a690ca006a6062b23078183e0c7f039ca3979169488c7056d01cd911b49f3e0a6905a64627a7f411936066c0351012f90c42862245cb01900180e0b5f462b21a690ca01a9a0b4c8c4f433f01a6016be9d61025f2255c09540a5b43209f6082d3234a939941a5a080085a64627a7b010a92054a02a6038980e280e6a03b081ea80f7c07c107c582028101e05ac0f6521808180e06060795a7da43eec1f904fcf02d1d1a548696464d819401a940d47062b21900310c313d0c820c5646a52352d19360c9e033601a880d4204be4310a27ec166c30ae14ce8c4f4fbf82d1d3f0c0621463f831592ca217491a950a6743512351d193606500c9e21a04b26411b114ce8d2a4697a326c194e0660068305930475411b111b61f6c464d864f0168e8d2b464f032ec0d1c7daa19740d1b045385768627a16583ebe0c564a922352919360d2a059d82b6c5a5411b111b48a67429a2313d3de20621460d831fc0c800c1e060f81ef10f408a1f0f9c023a90cc08c9b0336033fc1a54097e425f229ed16948e9a424c8253c14760f73456d0231c3a5e8b16053f029fc0a800a5e3dff0a67429a2242c3e3004be43362336d19360650065f019980d020696053da2d2914760ada074d222f81ee688c7024522c5808800f174273014b83a5e9d47425a0403d253a6492129e1f1304bf219b119367be611b48a67429a212643df28c9b067f834a814f68b4a474d228ec1ee68ada046382c583a5e8a7e053f815003a9e08f64457013e908d296d91b4f0cbe0333019a81aac095e445f07b491354122a08d88a6743512351d0d488c9b032801948197c06600333019a80cec067a06ab06644196e06810337023a909d4097e425f2296814f6898f04cb07b49183e05004243088e8627a25793d9c8c7e39411c900321222f8135c122a0c448d464352232780ca40cbb0347019b812fc849a39cf04004236216993d609d61025f27571172c0432043307920310c299d189e8c56452d8148453dc100108d885a64627a739016be897e425f21a610d32869a424d0326c193c06500351033580ce806a60310a1889180e0c564320031f8183e1d1b44330219c101604da12bd05a642d702d780e42074205ab8739012fc849a3a37040042d32313d3bdc1e6442d702fe80bfc072103a1016a016ae19954e7201a891a8c8d4744bf212f919360c9e0328032680cc00658033401a38196e0681034b076413b2605960206210e81096223a0800846c42d32793d102e0897044d0201c3c828d464352232780ca40668034201a380cdc097e4f2102bbd16f615420800846c4f1fa10c810cc08060f20a351d0ca072ba14ce8c4f462b2296cba343028c81c1889181476e20b4c9dd90f1b2326c0cd806a2025f21885172c7612189e8c9a03300345c0d300d4a0f05878b00c449df032ad040042d3235191a8e86a4464f019400ca406580347032dc0d2c066e05a3a25f9097c9e130206212b010960b5f460502dec15e4999a111d04004627a1068106e0576457922b7d180e45fe0800846c4533a1699189e85960595823a918ac8a5a0ef8235191a8e86a4464f019400ca40cfa0340819b814f6897e425f229191274049c0e688b5f8310a1838ec24299d189e8edb0c5f219b119b48cdb43372326c193c065003290352819f40681034b01a900c428622460381818eccc100108d88a6742d32313d0a94054c07c5020280b521db84351235191a8e86a4464d832780ca006520330035280cd0068e0340819b812fc893f430302bbd15d688fa027702caceb8c299d189e862143112301c0c0c1da5049f825f90cd88cda466da326c193c065006a5033e80d0206963b330a674627a333d0cd08669464d832780ca00d4a0340034ac19f60c564320031fc14f68b4742cb0a46820021068106e2bbe0800846c4533a2d1d15dc8aeb441b024fd08a404ee04752122453dc11b114ce85a64627a18893ade8c0a0603818180b2c0b5f434c21a6919360650033e033fc0cc406a631b908ea4c6c8c5682d32313d0c42862246050301c16be8698434d2326c0ca00d2a0353052745a3c19b93ab08652060381a9031141699097c9cd845cb19368627a19b10cdc8c9b0329035280d480c564307062186bd24ed40d7c8d7e46af835981bbe07013a4b192c0815874f123aa8d7a46bf235681acc0deb03809188822008ea829a264b00a90902b036ca36dd1ab406b1037f037bc8c4423691af4104a32f308c7058b065e50a128d5a06d5a35cc0d5c0d5b06bd983388159188836503678c4241ab10d648d5a06b3037ac0de2102b17ef040042362299d0b4c8c4f4e72025f9097c89360e7a2326c19fe0d2a0351066540c42862245afa301c0d32869a469b232780ca00ca70667019880d4c0ca6062b210310c800c7f04270212c14f68b474245011f847541699189e869805afa2fe80bfc199546a3232781976068403470154015d68aef42cb08a782d3219b10cdc8c9b032901a600d48199516bf0c0a049b8188933de25fa39a810021a6c840c46538ca684bf212f9126c04ac081905a643d883dac2c968cff4340a326c0ca00698066d8351c16be9cbb097d046c4627a2c78163e07d145a3a302833fa1a5a172c188608d885a64627a2c78163e0fba03f082d1d16be995d1a5505a647ff98e2865b888e833a04d982362299d0c9c8c9f464f019400ce8066204752110014ae26da33022d3a08d88a6743300339c11d48a57022004da8627a35281aac064218ad08da42d002b29159689070b3304004e4685a687ff98e8854b015300f500f7b23070b3729ad09aa133506e246e3a35680d620deb038016fd8200a14d1169c898e04e78291c38e88496049781da01dae0edf0d6e099f8200a236914ce8534431426bdc386c858e02c9016501c6c0e77073d03b381ebe07be07bf81f781f8c0fc703e922b290dc88dca4373235680d5c0d66035601b280ddc0d8e06df01bd80d9c199c45f9a19180c980a8b02f606a9d1f9495210437021dc0b100ef2456d8105109c804900210867b93014983042af21581162c0aa707d7a2cd8c4d41005169c9bb70e10a2a6c0a9c0f8e0d6b210f038568d5a3847053442d001b901bac0deb056526671192e16660dfc100f35cd0401429a22d390c509bf445138702117fe060103a2018b036501c130de804f88200a1680115e04144356235791ab40d5f0372037581b8c6c2e08029be00dfc86efc3338900f437f237fd0e008d5a06af81ac40dc80d5e06e397c88200a23690a68889b044f1bf383931bde827c227b912961be946ad037ac0df0199c43260325c60bc1b880dfc100f0cce21bd90d5c0dca06eb81588d84c369935b4369e0802853445a7218a1377e199c432602a2c151e1bc445ff8180436501bcc46d326b3d1ab40877309504014de1a27bd12940414422c21ab11ab41ada354c6b0e169c862845ff8180427c410051bd686f646ad01ab80d580d9b0cb984148200a14d1103c0410040d06e4115160a27050f866711bd686f646f7235680d5c0d5f035601b400dc406ee06b70369c1b940dd706df86e7108786b120c5085a0022c0158836120aca4dca218b02ccc13b013e6894b35c518b2317d05344d920667117e68646032601500151e0c970325017b036ee100f437f237fd0e008d5a06af81ac40dbc06e406eb01bc81bbe0dc736150a6745a7218a10bf80bff030081c881d0c076e03db03e2c0fc40fce07d5a3f690b101b280da0a21b809201b5e46e5a6ce01abe06d409f105a00dab236990da88d5a06af81b880dd86c2e14ce89ef425001df109c81b4802af22a9c0ab00fb7459b02b6c33dc989a306105a0036f236f91ab406ae03710375cd85c1680359e04f84d9c02b3d0b328dd646ad01b88d62423690dc88dca46e5a35680d5c0d5f06bd01b041bb40dbe06b7823d908b0936d458b1ac9821e06b3c09f088ae1d5508da45a7218a11bd686f646f7235680d5c0d5f037101bb81b4e0dca06eb837981b7e1b0a45ff818040c5804f84d86210f009042b3e0b400599345b1b050abd062842d002b2d35f62b2a169c862842d00156416de856204a582b2d15948b87421e1af883142168018ec1666169c862842d002f18178e0632062d065310dec86ae06cd837281bae04d14565210f02ccc128027d466711bdc8d5f06df855e85a722dbd0e4c0401420a215642af436691b368d5a035701bf80dec685a08028b4e42a703e3833d898a64bef06e486d321b511ab40d5f03710372cd6241579080285a0042d0215ccf041588565c14d1169c85a0064b8403d0dfc8dff4380235681abe06b106cd01b780dc80dd606f58377c0d980dc705f9a1588354e843c02cc82b290aa20b6f45cd0abf8d400b4e829a22d390b401a6b42a00325c201e86fe46ff237fd0e00870146ad01ab81abe06b106b301ad81b340da6037201ba01bac0deb037c036ac1abc06d106ef81b301b8e0d7e058da2fcd0ac41a7c42cca10f009a284d242632252c8174100511b48b4e4565215990aa20552021e02dbd182e0414447b211600b980b9b027c21190cb8c100511b4853445a7216803338994806f5a1bd91bdc8def46ad01ab81abe06b1035a035e80da006e206e70373c0ddc06fe06b701b001b360da706e50375c1c0c0dbf0374836dc0ae00b1b42a4268bd156c055102a902dbd08289a310d1b868e011ec891b0bdc8246816168b9e085d043c12150628422c210f009a49a04027b17418d1181160d16410052fce157a0ac42b2a11b48534431421680344608f642cca297818ec60be0c50843c02cc0681031a4326830605f52341868561ae68d7646ad0357c0dfc0dee0807999c8d098403cd08437fd1abe136d2795199c46f72357c26da4f7e0a688a8f0cce237ad1ab40d7a0b11a1f488eac629433ea86ae06cb0366ccb3c1388088411260ca00d470c45046c4627a11d011be062a33d10a5e11ed0534431421b680dec054846450bf28951866e856d866b822541005169c8a9a02a70acb8b25a1a011a0c8c9e065381a501a5e0b2f16970b3f091d053448ea85dcd130e8d8e46c7a668d0d5c0d5f06cd836d8133e84dc0a91040145a7218a10944101745b7a1bb91bbc8ddf437825dcd1ab406ae06af81ac41ae606c6036c81b081b5606d806f501af80da4148148058475410ac042c0467a17c920c08c8a0322048e8cd70449845f88cf832d21971193606520330034b829d02d2a0dec9522133f0d5a06f58bf78363236391ab406ae03650366c098c267e17ae4c4a10de23aa08d8847c087515220ded0b4b4cc88b4a82d32313d17f40bfb0c4105960595993c822088ea82cb104e86f5a1bd91bdc8d5a03570357c0da00da7037e013e11896861909d90b6f43772377d1ab40d5f06f5837fc201e17ea0a6886d006d5014250a148a1f13af094a043b84d2828484ec8200a1ab00d940d9e020a2262cbacc1b281b3c098b09bd04c609a306ca06cf180f8533a27180934603a165c18e61b140daa04b70509864d869884eb09de8533a2878747c18850c44860e06038c56846b25b3c82542f6832142cd80aa815fa0ddc86f146ad03598b7342d390c5085e102f10bf38356235790d648d5a06af835981bd60dff037890288627a3ffc18fc2f7a08d88c4f4330035289a946120356418e462b4188519348c9b0d450c9a464fa326c0ca0065a069501988a59c14d10ddc8ddf46ad0357c0db206be08ea8548837f21c051ab40d6606b9835f823aa11a631d436aa31ba299e09c8299e2fbe2dbe1ffe066c034e025e9097c893a174f066211d50534428b0c4e829a218a10a2c466a169c86fe46ffa35681abe0deb06ef840b85fb45ecc807c301c31cc181849fc61dc20641bb91bbe8d5a06af837d81bfe60de16fc2dbe08948449420c98bf85a5a2d291676544208928441043f85f5016969510169517d416970441059d961186e7a35686fb463784efc19b00d38180e05d3897e8555812b0214c2d7d174e8698464d869c864f0cf2828f04cc847523159148c0a5a14f7093a0c6a225e909f8275a0b4c893a04efa2dcc4bf4100108d88c4f462b25df01a948d4f42062326c194e065a066386130224c1699307825fa131413321a8e188210fe1032080085a6424a18ab82d3212f912f48b76127f0a674302028fc31cc299d09c81de214ce84e40ead040c424e097a853da34bd194e341a080085a64493825e83ab421fcbea45f14565c14d10be2053105f9215211bde86b11b6f0562159d05260c690b2f0b490d660e03064e464fa32780ca006890687015842b4c35680ddc53f60a68846a454504688200a15b8310a162442b022afd0de2855202ac14c58c41853484c589bb836f260a91ab40a8b037716b4829a228a8c1541b791ab406ee037f0403ca7ec1699189e887f0224a196919360688034c0352816be8c56455582ce817b415b20800844a4211044887ff81f811de48bbb1f2f0b4e4a40a261d0962549a0a6886284377237791bbe8d5a03570357c1b340d9f06ff85b880c6885f12e8b04b116df05064c230d7382508414821f08ea860f8c568356041487ff87d486ad06c68363235686d541001105c041609e304004206210c119348c9b0cad0c9b0cc1180e307117473061044a4ba1897e85d30b5f8314231390c4c860a23510534451385b1cc11c552c200413b027c4100110bc097a44258449836f21b811ab406b10356035e81aee11d5303306ac46af235681abe0d73035f0475446b43bb90b103bea080288da446b2235d08c208c6047b2115820a437d9243058a6131626ea0b4c897e45c7097a835314f28200214d11ffe085f03a881d500e98074e474d01d480e8c0748474703a6c1d4c0ea7475501031139e0c9a464fa326c0ca00d2a033101a9829e417d542c302f5c0adc17e80bf321930b11c1770b11c1560be442fdd1bd68d5a037705ad01d3e8b0e1d3d0d5a0ddd124a201f0c9a464fa326c0ca00d2a033101a9829e417c2169704004236234a91a5c8c9b0329032680cc0065c0206223a910de112a08288562043b8acb85fba37290d5c1bda299a2d2a089495ab16950c9b06a514f285eb0c7b8533a1390138e1dca11b48534448b012302a44420c673c53c85a5c357c6ffc299d138e04e21df70df646fd235680d6206ac0377178c8533a1699189e8bfa05fd82ff81e4c87a6479d23c3d0a520a17028f027fd13be867a464d8678833008ea82362299d189e8c9f4328019880d4c08ea462b228f814ac5df20d90548608d88660033305b90475410012ef8172b020621125105611220cb8972b43290323c0d0429ee14ce8c9a464fa326c0ca00cff0353171684b30186450742f5c17e48deb46f7235681abe06ac03770363ca90c2d391b0e06c606f58261d17e485c0129d056e0f59040146ef21bc50d5c0d6606cf81ac82eb2105229f037ba080284de442b09bb8200212682062867143392326c193c0c9a066d0103110bc095612f509d613bf0a7b464d8cff864d8c9a851f8a7b829884de86178634865ba194066dc31ec31a418e51a568c9e0d530b4e44b315278b6a8b6f82f882f7c4b7c3159254e34aa14ce84f2433c233c919360c9e06a501a00b8b4299d095005292e410a674627a19690cb88c9b0329035280d0414f2062b2295853dc299d0a3c049a04bd219b119b68c9b0328035280d0214f214f706ee4a4ba3568a4343ffc2e1c0ef642ee077687ff82ee80bbc3e6e08028b4e46b9a35dd1ab406b1035601b2029028987425902598a7a41458144e1e7a201e2fde1d74861a1d9716d80df90534428b028a877d4251c5b7c16990bdc064242b6226d915f65baa199606aa0b1288fe8286014a453dc13f8172e30aa139e04e80ee506c6035914e1859d848a8210840c8b6f05348533a12a00a5227fa17ac052609a3040c425489af85d31652835706ba86af8dee85a7216c00c508c5705e796ac8afe87dc87db22c387d54100511ae88d6422b0118820a424290d7486ae0d810401446d2226c089c11aa116e122a1af48d7e46ad035981bec070125330b4e42b022afd0ab00aaf09ef82dbd16fe2fde0adc14fd2c49071945870e2f83e922c387d7c3d6d161c3d7a0be42fca1ab408c623d314ab1bed046c4533a313d2c28169211b4853444df81398139e04e802a302a3814fc05440b49223c811e60e2f4587016200e3296261c950b4e4314259e11cf40c5e02b701d450fa48b0e02c403ebd1f949624491f81b791b7e937806ad0357c0c4c86f406f70186016de85f202f405f8846d218a12a7896554733011d80c5c040145a7216800adc074c47ada2c380b100f5e47b925891247e06de46df24de01ab406ae031321ab01b940dd7030c010510b320b6f4822015480bd02b3e2c04960d0b1a962782e90b5f82362299d189e8520029094aa82900a7b82362299d189e8a2f028c0a7b8200232680ccc0686034401031091485610427856a82d3216912b088ad742b5256b90b90093716bf0401446d215b82c48923f036f21b811ab406b10356035e81aee49ca1bf69239251916234b0e96248575063982b71621874f21620755c2d390ac08abf42a89517836f21b811ab406b1037f037e894cc24d8206414800872266e2b088b2e031c11f082d32313d177e05e015af0401446d2226c0e4c88d7435e235981bf612830745a162039c457fd0e748b0e0e7115fc4587816203e8452982b700718039c81f600f5c0fae07db01ef01d940f0743c721f711d3e8c4f431421f4108840adb0aa9815b82b68842109b6a357c0d7c0d8606e30372c1bfe05620ae3855282b9a14f202d222ca816560c564ac2218f819360634432d017a80890886e0acd04004353256a50ca00438064f840c8200a11b111b4859a059d823a911ee08f6445f82359091c8d77442b81ac40dc02afe161c0faa03e883d68acfc18a12794137808d984b4d0bd45372189e8638063704ce832e21948697410011a9486a6464d819400cb40c9f02242112910fc54f6166c0fa602002299d1d8e0f06478da3dd81c5c0e6f022102b6c2a9415530ac62323c29e495844aa806a682d2255f42b088c9b032d0349c08908439165f0c4f434301a201a940561062b217b856bc11b114ce8c4f4597018e018dc063604752295c2ad88c9b033301a180d10048a42b0815e82b54100114ce85a6432d033fc1a0e0d370224a29ed10bc085f025e025d80974040c454f81939194c85be064f0329c0ce80d3604db22f6c5afc10010cc08662464d819400cb40c9f0224a2178a9ec10011a548d2e464d81948193406860344019700ac2044942b52109010be10320ee80e5602b7054c41df48e8f4a9983bbd161c3bba2506923f251905881ddd06fe06f7102887ff834e81a8e54a21ffe069c03510175061f4261d09442dbe0b842dbe08d89500189f06ae1b3714814a77098782002299d0818887f0447a1125138e10ea106c1542155e2dbe29ee37ba0a4418e6080085a642a60adf859b07d08595811b1189e859604752331d16740ca706a78c5682a904148200a2d390acc8aca441d82e18a7542cac0b2c52aa194e331e0dbc8dbf46ad0357c0dfc46261abe36fe1abe363e14ce89c729630b6f425204148533a313d191c0c8f18ad040145a72128809420b6f44b38414832d219711936065206a5034b8299a2d2e0802948144c3a12c8128c1052232e18d20800844a4224a1060109410320b4c8c4f45ab02d5c62b41dd917743e7e0eac8bbb0ec5049a13bf046c4627a2cec167408ea45970c5682ec02ea85b7c400020a411b1189e866006a5023a918ac8596060392a289500aeb8220010e447542cec4754326c0ca00660065b81a5816968b4a42362112508948488047d88ea86fb062686ad0d7a847523159198e8ca71a9f049014cf053445a7213a02902898745fb21290a43c18d818fe315a11ec88bf08290b4e4363037aca46410050ddc86f146ad035981ae606c603590235d130e841e08290bf745fb25205130e85c005cd8b6f8200a35cc0d8c08d64216014d109d0261a16de894708b3046c4533a313d1ffe0b3609d8a2d291a548d2f464d8329c197c066003440347c1a7c0d4a0683015a915fc857e4243031f8117488ea462b22f790a5209f702910269c53dc299d0920056e0200a3f7d2842944d43772377d1ab40d5f06b981b780d7c0abf48ea8216846b414d1169c943e42a3047551af48d5a036f037ac157e856045fb22fdd17340b7f16df134c09b6a1ef11abe06be06f7037fc276408da45a7218a10bf085e802f502dbd0c688559055fa1b810d620d7706fd0235911ae9197045f8227c1f1e917e11ed0401429a218a1279413d509eb04f7c0bf08bf644e7813a00a8c054203c023ba92698137803de217a00bd4063448cb83e3d27e48d5a035b035cc1b0e0da6036f01be011ac88d742b02305c113e083e08bf0105108b284a60358227bd253a86b1023001b48276410050d580dce020a215c00aa407f042b0236f90dc086ae0358837c81aee0c17046ba1078115e13ae1e57040146f5a37b91ab40d5f0356035e81aec0dbf277f05ec2779040143772377d0de28d5a06af835981ae606de035f01ac89dfc10050dfc8dff4380a35681abe0d6606b981b781abc0d7e02b02105123aa4dba20a4053449da2151823aa8bf746bd235686f5c4d3027621ef20bd80b3609b0a41245a541818093407f247eda3ff81fcc87fe07f3a3fec0fe88ffa07f521ff01fd68ff707f723fd80ff40ff307f901fe01fde0fde43fb02b183f74299d189e8c8e06478192018ac8f8f46a52352d19360c9e068d81a4026fc8dfb46b301af011ac88d7422d0227c15fc85a10aed0c4e43132180818360aeb42d0857e8200a37d91bf48dfb46ad01ac41acc06ac037001af0823c20f846bc10051aec0dbf046b2216855fc37ad1bdc8d5a06af81bb80dfc06fc23670b360ad306ac46af21ac91ab40d5f06b3037d81bfe06f123670df606ff81bc494cc1658165608ea42cf0c5682362299d123c091f11d50a67498fa231811ac8d7346bb21af11ab40d5f06b3037381b9e06ee037f037b81bf60570094c83e3d0c901331099924cd025603dce0bec123f1ee711a50bf10a674314217b0254c0634463503dcd0ab00b0742cd01240264890c216950c4f4344035280ad28b3a18ad0a67493e84a30252e129907c7a19201ee692dc096ea17b020a4131102b70bf78200a236914ce853443142139817d40f17424804ba00c6892f9020a21ab11abc8d5a06af835cc0d7c08d6446ba1184113e10e611ed08da4822015480ac086de46df21b811ab406ae0358835e81b940d770567a23590b30046111ed0c4f431f0110815ac86884344a326c193c0d2a06a58434c5a5c4b20969c100511b48deb46f7235681abe06ac06bd035d8939410050adc05f846f5a37b91ab40d5f0356036fc082885520ac1053445a7218a1256084e60274017d80bd405e8031a22dbd186c0aaf055fa1b790dc08d5a0358836281bce0d7702e822359118e12da169c856e02f402fd916de8dee45578357c1b7e2afe1936352a0c508c8603220584832906a48575a2d2d0d1c8c9e1a570a660a910401446d222bc115c47b6169c92320c510401446d21bf91bfe870146ad0357c1acc0d7306af035f89394100511b48df646fda35681acc06ac06bd01af093942d39189c862646170186024dc2dbe080288da43772377d0de28d5a06af835981ae606be03590235911ae8414423091d185a7218a10b820609031a21bf91ab40d73036f02359160c2afa169c862842c3048ac246e0f764587016200f788f8f47b9a48ec0adc0c4e4313248fc185c0618092482dbd0b82060902b0218d10dbc8d5a0dfd040143772377d0de28d5a06af835981ae606be035911f284630156011ac903f157f0dfb48fd23598118c40f60a68854624550534429902cf8247431390c4c8c2e030c018d10c122dbe232618d2244e14d20a6891ca0913219308da41005243686ee46efa1bc51ab40d5f06b3035cc0d7c06b223bf11ee090b048385f9435681af4475608028deb46f7235681abe06ac06bd035d88efc482523aa8d7a46ad037ac8f8c10051eec858807c7a47e8236686fe46ffa1c051ab40d5f06b3035cc1abc0d7e23e5040146fb237ed1ab40d660356035e80d7811dd082911a517ef0a7b452b88ea88f411b4847b210510d7c8d5f1abd0d7311ad040148e8237d91bf68d5a06b301ab01af406bc020a2475411b488d6446ba115811ec8f76423082c383de423690a688491024908f6822b08f685a7231390c4c8b7e05b7a18608c2c23690a68862848d92124409240a8f047b235e90d7c8d7e46ad0357c1acc0deb06fb0377c0e0211b648d0919b85f9246cc23423e3e234818a214ce8490234d062846f5a37b91ab40d5f037701bf80df8466a185c18d20c302dbe2324856e1ee7062648d00321831a416207bb42d39189c86264304817305b7c3e3d189c9197031d063485a7231390c4c8b7e030b0b6f88b40403c230c08d646b9a35d91ab40d5f0377037b817ee905217ed08c603de22c387bb4313d1a3e0d4a02bf22cdc62b411b114ce8c4f447b822b81e56850e030302bbd1a36868e464d832780cc00d4a06958351811d4862042ce0307821a62d1e0a6886fe46ff237fd0e00870146ad01ab81abe06b106b3035cc0d8c06d9036f037ac0d840d9f06d581b601bb60dea03688377c0d980d7e089382fdd17e686460325019300a8005ec07c7a2b6c080288da4533a2d39223a08d64467a43040b0c089f047b2242c21e4048e443d82158110e0ad644c303c5d0be48d164775213880b980ca70284833ac20741e820a6890a505fb219180c98054007c7a2b6c21a49112422d01188118c07a043de21848166c0b0f02c022d292184347e11b488d64467a1618113e10e6047b2242c21e4048e444383c5d0bdc10fe464d834a816948b3607b9a2c583de411b1189e866006a5023a918ac8b2e05a5a34ad1eec8c9e0347057682362166816948d2a4695a3dd919360c9e033001a3811d485960aed046c4627a23dc115c0f2b47bb2181815de8d1b43472326c193c066006a5034ac11d48b4a45a5a16781656315a080288da485e823d911ee10c1421502318085807bc44df02cd8161e0f1745a524195193634aa11ac88cf42c30227c859c2d3912161092078ba221c137c84de44b50262d0bd22dbe08d888f7045703cad1eec86060577a346d193606600344023a915ac84880ad30b4e42f602f9820fc08d64467a2b6c2104853442d00242c21240f1742f88221c0a60048e459fa2c587b9c11b114ce84e2022102b590d108689464d832780cb406610224223a908720bd70f010c9b0cb5106042f8017a05b7c327865b4100508b404620463021680f4087bc47b9a2d39157e858c02af216181f1e8b7f030902dbd0b0085f00348a3c5d0ca00adb022101a2856b411b10cc0068804752221856b423690a688b4e4314223d9090208ae02a42275c191405f245332173017361422169c862842f4017a88114167047542fdd206e2fda119e846011ed0d2a464d8688820a2235d107c15820802883a041d8235d0ac08d77435886e0835e08d6845708f682f506348533a14a4095026da169c862842f8017c416de8bcf0c690a67428f01268267417c05b7c299d09c24082169c85d905d58b6f85a7218a117ee8bf642f482f5816de8bdf0c690a674294812a04d7c100108d88fff03da03e1c1f7e404e08028b4e425081288801c103111d48c9f43280662829a218a10c940c970c69040145a72261d130c84a10251012c009620b6f420a21bc51acc1aca

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17169 21264 == neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| pos 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17169 21264 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 5 (by decide))⟩⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.scStep1C 5 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scPropC 9 0 (by decide))⟩⟩, ⟨(sz.scIncC 9 1 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scPropC 10 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 1 (by decide)), ⟨(sz.scPropC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩, ⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scIncC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩, ⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| pos 106)) (b8 : f 8 = true) (b12 : f 12 = false) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b48 : f 48 = true) (b68 : f 68 = false) (b102 : f 102 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 72, 76, 79, 97, 136, 205, 206, 212] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b36 b38 b39 b48 b68 b102 b103 b106
