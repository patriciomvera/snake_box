import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 4496351235)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666230281)))))) (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 118482109776547054372307076) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 81605370723245044522893318) (leaf 113810124955783)))) (.fork (.fork (leaf 120294539230241169366663302) (leaf 120295719893927177464438922)) (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 82208726765350394861289480)))))) (.fork (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 83418980732527781374738436) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (.fork (leaf 47830836371463) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 101715094446217) (.fork (leaf 119307280490633) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644171))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 14698127515)))) (.fork (.fork (leaf 10671579283) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)))))) (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 1335331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174565)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 57727112241161) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104984289447)) (.fork (leaf 128104984289445) (.fork (leaf 128104984289417) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403964965))))) (.fork (.fork (.fork (leaf 33538124898317) (leaf 33538124849165)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 34637770743823)))))) (.fork (.fork (.fork (.fork (leaf 34637770711055) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 1450033)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64325524299827) (leaf 64325524299813)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 65425170161703))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135801968418967) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001260109979) (leaf 1548349)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 12953559217) (leaf 12953526449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729796874311) (leaf 57730333810761)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 130305886871749)) (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 130306960629957)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 61028331806791)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))) (.fork (.fork (leaf 44535523123217) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325))) (.fork (leaf 132505178595533) (.fork (leaf 132506252353743) (leaf 123709085556937))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 132506252353737) (.fork (leaf 102158438020456222074355730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (leaf 64327135158341)) (.fork (leaf 64327403610181) (.fork (leaf 64327672045637) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726246480931749908)) (.fork (leaf 119311307530389) (.fork (leaf 117112149942421) (leaf 134704470319253)))) (.fork (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 65426780905495)) (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447)))) (.fork (.fork (leaf 118211661586583) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 66526426882133)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426767385))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 105181121531399715726983244)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 1826911))) (.fork (leaf 52232641437727) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144474900589715786290544798))))) (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 65427854876711) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (leaf 138004481728715)) (.fork (leaf 1941613) (.fork (leaf 68726792429613) (leaf 110016824881924623630630988))))) (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 132507057823949)) (.fork (leaf 139104396091597) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 69826438291503) (leaf 61029808201775))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 132507057856689) (.fork (leaf 132506789224625) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (leaf 2039929)) (.fork (leaf 70926621122665) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 136905775456473) (leaf 136905641238713)))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 8523849851)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833451)))) (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))))) (.fork (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 70926889607285)) (.fork (leaf 70926889607277) (.fork (leaf 68727732084845) (leaf 68727732084797)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 70927023825007) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889951) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260103) (leaf 4276487)) (.fork (leaf 4227337) (.fork (leaf 4292877) (leaf 4292879)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4227349) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))))) (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4309323)))))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (.fork (leaf 4227409) (leaf 4260177)))) (.fork (.fork (leaf 4292945) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417))))) (.fork (.fork (.fork (leaf 4276569) (leaf 4325721)) (.fork (leaf 4227421) (.fork (leaf 4292957) (leaf 4211039)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4292989) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4538761))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4473257) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4407755) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4407775) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4555241) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4424177)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4440565) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))))) (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14362435670) (leaf 745483))))) (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080930868)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 13825761358)) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 117659019165736) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736)))))) (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556)))) (.fork (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 117659421818926) (.fork (leaf 11677687854) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 131953610063926) (leaf 16308944950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 113263388508236)))))) (.fork (.fork (.fork (.fork (leaf 117661435084876) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 117661569302606) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 14362042454))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606)))) (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))))) (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ff03ff81ffe429c2457ab2880fe207f207f323f9c0fe80e36071b81cf01cf4075a075b03d581eae0f7a07bd83f381f9f22260ffc0ffe24529227513ec072e03a703d181eaec8591ebd07fe07ff039d81d5e07a907bb03f3d90b21fb20ffc0ffe07ff90a70910e07f103f903f991fce07f4071b038dc0e780e7a03ad03ad81eac0f7a07bd83f381f4ca6e60feb485f243c922051ffe0ea7643dc84b83ff03ffc8b8a46e943eaa2c3e425d0a70161e3b1a853808572432b216190dc1dd103ff11c5c8e48473042b0c86da14e1de0a14e12198603a89f603d92789d17af036e09b878021ffe0fa7039a83a9c0f4c07b5600507fe074301d801ebe07c207fbac0762e2d212d10ae4850239a239d81d5e07a907bb301d82f801cf80eb807ac03df300283ff1211d0eb845c51fdd07fe214e120d9127e0705072701d380ea00eaf03af23b198e1005610f5d1175837d40a3f18bf07fe22e291ba51fec0e3e071f81d000e820ebe03d703d780f8007c107eb81fb00fec470823aba2adc56503ad903e623ee909aa0b5b43ff074d43a7645ee24072276c09f209ef027b01dc51e5e8f3e4e640802d8ca4cd628fe0093e02d731fe18ff8480505bfa17548fee317e0dd28dd64376235780d620d67035e01b041accbb720ffc476303b8a73223e3c18b91bdc86fa46af0359c0d5c0d7f06bf2edc83ff11f500c5c8dee46f7a1be11abc0d5f035881ab81afe0dbb06fb0361c0dc006fe06e7878848bf00fc74563814c40ffc112e0f0c21dc50a541cc8150f093e02d721ff88ed607714e6411f1c8f9285d5061f917a87e3c16b98efe2dfe16b687fe02e0016d10a640a87429511ef10c420f3e42771e4982d721ff81f8ec5ea42e482cb88f20863a23c902d598f528d5e06fd91d643f3207804797a129809e0130208f8844e036c036ec0dc8054c0563816a13c308482049781b810dc28d5f0358835e80d740db706ff011e5154cc759023004448373317246e751e191abc0dbb06fb02b1c18fe9e18464f01b8123482d5a1b7e06e6056d22d59158e8c9e0ebd86de82d721ba51bac8dd746af01ac40d640dbf037301bb81bdc0dfb0360837dc1b7c0c5f45eda2e588ea8c5d05e8d05ae63b1875191abc0dee062fa17548eb82dfe16b687fe02e0016d109b20f1e4225462483762359c1acc44ba0b320bfa535b1eba1c211175a3a9c2b1cf0c413e80b5c8c5f43172175416fe85c905cb024f82b6486b1036f01b848e7c859905ad26e691b9c8a0f06af81ae5c60411f1165c0ada596422a9d15be8ac7424801878546831fe0ffc472e03a001d780f5c07c0603b0561238711c508e2e471f239211c8513ec072e07a3301d8453839780e64c0763d7428a38e390524039881e8980ed0a70809e471103a281ec980ec38180e1a0710603b0726074f01d4580ec6fa80a440a3f6127093f0382839380e9c07500f5d41f083ff03ff8853846fb449f81c141c9c074e03a801d690ebc8ec642b0c2a087ff11ba58ddac5c503f883f9c1c6c0e37039e039e81d6c0f5607ab83dea36cc1ff81fec07c003fb46e483ff03ff8853807fc62e287f583ff03ff88dae0fe6471b038dc0e780e7a075b03d581eae0f7b07e726e682d721ff88b8a0e3e071f81d000e820ebe03d703d780f820fd72302a29fc8ca285da03150172818ae04d502d721ff88d3a077142f202dfd0dd28dd646eba7ae91abc06b1035902adc75b20dbf037301b041bee0dbe07dd278843a6a047c43ff02cb8183e45ec05ab231fd1f8e8ac705a3814c4122c8a874295022f856dc16b912ec466105bfa17440bac093e03ff119f90d389d3b032c03ee90cec3ad91a5f858850dcc8d5e06fb01ff8183e0c2622cba31fd1e5e8510050f013c01e3cb1ef1e7d07fe060f918ed0cecc5ee032c03ee919f60d461d6c8d2fc2c4286e646af01b701bec4597463fa14240ca0064a028802878156c8601078f23cf9088a095f09a90b5b43ff01ba53d748d5e1d6c81bb81f748bdb4e9d917b80ba205b4632903098797c13c0f3342d6d0ffc05222303aeb641f74c63244d7874ec399045ee231f2276c13de04f60260225fd1e5e9c3b1e7d463b45970307e31642d6d0b5c87fe03088309816fe8f2f42e8813c0f33c1ff80ee284f905970307c8c3486e946eb235780d6206e606f7037dc5e782d5a0a640bff12b62624d19b4866e432d032e80d220d1f490105ae43088307c16fec60e063fa30ec18bc8dee46af01ab81aff18221bee8dfa43588359c0d6006c208972fbe8f5d013ea2ea41ff80f98ab280f5d117f00a4415b24358836ba2fdcb1542d7416b90c2244cb16ff047c459702d590b4205a0048b231fd0a100649454f26fc833b26b4d9b642cb8183f174a0ffc0c5f46f7237bd8bac8d5e06af82adc75b20dbb037003ee9158e05310e9a874ec39900b2e056d214a8543c37b93c641be20c220c1f2d2d0c7f42d00b56823e2166417ee0b564324a16840a10245a1abc0d5f06dd81b80838c1370855e04d502d723ffc8538459c42de02de80be805f5031f031f80e3c0e7f03ea21fe90ac20b0f0291028fc136e0401459702d690dcc8dce46e7a35781abe06b1035701ae41b6c0d7b16e8a15490830041154f80109423cd16550e4c0e9e03a881d65d984cf19183e18ba0b5c8fff214e115590c080c0e06078182018f40c7b0390839181d0c074407af81f081fde0fae47fda3b996d908561049b813c8161e456045eb01f398ae885200f10a18b928a635fe8ac4b4bf0317213d81e7ea49514f001f9574168b3f059701ac40dc20dc702b722bbd115e046408e507de4f2b1d4b8fe5218b11bdc8d5e06bf87884136e34bf03c1279583ef43ffc8538453c03e903e9c0fac0e27038a01cd40e6c07a607a701ed40f6c0faf476ba163438368ab7159402af80f8c8f9f4e9d873203a5cdb228538056102c4114c9114e0e06039701cc41cec42a00e8b429c2295214900e20073207a303dd885401f12853845220773a1db80e50076a03b40383a15050a70899007b203f80391c0f8a072403a303d980ff20ffa1c2107ae8514636c8449b813c889e285da081b03e798a120fbe4f2b026dc7834155085380b2e0291056c92c4286b10373237390dc20dc706af0357c1aec06dc035c813680f229e7504db83c1989b08afa1e7f87e6a14e026dc09b40522051d83c190f2295b2435881ac01b5c44d607cf279583b9a20251abc0d08d2c4286e646af037d889b08afa209607e68473b0dc4473410050b5cae2e626582dfd0bf20a5a11ac0104508300b2e154f052c225da29b854751220897e8711073303d1c0f7807b445eb0b038f30c11f1895c848a04fb3b308597014b016b486e646e72373d1abc0d5f035881ab81b6c0dae209c054a823e216b989268591059381c68120e3f8543e4a1b991b9c8dcf45eb035781abe06b1037481ae41b6c0dae037c026dc85680b7f624a028fc62f47ff02d74100508f8c48a422a022b80e688522059704698eb1d0a8576ec389a85380a7f21e410ed587660b5b4318311ad0be40be605f3838ec1cfc0f5a07bf01fa818ce418b1b6427ae815f41bea03f1213680f1a9d9707dba1488147ec3d208f885ae6228212281e8e07b01b6422be80f508b2e222883d3d167e05a943732373d1abc06b1037481be037d40522051f842c918be8c3f2c371e5628ef040142d731109149c05280388839980f780f861c2110ce41edeb6c84f2b3c0b8200a11f10b5cc432443d81c886ee28afa071722cb8136e07084f2b01c59167e440b0b534424221390a850fdc07da61f6a15703a7605180c49a424cf2e411f1121e0e8787d9047c620a11081121edb22853842a0423e21648164e04861fc2a1b991abc0d76036e01368835c11f10b5c8afa220190a850b240b271fc2a1f810dcc8dce46af0357c0db806e906db070f0f3e4100508f885ae422a01154115c0739459702cfc0b5286e646e7235781abe06e2037481b8015dc8adb42b7229d8173c2dfe87ce42a15b64239bd3cac09b70e55047c42d7216440b240b2704838fe150fb486e646e7274ec1abc0d5f0e6401ba40d720db60df5026dc1df6c2b4124802dfd66d804da049f013e86d9890b242770188079dc23dd11fe0718038e01c80797e11395b64219910ccc84f2032c032dc136e04da034e033bc1c1ea01f0e13429c21d7227d80e1a0e5e03d101ea615050a70874e8e3b073f03d681efc07ea854104004200a23dd08f88fff216b90e11081c048803910ddc5126e04f221ca01c593a6a1d3b02ae089b218d50e2d37d486e946eb235780d6206e606fb8148a1a241488147e04da187a052e50e14aa431c5d433242aa10df91d0e07b007c342a1a1b62db21126e04f20b2b279d411ce88e661b92177044fc357828ef147751f62aa69404a06764d69ba0f8200a11f1867242a1422a81158102c36c8449b813c8868285da02f086fa90dd286ea46eb235781abe06b10373036580da40df721a2214780a4004da072ba12e43cea09d70473a23991cb4895f02330233c12fe97eb54c30b5a42d62166483141488147e04da04db8c3d01cae872a552187398200a16b9149c0a4f0294039980a44c0e6080285ae619310c3d149c05280294839981f0c040907b7a79ade864100111ee8fff03d80db211e9e9e56049b813c83a6a1d3b02ae06da439901e5c4473a1519196e0416066301998114c848c0883429c218623a1e1504100508f8c2f442f086fa90dd286ea4f5d235781abe0454022a822b8102c0e6f46df81b501b8c0a7b0f3581ce50af08b2e0315056e8291028fc09b409b71e5f016b96d9084f2216e039bc1dee87894f5d056c93b9a2025154d21ac436d62042437c01e550ba2196f18bf1d3b0f2b015703cb89ddf0ee9047c42d7216440b240b27038d01ef00fdc090702430fe150dcc8dce46e7a35781abe06b106bb01b700dd206b906db01be037d409b7215a02dfd0ba204da083581f693ba007e0461f813e862f411380bf2055042a92297c22243ffc85380b1e038c839dc0eb007aa07bb81fa41fb607d147efa1584161e429c0f5d0a28c37d4052266fd08f745ada16b90c6087fe07ff03ffc0c4a420f458f02c7c0b200638071781c640e740e77075701d600f5407ba07bb83f390fd007e907eba3f681fb608fb047f018d00fa2b01d06570158409aa0522051d828f8147e04dc026d026dc1db68f16477d2279832348cb70352016203d7438421451856c90d6206b00367036981b5c06e12119a1768206c060211f6308440cec8cee43eca19600cb40b2e0b10a1a701a0c06e646e7235781abe0df6035c81bf871800b7f42e882eb80baa060102da2cf19129e064954310182409bc0796427601400138e8f3a44af814284986845a6d390b5b42d7308512c4286e646af037d857a407c8493c869b447d886764603b04b00cb005fa02fc83efd0d3833c6463fa2dfd0af80c2f062301744189e8f3a42da21834c07c1f658422c1385c2d07c8493cb534820022d6d0ffc0ffe07ff9073d127e04a00250812881c0e07050392839380e9a074e03a803a9d1d5e075a475b81d700ebc8ebf03b0032b80ac205880f5d1079d10ae0522026e056c91d1c86b1021881ac01b5c2e160ea504da04db81d290e909d4f026e03a3913cc097b433b233bd0cb00cb70336033ec312641d545df18fb826d026dc0e94aa09422401430268c2d6d0c6087fe07ff03ffc83108b6602f8017c40be40be7063781c701c760e7b073f03ae81eb40f7e03f501fd91fde07f147d3ac074195c056120c5106c109ac04da0f1b05ae42c407ae8708428a320c701488147604dc0ad923b7d0d6233794358036b8177c0f96570b304e12c4286e646af01b701bec0c0742fd017e418feb3c645bfa1688175e055842a68a8e82ed0405c66f23b7e0932ce6a13cc04dc1dbf0b5b431821ff81ffc0fff209522d9c0c0806050303018d80e40072203a103a1c0ec207b007c301fb80ff00b5f02d883fd91fce87d6580e832b80ac204d520b4a2798f1441488147604dc026d026dc0ee4b6c8478fa1e05126e05880f5d0e108514615b2435881ac01b5c06de03709052d15fe0afb03e6a1f91206c2e164296104e10a6c2a3a829007cd481b4145820022ef8640aaaae5c5cc13907ddaaaa42c4288e74373222bc1abc0df60eb1b04b0563c155008028b2e029602d69151c86e6442703578082286d8020c015302a8c301d0bf4a52211ee863043ff03ff81ffe40cc44fb027dc09f809fb070b81c341cb60e5e074f01e840f4407a643d483d590f5807ae47af823e808fc0c66031a832b80ac240dc20778135409b804da04db903b41d9e8784477726469196e0cfa067f01a880d481033443f903dc47d88676432c40de83ff03ffc176e0bbb030082fbc09a484bc132d09e6026e0ecf82002137009b409b70767a1e111ddc844a0c8d232dc19f40cfe0351013453b8840ce200c84b0542d40d3026e01488147e0ecf4f138217c086218e30f4940ce03d2217b0206c9e273d7504311d5c8ecf820022d6d0ffc0ffe07ff9011d0a4805250293038780e200730039901d441e8c07b547bb03de90f7c07c043e10201c080a05b002d9032b80ac205880f5d0e1085146404f026e01da5135e09e6049f056c90d6206b006bd81b541b5c2bd207b3a2ef8813607b8451fc0848318215f00a88c0641522a34591a2e868d4347218640cb0065a065d019780d520ce706a7819e422da06394260218a5182e255e80a486e646af035d81afe06d8036e037d865c2c06d5a2983db90ab80a87468b21a310cb00cb703360199831261a9704db8778826d028ec0f0c8b2e1a3d83db90ab83fd4487c0a8782a2234590d18868e5522a1960196e065e0336019d019f606a9033301a200cf2189308b68a8a486f416b116b485a17d01093e0ad921ac40d600dae15e903d9d086245420ffc0ffe07ff8ff2d114e0e06039301cb80e620735473b01cf10e7c07404743032b80ac2402a42c407ae8127c15b2435881ac01b5c2bd20733a10c409b8393e7f98897604d782798800a05880f5d0f3f81cce8bbe049f056c90d6206c9036801b84147c0a3f026d026dc1cac872954fa0640134da072c465b8355822da0629430482cb808c20adf44e7214b814bc256e15ec1eba1c210a28c79fc0e6742be01ce1165c093e1d05a2d690d6206e646e721ac01af606d506e3835781abe0d7606bf81b140db006dc06fb0361c147e2e905f1381ca5147604da072b26401196e06661feb2180867fa0e6e42a60157008940552421f04509fea0d1ec737415500ab8044a02a6011415290843e02fd05529d5c8e4f9f7a0ff0d15ec3ced44f3016200ffc0ffe7f7507fe07ff0fdf113b609e604f3813c413be3fb908940fe683ff03ffc7f043faa03e901f500faa8fae071381c500ea80f4e03db032b87ef6706e0ffc16f60200a1ff87ef63f9d420801c101d3e0759075d83af90ec4e8520ffc3f8707fb83d780f8207ec07f701dc51e5e8f3e449f0dd717e5a8df646fba37e91abc06b106b381af00d6006c27f0d0cae7ecb112e5ca5047c42c8816482d4c11f10ffc090f073f81d05195ceb8a7de0f3b60ffc0ffe07ff82adc7ee68736473d215843a0c1ff81ffc0fff1fb203e990faa8e27159402af8195c07c647cfafc087df004dc6edb07fe07ff0eb647ebc8eb642b08ebe83ff0fc050ac22b2807fb838f81ebc07c103f603fb81f7487cc5f7c01dc5127c04f81fa583f1d165cfd220af81d4d4517bcaf83ff0f4143a462eab1f95afbc109e209df0797a3cf908c208df023ca35e91af68d5f03588367c1b9e3f2d05ab2f7910b400a3e0261031fd0c2a273a0ca80ca718ff0b5b42d721ff8795e8a2f028c028980a2a04f104ef874ec3a6a0f2f479f245f008c208df02a3215153c2e04794533016d10d788d7a42e00934d0b8a0d5e06af82dfd4920257d03688361c12dc062403c023c793d3885042e5109e77df307fe07ff03f991c6c0fb642b001f297df044a215fef3b6135e09e605df0fbc1902c3ff810ae3002071b394e823e21ff81ffc0fff1e7c8f5e81fee0e3f03a083af81ebc07c103f603fb81fcc87d55f4aa1484148e06540653831fd1bec8df7437e237e91abc06b103590359c0d7006bc06c301b580db40dbf037301bc40d600dd6036c81b087d560fc75f57a2adc157e3ad903e623ee93a46077144d782ef84df49d3b137d875e10f0084a9143f03cbd122c8461046d847983ff0f9800ee289af7d4f040143ff015f075a41f32165c047c43ff016a9167e05a107dd21530122c87fe1f4c81f314df6287e0f01052c02a8a1541110ef24e7c2c1eba049f01ff82b6486b10358035ec1b5c06de03708371c1bbe3e6003b8a26bc7cb485da1f30a29fc08e2f9f60b32059a1980047c82d721ff81ffc05640597014b016b4be620797af9a40b0085700563846a53ac685ca05ed2eaa50bac0476151f0d2f434ca196019740caf034e019e0f3cc27b8bf44e4882d741ff8792807cc42be03f1d09f07452135e0b2e05ad21b991b9c8d5e06af835fc0d8a0df606c381ff808e21f3042be02ef81f8e8a3f0200a11f10ffc2edc5f1381e01323499110f0e032dc31260fba4333033f80d1006a4143c82cfc1e3cbe29048b222f808f288df021283cf90822b199020c03cbd0a0a124a11b6295d50f50401423e2a1f8122c88db02d0811e521c4884e021202bb90af28498456b8327c70808bfa18ff08f745ada1ff81ffe0ab7055f8eb640f988fba42be03f1d127c0b2e1ed90f7900ee289af05df09be94df61d3b03c0275e139c6bc3b025481718171e04aa065b83cbd198c0666066d81a201a6c0d5606ad0118413dc189308b6811e5114c9f0f046f811051e7c848e0322a940827c0f4143a462eab023e228f87ba28d5e035e036181b7e06e61e16811e516ac88db0573824597b0c2b6e0802847c42d721ab81bb61d1446bd235ed1abe06b106c381b800dfc0dcf05ab216800b420c7f448b222f809248a9e02a7011080c928adb4208a309c0ae40ae60e828b7f8200a11f10b5c844e02ed0f61509f03d050e918baac147c04d904c3013045d2086bc46bd235ed1abc0d5f035881ab80d6a0d7606c381b800dfc0dcf05ab216800b420c7f448b2113466d008be05bfa12490bac054e022102b6d08228ae710ad054e092507fe03b8a26bc4df626fa43c02170017be86ee46ef2f0e06efc3ff81ffe3d5403f901fd01c6e0e7a075b03d5c1ef60fcf07d329eb91ffc05da1eb101f290bd80ede44d7826dc09b4077e4c82078c87ff013701dbc89af047ba2d6d1ffc09b7026d01df90f18991a4c8887871a68416b91ffe0cae1e9b218f818fc071e073f816d80b7207d442b08f4e109aa0522026e026dc0ee08eff5e9e229fc3c3805ee5a6187dc84db813681dfe99040f1d14894fe7919a8200a11f11ffe3d0d42c881648164c0b27038d01d640f780fde03e9215840b5286e646e7235781abe06dc037481ae41b6c06e0026e01db9135e3d1503e4a26dc0a581d635c5c855182d7215f00fc09e7b05bfa70f00fb4a6fb295904dc766107b95d05a24f8165c06b1198b01b8456dc1ba50dd88d5e06b381af01acc7452167ee32e206c0522051f856c90d62633a0ffc0ffe038c038d91c740e3e4657013700e0cbcbf04d78d8c489cc1ff81ffc0fff1e57a10e40e04070403860387c1c4e8718071b238e81c7c8721180e832b8798e07125e6c0137038342d6d12ec09af05df0f2fc2272866443332a7690cb00cb7034e01aa419de0d4e08b68df684bfc2c38784c070644d7826dc1c1ebcbd089ca1264126eda7216b68664433321960196e069c0354833bc1a9c18ee48c6845b412fe85d40c5107fe07ff03ffc729c3b891e4a81fc81fcc87f4071b839e81d6c0f5707bd83f3c1f4c8fb65e4c29eb91ffc05ec1d19226bc76f43ff80f94a6e7785d0a46791d3aa57413040145fdae3005c5ca3583fa107fe07ff8f08c1fee0e3f03a083af81ebc07c103f603fb80faa8fba5e2001dc5135e093e1e38aaca0161c3c6f1c2101e01322218931e26a1531165c1b7d0db107fe1e1707cc959407ae82b6486b10358036b80802847c42d722cb80a580b5a596421b990bf80bfa06af02dfd1afe06c5036c037d80a980c7f4943a221c110c09164208a2d1c0a22053a0547a109544bc6469545a0cb70333033d8098a0b2e0296015410aa285f6021f0efc950ac16200ffc3c2603e621355e1741af11af48d7b46af0357c0d620d7f06c38373c08f88b2e143f076d45ab474f1dfec11f1165c1d14445f02d590d6085a13ad52b280f5d0ea95d5e43ffc781c07d203ea03eb80e28073603aa03d380f6c3c1342ed0f05514feed821ffe1c7c0f8d0fff1e08072ec3e3429fc09aaeff60ac23be2026e3c0983bca2fd8f45cefe914fe3bfc1dfea26bc1dcc076a070701da00edc072814d63a149bdf393f83b8226bdd6fcefc474ac3b5b02388db210f92893e02c62d358224889f82d7230380c100c7a063d839180e8807ce459702c382352852c0f10a2b6970a635fe0bb43bdc43ef2eb9522f89d4c3a7704dc1dea04a0077ac3ba944d7aa2a87cba2ef83b8429fc7798871e073f852253f9e06f545871d40823e2eedd0b220592059301db9135e118d434e234ed0cb00cb703340336c31261fb64473a22bc161c1d6348d285a99dd9a3998161c0522254f3bb043b4226bd933ceeb876eeeeaa1d1e89af04db81369c17ceea0532ec7d60b5c89af08c6a1a711a768658065b819a019b618930fdb2239d54dc08af058701488136e04da1c27856c92054381c435882cb80a580dae037082a3965908adf429c113383ff03ff81ffe05541dba21c511c6e871e071fa391875b20cae026e03839135e3b7845df3b0e9dbaa2c380a44af4675d2389a0ffc0ffe07ff8ed7c0fa40fa643ea01f551f5c073603aa03d380f6c0abe06570706d161c0fff03e32ec4909b85cd60ffc3ad91dac21d0509b8072844d7b84f83ff03ff876868f7b47bf81f051f0e0cae1da4229fc09b8076a44d78ec386fd03a8f6bff07b4426e01da924fc09af75d307fe07ff0ec7d1d3e0759075b23aec1d7c876206570ecbc0eacbb3314dc03a3d135eec82160e3a1444bb011c5b644a6e008008e8f44d78ec8114fe3b0e1b8f013681d2c9ea61b64224dc11ccbaf311cf3b0c1d4d07fe1d6eaec641fee0f5e03f63ae086570ec4509aa09b7077da5a6d545a7cc609aaeba676169feb026e36c982ed0e7dc8c6c2ef9d74c16b975c08c0f0304018f075d004d51d75229fc3f9485ec1b6423b99126e37e805870100109b407904f530239911cebaed03f2adaa108d00658020321990104c5caa7416b2c143588dc783e72def9c51c176875c28a7f04db81e09135c7f2a09b8db222e665f620b10eb561f2eb7be743f07fe07ff03f9909aae2aa0ffc0ffe055d815787f34e8f474b00a4675a128645d532edc83ff03ff875880fe653d72176809aa04dc04db8136874643a5c1dbd07fe1d2787ae874f60fc75d5ba26bc75721dc6741286b103609e2f849f013e1bae41488147e15b24b10a1ac40d600d7b06d701b780dc20ac71d522176874fa8401499e2b74508c06dde5c2216ba0ffc3a9503e62e9f5177c117c434e234ed0cb00cb703340336c31262a6e0b8917d78200ab8b93ac6852c020c89e805474100111ee87fe07ff03ffc32349911065b8624c0ccc0694055d01149114c887f022001019088c12060ffc37be0f99299144d78e9900a4415b24b10a1ac40dcc86b006d701b780dc20d5e056381b7074c004015d32ab8b93ac6852c020c9fee95153a5e85a30168874c00522298505da081b026dc09b4381c5bdf01de9545a3c3e0ffc0fee426d0135409b809b703c721dc1545a3bfe08f88de7437aae9111abc06b205a3035fc0dd009164f10929186f3a1bd51abc06b206bf81ba03c4216b20ae004d503ff03ff874608b3f03f903f994f5c85da1ca7a3ff80bd8e2a20b5c87fe07ff0e8710bea0fee43f9232b8743c85da1d0fa14d80ab086dc483fa357812745ed6727e3e5e29129fcf6f7f0ffe1d03225d87426ba1413d7217680bd8e53e195ca6460ffc0ffe07f32e2d1c5c4100111ee8459045b1fea836087885693c1ac01b5c106d5c5d07fe07ff0e6441fcc87715cf00e78d0a6c39fb465381950f234e7e43c8456ca3c429e441aff08f743ff03ff81ffe069c469da1960196e066403340349819b60aba0c4981149114c9fa34473a239909188d760ffc07cc45df393f82d72e6e90b6a05c902e502e58716838421c9002f790a6c39b10200a11f12c4295b24373237390d620d5e06af81ac01b5c06e106bf81b140d720a8f45970e301154eb84044430221c08228916421281091c8f4e2d00b5c9eba1c9002dfd17be8a7602ea8e6c120ee78860802847c4b10a56c90dcc8dce4358835781abe06b006e3835d81afe06dc06fb037fc1b0e0579455b21258109e0b2e0296024590822909002310110821308c7f4324049287ff0e5a872ecb8a842d7232b83d740b7f453b017540a440401423e211382c4295b2437321ac41abc0dc706bb01b700af28ab6424b0213c09b411324f5c8cae145187ae80a440a3b0b10a301d0dcc85fa06af0a51c859ce58d0bb427ae46570a645177c052272b9395246570a64509b4395702910e0dc2b64b4574358814d81b5c7876179c393f0787a75e8136e1dea1ffc27ae45e70e4fc3e541ff81ffc0fff042b8c0080fe40fe643fa038dc1cf40eb607ab83dec1f9e28571f4d05ae43ff03ff81ffe37d41c5603fdc1c7e0741075f03d780f8207ec07f703f990faa8fc747dd22aec167e05821c5a0e1083d7438b803b8adfa0723ab92005ef216d45efc1bb93c4ad30e0a2212620b5c87fe0597016a50dcc8dce46af0357c0d5c0d7f036e0376c1bec06e0037f0e3ac16fe85d1053b0e3e00f00b8fa063fa283c17f406494304818541e5ea8960f578130112fe862949189cd2832501889009c1ff8545a29bf54dea70d01e3c8c2f10e581765098084b80e162804079f4100508f887fe02970e3540f00aa2d0c8d2644453e80cb70c4983cbd198e0616056fa2318118e09164208a2498107ca8d60802847c42fe02a9d110c08870208a245914ee0897156d0401423e216b9089c38c005bfa175414ec0579455b21259474410050b5c852e02e481728154e8adf441ba9f0849f013e02c42b8692b650a4706538195018fe8df646af01b98165c16aa148c38a3026e03ff81dbc89b7026d01df9545a1e3208f885ae47ff811387100859102c902c9c0e34075903de03f581fbc090703e921f810fb4856102c1016a50dcc8dce46af0357c0db806e9035c836d838780b7f42fc815410aa48a5f04db844482d723ffc70a48b7b02df03038181e0608031e031ec1c8c074407d721f950fbc8561059f8e1890b04093e027c016b15a4e86e64358835780d600d7b06bf844b9970c3b996d9085821c2e27a9809b41e42126e08e64473a1190115e0b2e0577a15b90dc48d5e1b7f04dc1c25a1ca1136e04da03952a8b472bcdf250ac2384343b8226dc09b40eff5516878e9b64b837836d245b1450c2cb80b0405a94373237391abc0d5f06fb01bf94d74148814760a3f04db813686faeb82c59020e0e8747a1d25545a3a5a0b1015b258faa58850d6206e646e7236981abc0d5f06fb01bf86fd0381c5b64224ddc0d41e29545a1df2167e040045adae015545a191a465b8355822da380b0260225fd129c094f0d489cce833c2a25819740f0746a78a189bfac1dd13d4c08e642320dfcc12fe8676433c2a2580cb00cba03baa1aa41a9e286208b684349185e18a20800895e02580257c080c877651ae027690eea8c4714310c7f85ada32bd196c8cbb432c032dc0cbc06760352835581a7c097f48b6818a10c5285d40f5a05b483b623bdd545a1e2616b6855c0e9d874d43c2e054642da2934d171c0caf544c8cb687ff81f500e28075407a701ed80fa08f9f42c102af8e0dc752037ac11f10ffc0ffe07ff8dc784d901d4d1baa8dec1121e0736473d239fc6efe1d060ffc0ffe07ff8de891e8e07b643de03ded1efe07c147c383dbd0abc0cae6d69040043ff03ff81ffe378703f903f990fe80e37075b03d5c1f9e0fa647db2157809b80ede5b90888006e1e23155b918299c186c097f42602a914f3bc11f10ffc0fff1bbe212281e9c8f5b07af232b8127c04dc6cc5376b4657013706edab7211b878dc8c12fe84c058f3052b1bb7c3ffc6d8e1c526d9089b71dff077003b736c883ff03ffc1fee0e3f075f01fb01fdc07d547dd2dd2015760771449f013e06eac05880ad921ac40d600d7b08972dd18653b6fc8200224dc54a22a5c1b542239911ce86580467011a01a2c06a5153604068200218c112ec37211b878dc8c12fe84c058f30db690d388d3a469da19600cb40cb70332033981a1c06a5033a8355822da06395727818a153bc0629461b0305c190e0957428e21008104e04b64268089f833b27a79b8a4624d3b928c3644fd0caf465b232ed0cb00cb7032f01a941aac0d3e08b6ae4a833c270b119740c3606a786288318218c40ca406190e220a768548a06284352a353d0cb00cba065781a700cf0369e455b8daa0148cdbc20ca80c7f46fb237dd1bf48d5e03588359c0d7806b00361044b976e41ff81ffc0fff0291028fc6dc484dc1b5f83fdc1c7e074107af03f996d641f561ffc36da44db813686da60ede43bf28fb03c641ff80ee2897f42602c798393a13f50f0109b7026d0db306d388770477fa8fb03c741db91df6a3ec1e2f32670ed1093e6d39047c43ff03ff809120e37438f038fd127cd98a0ffc0ffe07ff839981e8e07b643de03ded1efe07c147c381620127cc7f20ffc0ebe03f603fb81f74893e02c4058852b64b6a40dcd08e64473a233808d0a9861abc06b10357035fc1af6112e5db708a652c3845287ff8d9880fa20fa703eb03eb81c4e0714039b01d501e9c07b6076ba26bc0b100fff0e0da2adc0ac40abe03e323e7d3a761cc80e95074a51f5e89db028c013b809e0079c43ca2301808028fff0e96a28ec136e04da06f721be91dec878846af0359c630a06ae06bf81b441afc07d05970a188411be047944ed2106484ec100111ee856119baace686c568439021d021d810ee0702038201c301c3e0720039081c19135e0588145187ae82b6486b10358035ec0daa0dae15e901c496c86337b1c8f09e61b1a826dc09b40e0f4384a6401196e0666067d044e50a2c04cc42fb0c079a2981c550ab804504333232dc09b407094c80026dc707c13540802b61f4407010280b10362315e88e268227029fc087096020d6d040142d72d7e11ccc0f4707bb83e181f0e0409020602dbc16ec076a5b0501620089c15b24358828fc0d6c19980871044e1afe856c90d6206b6021c229fc17ac07c544f30d7f8136e1de6320859c2089c058c02c6810e1677217ba08f8b56f427f027f81cbe0e9f03d501ec00f62076842c40d7210bb435cc03d2acd2c16b685ae47b322798136e04da1933a3bbd0f0a857c137d864444f3e87a847a7a624c16bc05c0092a22cfc53dc1b96437327a290bac0d5e022281b7055b41005086c0867084d90369ad5227986b8689ee027ab19c8ccc052ed0f4aa6fb0c888646909b4326745df0624c196e078542be049510ccc0cfe034401a900f5086e646e7a35780d6206ae06bda87987b3213e8333014bb43d2a13680f0ab5964277013c00f348792492a216b90dcc8dcf46af01ac40dd206f8324720250c498d5e047d886764677219600cb40cff034203418165c318b05ad21e491b9e8500025301ac41af606f8062fa31790c120c2f02712271d137688af028518418200273210bbc05dc034e234e91a768d3e4e9db1699aaf01ca01dcc0e8f03b9016203d7415b2435881be06abe0ee7427d06fa818be8c262deb062563eb08f743182d471163e0590073b81d601fb40fdb047d823f80b1028a30f5d056c90d6206b006bd81b541b5c2bd203e42d4c8136e0a3b051f813681df48f165a9f87d247efc279824f20b2e05ad21b991abc0d76036e037d86a68347b0fb3055c0225352782ed06fa81fbeb45304f301f6509b4055c078b21128295eaa0f51f6232dc0cec866603490196008a08556443f829988034100508f8b4ea440f0115008aa0e8703a20203c102c05881a832d438147e11e6089c06bc435f235780d6406e906b7040d821c41138147e09b7026d011e50e548e57435e235ed0d7c8d7e46af01ac40d640d6706fb0373c1adc06fa02d622d6908708599053f831fd3af40c9e062f074682d72d2850c080c0e060782db80b7405881a5a81f79697e34c007fda27986986320d18dfa2ef811ee8b5b44db813680f0487904c88864014f3e894f0c49832dc16bc0cfa03440355853dc116d0f452120508809d9e08f886ee5a5e0ddf827d062e823e237b90df08d5e0358835fc1b9e05ac45ad22d18986cd2a50bb434af07fda13e82c0618ba0c4a09e61a558ac083e7429fc6580c8163a96b4a50b0222799a514276c09f40ffb537db1bf99db8162051461eba0ad921ac40d6006b606bd81b401b4c06d506d70371c1bbe3488453f8af490ec2348945eb03b1d136e04da64fb0a3f3c7f33bb1a2d026dc14760a3f026d0d1c92c4286e646af035d80db80df60a60016b9678c8c7f4603a32780bf233ca45d78b7f98498d15d68ce8ffa47dda3c7d0f0289e602ae01128402ca83e68b60fbe43c8a3c19684685180277013c0630a07a043ccaa5043f3427999e1c6fa868a6345503e687c647cf4d09168a43fea147ecff60802844e07dda15703a3a07e4459702d690dcc8dce46af0357c1afe06d806fb01ae41b0e0db602a60d0dc65908552441b028fc136e043854f8290d8200a11f10b5c85f902fd02dfd18fe9d9842ea817580b400a3a0288815e5122c847402128124908841046147ed0821f7c879158810f0699f80cff41f7c855c0e9d813680f2295a714508d03414760a3e04db83c19607884ee027801e8151841e660b5c85f902fd02fd816fe8c7f478322eb86078851802770c6140f4087e6446f8287887b458850dcc8dce46af0357c1aec0d7f036e037d81b0e0db6037f013699f0c279809b433c44b10a1b991b9c8d5e06af835d81afe06dc06fb0361c1b6c06fe02d7228ec147c060205970cf5018feb3c642d10175420e033ca513990e2823e216b966d01b9a45bfa175867948b46048b2a568ffc4113820e00ab654ae844c863fa1688869426dc6164855c0e9d878703cb88774465b8112900ac1005089cceb20de08d671adf05da02c401005089c28a30ad921ac4147e06b60ccc0cea908100817087133a703e687c64fa742ef80bbc05dc19d127d247fd42d6d0b688d3b465b8336c312617120fa4979385ada18c10be205f205f3831b80e380e3b073f03ae81eb40f7e07f783b7d135e0588145187ae82b6486b10358036b857a40f9659bea1768177c07f9451f9f4999bd01fe509f4b1ea13cc09b7077f21368555c1e3663dc85da19b3a38ec1cfc0eba07ad03df81fdebc3a0cec8cef432c032dce9841664848c162066be8604039103a1c0ec207b007c32dd699aba10e40e04070403860387c0e42b75a12cc16d20802b2dd19a821034081c0e4619a5872499a4a3a7c1e8e07b107b326fa92b4c1ba608f885ae5999a3038181e074407fda13e80c5c8dee437c21be91abc06b106b3835fc1b9e0d7e02d622d6908f4892f261b0401423e2cca5103c081f022a011540e8c847857249bea8ad921ac40d600d7b199022f58179c05e20763b2868200a16b9661e8a4e0294010240f8a84fa047b22cb816b48dce46af81ae41b6c055155b885508200a16b95ba4875802040205c16ee0e8f475323b1d135e04fa047b211e9165ccbfa122c93145a19047c45ad21b991b9c8d5e06af835fc0db006dc035c836d865da88be048b224bc092c092e2199075542a6015703a6a30664227014c4150e852a045f0cb21536815460802847c447b2a01823d4189463ea89af04f30cb490e320e7703ac01ea81eee0fdb5bad05ae59342c9ec65748c0e072301d1016dc05ba158132c085ad21b991b9c8d5e06af81b601b6c7e6a0a6ca4160f9c85ee42be0377d0fca86b15a4f0401423e2cad508a80455625b0b2e05ad21b991b9c8dcf46af0357c0d6206ae036e037d81b6c0d7b06ef8ca6c654232a245e701789945ca6ed907429fc5376329142d722dbc16ec17ba57a20e2654d9215f00bf40bf60717231fd3ca485a020b50a3f04db81368641088f65852847a84db8136864fa32864f2987088200a16b93d7415b245bfa1ac4149c0a4f06d70a8f83a4a75e874b41c381cbe0e9f07a381ec408028b2e15f002d690f4a86e646e7a15f01abc06b103d421ab81af60a3f3a25326344db813681ddeaa2d0f0b0401423e2c921103c081f022a011540e8809060242011e10d788d7b46af01ac41afe06e906fb0373c206c05ac45ad21cd10b323205063fa168882942cb816b486e646e72373d1abc0d5f035881ab81afe0da7036c036ec0dd206b906db01b800dec0d7b06d70377c641a3230430129b28200a16b964248bce02f1043910a580a4f081b21020102e321b429b02b1c15b49d634230830b90bf40aa744dba9f082a6029f9250eae5102a82ba4117ec09ee14f81d1794dd8c839640a31fc641107b45ba505ae460702db80b742b020bdd0a3f04db813699014785ceef41c21545a1c2a2b6486b10358035ec1bbe29bb6173040142d722938149e052803888c0e47b7c1ca01dcc076a03b4038381db6a64612be25fe63668604039083f6c1fde0ee644d7816218f2410013224a752637609b703c12c7701ff689e618dfa29fd8edc1894b02423dd16b68ffb4b99827983222191a537d8624c196e07de43440355822da04da03c829e7d545a8b5e02be0a7b80fca8481459f828182276051c42850f3f8fdb2624d136e19110f0509db027d027b809ea0ffb43cc23cfd6332752e08f8b133427f027f80e180e5f03d503d680f60076844d781620634407a54fd1a66610a30c682632489db027d027b809ea0f6643c921e6928ee99110c8d2a2390a001893065b814293d1452ed629c84da03c2ac5d509e00792492a2373908c20c2606af8367c2734100116b6855c0e9a874ec492005310e64073fd4ad80a87465b816d114ac0cef0edca4c690128624c6204040058af273210bbc05dc034e234e91a768d3e432c01968196e065e0332033dc1a1c06a0033f0351c1976a85e47d88cee432d03418165c0b5a46e7a1ac41af606f8047b2317d115e0461030486d843c9423dd16b68f6644f309bec177c1911026d064691e9e989303c2a32dc545aa79f4344035580af80b5e08b681ea153dc0b3f0240a44ec140c1d640f350401423e2c4b108a8045502c405c2023c42d6d0c609f1b026a828ec147e09b7026d0c194622285f102f902f9c18dc071c071d83ae81dbe8f9642c403bf90f1aa8a3184981fe513cc0bbe555d0401423e2c3590872043c043d81c640e440e264707252e50e14858818778c400392415703a76c0f2165c0b5a46e72373d1abe06b106db035ec0df00551447b215b062fc2cfc0b5890b94859230fcd80c23dd16b6862504f302ef84f3e99004f0e064443ca4aa2d45af032dc3126057c14f701a201aac0e2e4240a45b4167e0a06089d878b828e4c33d0e0805880ad921ac40d600d7b5ba330c4076b21de91e1e87cd03e403a983af40f9e4ef20a28d849c16202b6486b10358035dc1af60da6037c011e911ecb0925ba309e605df0c2c92c4286e646af035fd76dc1e251dee99004c888a8b5196e189302be0199819fc068803520a1e43ec415703a761cc8184da27984df61d78537d212a408c21dd608028f0643c8ac0f109dc04f003d02b9343ccc1894fa4c10050b5c8947025201d600ec2081705bb83a3d1d2c8749583d81d553cb6855c0e9d8c0f118bc8c5f4277013c00e98b03d1d2f16214373235781afe06dc06fb0c1a41d8e8c5e462fa307c08f88c7f4c09816880c3c0470424b10cc84f30a8b50af82e900ead040142d722938149e052805bf0387c0e220f7707bf03e1808180b7603da21da90ef28f0e42c4056c90d620d7b06cb836980df0047a425c8c0c00f8a8c5e462fac0e41ede855c0e9d8c0f109dc04f0079b23c9913ac0610302720250f2e2624cdac458850dcc8dce46af0357c0db80df606db0b944831c2d6d13cc0bbe137d89e7d323499111516a3dbd16bc0cb70c49815f053dc10ab43dca1114167e08db225707fe07ff8215c600485f0071d839f81d740f5a07bf01fa80fec8fef07d3a32b80ac2093e026e03b7d3ffa04310f5d056c91f2c90360358828fcc674b83c5c8e2e14178f01ff808e2093e17fca5a6c3f64bfc85fec0e0e5fe707fe026e038fc0b10bfc60ffc5bea0ffc2fee4b4e0f5e83ff0bfad22543afa0ffc0fff0b7f228fc148c07fe17c583fd81fee0e3e07eb83fb80f98877153642be04085a085e0657a1965196c8658032d032dc0cc80689068b01a94199e0671066d8355831262fc54357235780d7806e65d9507fe17c6a2adc15760fba57d781ff1165c2edb435e235ed1afc8d5e03588359c1bec0dcf037d02d5918bc8c5f464f148e83ff0458022da2edb435e235e91abc0d5f06fb0361c5f421d6107e3a2cb9752c23dd08f887fe0517813c41e5e8a3e04db013640f008f1e422501145087c04400240a2498122c859a022f04928ad921ac57c1415842fb004dc03b803b6c2b64af81035881ac01af6bb6e1afe86c14361235780d620d67035e01b981bce0dee0358037e8148c0a3f047ba1ff808f488f642320bce829182f43071f03fb80f98877143fe29b2109b20c5e4657a1965196c84d504db03c790cb0065a065b81e010cc80671066d8624c5e8a8ab7055d83ee9089404514220012050a180495459d8167816ac8fc742cc8187863fc2d690b325aba0ac204dc02d622d6929120ee742cc831fd193c317a5e70856124a907fe07fb038f80f98877153642217822c00caf465b21960196e0689068b01a941aac046113db845b424a88f2f47e3a2adc157604f10eb08fba83ff03ffc0bb42f0d077303b5d0ee0076a03b701da01c1c0e8f03b8a32b80ac2093e02c42dd683ff03ffc09b80ff607fb838f81c7e0ebe07af01f041fae07ec07f701f550f9884300216821784d908caf432ca32d9127c04f8032c01968196e06640344834580d4a0ccf03388336c1aac1893176ca1950194e0c7f46fb237dd1bf48d5e03588359c0d7806b00361016200802925e08f905ae43ff0bb100ff885e402f48163416fe86e946eb235780d6206bc037301b0408f488f6423e22cb8117c11aa16ad0401423e245b45d702eba02c4056c90d6206b006bd925e86bfa357972641ff8156e0abb07dd216205cf20f2f4278875841f8e8b2e0e918ba951afe86c146af01ac40d7806b04f6f08f7423e218c15d208d7b574681ac411ae0dcf05ab22cec0b4005a1063fa24590c800917031ca12050892050e092b047c423d2a77c47b411f11af48d7b46af81ac41b0e06e006e782d590b4005a1063fa24590c800508045f012494034854e03048adf97388b9b808c208f6451f013080d789d041af50d7f46af01af0bdbc23dd08f887fe026a828f809b209b6078f21e0108940451421f0110009028926048b2166808bc049246c32361d0d888d5e06af81ac40d5c0d7a035a285388b2047c82fd016642a8415f00c3818a2117e44f20dcc058824a92ab00c5106e946af06bc853f8aca0161c05220523016b90ffc0fff170a0b8b41fee0e3f075f03d780f8207ec07f701f550ee29eba0ad921ac40d600dae17088b1e02d743ffc2d3616fd4b4e016b95c3a2e2147bf83e1c16ec1e3a4f5d104e82d72b8785a74b87209b81dc209b8383a3d7415b2435881ac01b5c112a02d7240d963c41ff80e8284dc0e5105ea02f28b7f84bb026bc0862085f166d05c51195e8659465b232ed0cb0065a065b819780cec0d0e069781a940d0a0cdb06ab034f85b8a093e03ff03ffc5bc88521065701950194e0ff7071f81d041d7c0f5e03e081fb01fdc07d543e6231fd157eaf020ffc0fff16e301f380f98873407cb81e940f6807c6471301f241d4c05610ad921ac40d600d7b051f8100508f888f6423d22cb808c008be05ad210450dcc846c3ff52b285b870af60f11accc83ff03ffc5b3c0ff607fb838fc0e820ebe07af01f041fae07ec07f701f55599898930f5d056c90d6206b006bd836b80dbc27b142ed0b68113cc116d140421ff81ffc04f504f703cf959e03cbe0ffc2c790ff90fff16a981f440fa407d403eb03eb80e28073603aa03d380f6c2ccc4c498b63858f23ebe08f88ffe04f3045b44f682d6a02c02b5e4333090364374a37591abc06b1035e01b980d8208f6423d216b1117c46aa16b6863047ff813d413dc079c43ca2187050448c170306818e50b688a1704b327b687ff82bdc0fa0ad62427a827b80f38ad090f29047c4ccc240d90dd28dd646af01ac40d7806e60360823d908f48b5a446d8124482b4100508f8ad3c440f0207c08a80455073f81d1008f086bc46bda1af91abc06b1035901ba41b9e06f406d7840d816b4992f0a9505ae569ca30395814b4d45a5e870e05972be0823e216440e34075903de03f595ed416b959d489e61690a17d00bea0b2e0296289a823e21b041b9e0b5a42d621668edac10050b5cabd10f5d056c90d620d7b06d701b7859be1f4142ed040d90eb0076116662624c22da2cf5047b2b42023d431fd1afe85a02181060e5045047c47ff01590165c08be02308160116b48e9742b801b99158e0d5e08d4a35fc0c1209165411023683a643ff809ea09ee03a623a5d504486090307016010ae00ac723532ce716732b1e43924b1e43fd410050b5c9eba0ad921ac41b5c2cdd45270293c547c7d0517ac0ec7206d07fe07ff810e40e04070403860387c1c4e8718071d038f90e421fff160d071283ff03ffc2e288caf465b232ed0cb00cb7032f01a9419b60d56069f0b24113b609e60277013c03bc8093e16510b28c0f9c07cc47cf21cd01f2e07a503da01f191c4c07c9075303cdd1e4e85610815056c937d406b1037c1d2d95942c9f83ff01958195c1ff20ffc0fff163c81fe80ff887c503a303ebd1ff607f007b301c901d8e102a081b18d482c40b0f0584e8656049f01ff81ffe2c7903e701f310e680f9703d281ed00f8c8e2603e483a980ac204fa080a840a837d47d265650b1da0a949d6e3e3b07fe07ff813e858dc2c5303eaa3eb817ac6be20802847c43ff0115008aa090e0487839fc0e828744047b2434117ac06bc46bda35f91abc06b106b3837d81b9e06fa05ad231792aae317e178e05e816ff040142d721ff8165c052c15e882d690dcc8dcf46af01ac40d5c0d7b06d7023d908f490e442a52118008540a4f05eb03af8208c2d6d0c6087fe07ff8b0550c080605030301c881d0e07b007c301fe01fec87d643e6a313d195c0561049f01768fa0c1ff81ffe07fa03fe21f140e8c0faf47fd81fc01ecc0724076383e79195c0561049f040a8206c7d064f68116d0314218a5185e060915582c0c86d721488ad9c100508f887fe07ff824f856cc855415cb2ab1156502b02159b011f10ffc0fff15f481f480fa807d5438a01d501e9c07b606570afb416b485ac4597816600b4205a024b106e646af01ba4206c6dfe08f887fe0597014b057a22be015e522c9855f81fb20ffc0e9f07a383d6c1ebc8cae05ad21b991b9e8d5e035881ab80dd20dae081b27b18200a11f10ffc043c043d838fd195c4a1e0ffc2bb94290832b80ca80ca7075f01f041fdc0c7f46fb237dd1abc06b1035e01b580d60a022080288f7423e216b916b491a94373237391b9e852906af0357c0d6206ae06bf81b801af60dae056fa2a3d08c008be0230815d00a720916423d21045124c04f5074ba12050e988501061b9e0c83ff03ffc0f9c07cc47c7a1cd01f2e07a503da01f191c4c07c90753032b80ac21eba0ad922cb816b486b10373237390d600d7b03708371c1abc0d5f036c01ae41b6c054c15b802b7d0aa28550423002fd94f8410050b5c8a5e02970104516fe88de053d011e115ac15e2080287fe07ff8acf80f9c07cc47c7a1cd01f2e07a503da01f191c4c07c9075303e39195c05610b10a56c9165c06e64358835780d600d7b03708371c1afe2b45056fa11e114bc743e0802847c4230022f8082289164236285b8200a11f10ffc0fff15622aca056042b33445701cd955f81d060ffc2b2b4597014b0562c8cae07af01fb158cc3ffc0fa40f4e564907fe07ff81588157e1f560802847c47ff8ac0856328cae158d210f010f612870e292afb55e307fe071f83fb9578c10050b5c91a945ad214a40dcc8dce46e7a35781abe06b1035701b801b5c0adf4547a11800a6c0539038b2ac582d721ff81ffe060807fba3eb9195c46a60b5c87fe02fa83fb90fb88cae029b02cfc0b5890bf536707fe07ff8ab800faa875403db03e7d195c0536059f816b10dcc8dcf46af01ac40dd21036403907fe0597014b055a68cae032a0329c1f748c7f429b037d9151e8d5e0dad040142d7256c9235286b1029481ac01b5c06e10547a2b7d0a6c0539023001d54208c1ff81ffe073907e3a1f411f8c07e503dc838b80eac07a803f0032b80ac2052c0815056c9206c06b106d7054a85adaa77880c4a83d54280cb7542b2a0f55110c4f8200219a10cd2866a432c01968196e0caf0336033ec1a8c067c0350819980d10a85e404a1dcd04732239d55129cc842ee01a711a748d3b469f26a450cb0065a065b81978129c89c608008b5b47ff8a83d47d88cb7033b233b90cf28666067d033f80d1006a20352019600cb4065e065781a280d1c2a7045af090c814aea7ca41b829ee54c308e6543088e78200223dd082c045802a2212050ae20cde4314219781aae45b6080088f74657819b046bc101a16b68668466ba71110cb0065e065301a700d5206a814ef05b485ada2d7814ce0c361522815113ab28cd74e2221978194c06a80c510d164ff9068d8200223dd09e420250ee68239911ce88ce02340a18409029cc8022c06b551f642258855c11f11bec8dfa46af0359c0dcc06c23b0f19110ebd2624cff442ef8f8cca890096c9178428601340855c1868139ea70a0d4a8cb7032c0199819b60cfa067f01a200d4406a40657890c9082c2238268ca84447bca83d0a1804483b090cdb0e802a0c8200232d819de7a6e11ee8cdb067d17278200223dd16b684a00250812881c0e072503a683ab80e90897e433b233b90cb0065a0336019f009028440050304ca82530a258260415110844101a08f8844e5149040051f6211200cec8cef432c032dc195e0cfb06a3019980d1020dc11d7889f924a9d68846d94008318218a10c52861953330664433321960196e06a906a71c358200223dd0c60a9bf4c772a6f50c320cb70e16033e81aac04c0431ca872d140e0c86021d021dc266418c10d100d56223d1c340f0d18ee8e1a0707cc77416b90b700b770bdd07040393025d80b10a64617ec11120db815620802847c421e021ec2a9431fd141e19260ed8855c14cc228d8145e1e7d45ada18c10a6205454f42034590c508629432c030d80c32069c0354a7dd830506398f0b9daa83b6276d90ab804d50e9a874ecf4447ae85146298746fb237e91abc0d67037301b083c424952514204d514a2026dc0a440a3b051f8137009b415b2474781ac40d600d7b023887d6d165c040142d72113816b486e646e7235781abe0d76036c01b700d7229564a60031fd0b440c074869217e416fe8baf055b2a5740898907020e5047c424b0225c8714100508f89ff602481ff58200a11f1089c076c42a6075341db4a94842fd015490aa0841c022221241487431fd0b5c8c074ecc106682ed018082254a4fa11be760a3a1c1c48403504014227040d8202e0ed64291028ec147c0a3f026d026dc2b64876543b221ac40d6006b606bd81b380da00da603708371c1bbe28c6059702d690dcc8dce46af0357c1aec0d7f036c01b700d720d87037f0a4300ed8854c0ea6815490aa08eda420e01111117c0411446f047982d72155051a485d105d7017540baca412167e15da0802847c547da2d180b440916463fa22f83fec7fd60802844e086922ad93734a86202228182409bc07664276014001d9c850a1473a15f01db490e302bca213c226410010ffc1e960c4989eb122da86520354a1aa91aac8658032d032dc0cc8067e06a3832d8113e8601043f8463826a416b9089c0b7f42e502e5821220aa7463fa16882c34044442300adf84ef813c41d9c87664597011f10b5c8b5a4373237391abc0d5f06bf845ad0d720d871457017b9175c05d504ed2236808e81041122d0401423e216b9089c0b9702e502e58139c8aa7441b812402224379d3c4a40560db48db646af0357c1afe0dce0f10900e88700b5a832c032dd431c109024c419d90cf08658065d01a700d520d4f08b6a7a4847ba6469322204a60280032dc31260cf6067d01a201aac04c508b6813290a388440248108be02ce0221c141c124a143e12620800840145ada9e7d47d88b5e04a7819d919dca0dc032c01968195e0cbe02032104810fe0a560208a20bd11bc96ce266a10060d4a707a0bf4a17a11ee9e094467235e859b818540a0c192614ee05a502bca15a82bd43ff810ae284844f311288200a11f108c208ef423702368082289164256029780884107a4f5c8ffe02ed09f605034a7b245ada18c11ffc09af0b8a232bd196c8cbb432c032dc0cbc04f504f7019d81a1c06a5066d835581a7c079e47972624c22da282243068305c0b68863944b30285c097c84e10a390b5b462728069186e050202da273b0095212fa1ffc27ff076f210c40f9490364374a37590dd88d5e03588359c0b1406bc036b01b041acc200e023d2a00847b4237811b60411445d89168200a439108c045e616b6863047ff0405d0bd806e946eb21bb10f948d5e03588359c4d9086bc036083598195e8cb6465da80380cb00cb7032f01a941aac0d3e08b689f6c0c52862853db81f850c320c36031ca18282da43ff815ec057c3a890ffe055b815800abc07ca47db210c410bc26c8476f232bd196c9017427c01960196e06e946eb21bb10d120d160352835581abc06b106b3845b40d7806c106b307584401c07e145831d1482742138028e4463522b05c5209f03b7a080285ae4f91201c8523028fd3c9414711a1c8688432c032dc0d3806a906a7018a53c5a18a20d100d5636c50a6f082323ec4c8d264440cec8cb70c49819600ccc0cfa034401a881aac069c4ec90400447ba2d6d1ffc04d502910137009b409b7076f21e310efc89e613ad075e93c38191a4c8882ef8196e189311f62199819f40cfe034401a880d480d56033b245b40cb00caf034e09d9116bc094f106e0101910fe089f422401205140c051c44cf84ca85ada18c1486405b45388212c40a240a071261a2ff831cc3ff810ae04310b8a21f29195e8cbb42b0019600cbc0676069f046340b1418ce4c9701ac40d8206e5037a037dc0e0227404357235780dac622216b685ae47ff09c8c16fe85d10eb7a16d10dac8daf4603a253c1abc06b202fd012f91bb606be063fa257812be047a43cf244d5188c08da046f8176514dc2d3e0802847c45ada3ff80b800a5a02da2152909620daf425f21ac8094c06be0797223d908f488bf022f125a820028fb132349911033b232dc312606580333033e80d1006a206ab090c8195e116d020321471111c050c3d1508be092504313c39040045ada3ffc0ab81d3b0e9a8738d3af085b4465b814c83c2e8cdb0543a15f83126082e0e7fa754052bc1359091c18940caa26c5442b83ff84dbc07ca4218912882d72158017ac04fa02c70148846ec18ce435881bd01bee169705bfa9b3818bc8c3b29830dee437ca35780d6406ae06d79d6e820022178085a101a1ffc258242ed0178417ac1bea42f302f5c0f9486e94375237590dd88ede46af0357c0d620d6704d781af01b0c0d8f06cf01b181b2c06d2038001b041bee0d66134ea14603126866c466da1960196e0676065b034ed1c6428fc0800847c47ff096c90a440a3b051f01368136e078c43bf298c84b5c8a26028a813c01e5ca66e44af012c012ee26740203232bd196c8658065b8199019ee26780855a227d124c043e048b2117904341120133c1023422004ca8200a10480822846e04ed23158ec1411f116b68ffe1320016d1129e24c6433b233b919de8658032d032dc195e0cbf033601aa4197c067c0333099402156889f449305c80122c87e1422f0161811be11e608008630444701120080ca4bf42090295810fe0bee04ad820bd0c7288af0325065204e7410010d388d3a469f219600cb4065e0332019d80cfc0cbb04bf225382226980a16b68ffe05af012c44b9e851905130145409e00f2e531283ed917fe92d611ee847c431823ff84c008caf432ca32d90cb0065a065b819900cec067e06ad8336c1aac097e53012111408900481448b8245911b40498459d82d380b4a0c7f43f0a19000c728bfe061d064e844fa2638268c10010802a5ed465b8198419de097e44a701019107c088e029a8211d082284b90232022fc13b48c5608f30400447ba11f11ffc0666066d819c819f40cfe0351035584bac8640063fa30f80ca28b3b05a701690122c87e1448b8453c240c18c10ffc0fff031ca2fbc17fc133d497f040047ff0809447d886764677233bd0cb0065a065b832bc197e067c0350819980d1024320203220f8111c05350423a12e421568464046b027690c421f86115e11e61ffc079e42770969c1ffc04da04db81e310efca02511f523ec85ada3ff816bc096604bfa19d919dc8cef432c01968196e0caf033601a100cf806a1033301a2009b409b703c621df90a14040045ada90c84986840645d38223809d2846a2157040042a2a151908420414080d24b144ed828bc0a3004dc4ad3044a0229219910cca8658032d032bc0ce8067c025a842c108008b5b4ed9a934d14cc0b873a95044a05ff8921022943ff81dbc84f20277013c00f3c8f2e528da17e40bf4255c03e521581267c29fc4a720b16023e216b91ffc1d2d46f7237bd0df286fa46af0357c0d640d6706bf81ba41bec0dff06c3835b81afc200e05bfa31fd226aa51f051f01f853cd60fb645a70245908bc059c208305ae457b074b51bdc8def437d235781abe0d6706bf836ec0dd20df606ff81b801afc200e05bfa31fd226aa51f05638309808c2056e454f8ade823e2237c0b4c116108f3040145ada3ff849888ab702b0015780f948fb64e9d874d4399024f70e96a37b91bde86fa46af0357c1ace06ae06bf893d51bb40d7e1007017000c2405b4429902a1d0a5405d044ad0104508dc760a15ec1e173ff30b5b42d723ff81b7606e905bfa17440b689ff90e96a37bd1abe06e0026d01e31089404524332219990cb00cb7065781a6049a6a4d542b8014c4158e0a8742950309808c22b7a1ffc05640b03040042a2a151914cc74560b1c1d2d46f721be51abc06b206bf836bc401c651e129e05de12fd0b16496f04004657833ec231e101a080088f74855a1205111c0440020322538266c74b549341be216b6855c0e9d8646cf4643ff8472e249603e521580147e05ae47ff013701dbc89af029101368136e078c43bf29260492e8af6124da17e446ec2dfe329486b1037a0c0782e8a1a491ada315826aa48b866b28029197405dc04b31c368657a32d90cb00cb703321d7c85ada11c409f4242e42e882d7809b891fe0cc88658068f01a403c7c2aba080088f747ff03ffc1dbc85dc058b09161156e055e07db274ec3a6a1e5c42990785d196e0a8746630199819b61cff4d4b82299195e865c420a01960197404414673019d80d040689034081230091c200b4e7484c08200216b91ffc04da04db81e310efc84b111f6280940cec8cee4677a19600cb40cb70657832fc0cf806a1033301a2048640406444708da90a6a089f4855a17e4108e9720023502dfd0fc2879e4374a1884a2a423dd0c6087fe07ffa375858b0137011ee8b5b47ff03b79480a8ab702af03ed93a761d350f2e216d139900cb703330336c39fe88a64229232bd0cb88449032c032e809028676034b034bc0d2a048c048f013013d6805c80543a15190a620ac602b4858185ada16b91ffc0522051d828f809b409b703c621df9404a23d9118aa8f0447d88676432c01a700b6885c005bfa1ba51abc0d8f06cf23ea91432253826042d6d0cec8cee4677a19600cb40cb70657833ec0d380d46065f019980d101cff02da2253d10bc100116b6a20051d708f0412fe86764677233bd0cb0065a065b832bc19f6069c06a3032f80cf806660344073fc0b68a0dc04a7a0dd8200273210a82069c469d234ed1a7c9d3b032c01968196e065e0332034380cfc0d47065d88860453421fc2034100508f88ffe04af0257c0f3c8620062f237b91bde8d5e06af81ab81afe06d106c38276908dc08da0208a245911760442410d049a049b014683126866c466da1960196e0676069d88e151c4c25fd09809c9d42470ffe04db81df9428444a21ffc05d1026e03b7946fa07ca42b008c8d001c3ff840069cc81005a130112ce094e20470560450f094e043f8227d0890048145030133509948bef43210267c28e43ff80a6a088e044fa42ad108e9720023501f850f3c86210f238c07822c048184938481822d08e787ff029fc46ac800e0802a2813c3b0ffe11918848d0b5c8ffe0ebd012c40fea865511a0825ed094c23304797217e413de0b7f4374a35781bdc05893ff707fe07ff03ffc0cec8cef432c032dc0cd80cfb033301a50303a844802860114909a88bff15750ffe0252812981e5c89ef02c4816b9453a8a5a03090174118be9d791bb505ae47ff012643126991103faa19540b1c04fa0c67264b80d620b7f437a169785ada16b91ffc228003e521488148c0a3f026d026dc0f18877e4ebd01fd517ac2293117f2624d19b6a287065b82dfd1a76416e16b685ae47ff08b990cc88666432c032dc195e069c0677816d1323e85c004a78170416fe897b514821ba512be050006af08af43cf4100116b685ae43ff03ff8454884b004af81e7945748658033b01a081a1c0d26069f85ca910fe2286420322efd0b8404bc032ca32d90cb885c010ab01968196e0cba05bfa19f81aac06810374a5fa913760d5e0517013881bdc05890ccf0f2e8200223dd0ffc0ffe07ff832bc0cd8069c02032727410fe089f445321128133c0448055d212051a4e8a06032d019f026542d6d0b5ca299432c01a700b6885c005bfa1ba51abc0de7180f07fe033b034fc12f6897f44a78bbf82d7217e4450e2dfe08008665433321968196e067c0677813353b7425ee0b1c64ba0800991f44bfa34f90960809a109c152a1ffc22724007040043362336d40ea8658065b819d81a761cc80887221184bfc15d429f41319134419901a1c067e06a3832ed11c474ec0ab81cc80ebf1c5b820022d6d1ffc220203faa8935129e094e02da21a711a748d3b469f274ec0cb0065a065b819780cc80d0e033f0351c19b60cbb0c498101941b8848e1ffc22310260273210d388d3a469da34f93a760658032d032dc0cbc06640687019f81a8e0cdb065d8624c42468400447ba83702a8c84064503021fcf4bc2d6d0b5c86764677233bd0cb0065a065b832bc0cd80cfb034e03518197c066603440624c0b689a9702e002dfd0dd28d5e06c78367910bc21fd082c100111ee8ffe051f028fc09b4078c506e010190824087f052b020bd12b6089f4457811200902845c0797230984e743ff8403c848e080088f745ada18c11ffc05d110d7a17680bc205e203faa1f29436a189310db264693868201e065b819c819ec0cfa034403558098a116d0314218a5439604c0433b219e538588658032f019300c9a0caf034e01a380a3885b4450301710171c048144cba7c400a888546444f010190844125608008b5b47ff8253c129c05b4434e234f90cb0065e033b01a241a2c0cbb04bfa1019108c0544452ba1594159c7c161ffc800e16b68cdb4c4827a59196e0b8f31c90ffe1095a29fc40068ffe10a10848d1ffc1d7a03faa19540b120b5b43ff085a04330894f02da21a710cb00676069f82efc4bfc10010c6087fe07ff03ffc42ac097b433b233b919de8658032d032dc195e0cbf067d833fc0d520d06033301a200d28181d4286011202e8c889f422921351145c087f055d215540c0004064423a18e508d4064103cf226ec09c40620027b03cb918bc86f942911fa48200a3ff812bc095f03cf2188009ec0c5e46f721be51abc06b203570376c1b5e05d94eb7a14e89414100116b6866c466da1960196e0664033b033dc196c0d3b0260225ed0b6885c102580101910fe1f1044cf089f85ada3ff809340936028b0624d0cd88cdb432c032dc0cec0cf7069d816d1129e04c044bda170409b404cd43c6221fc0960408e1ffc07ca44db81df9409021224c49a809409b41e3208008b5b47ff08304148c0a3f026d01e31404a201e03faa8411129e094e02da21a711a748d3b469f274ec0cb0065a065b819780cc80d0e033f0351c197620dc080d0ffe107a8130112f6954644af0257c0a00079e4797218803a5a85d946f7235786edc2d6d0cec8cee4677a19600cb40cb70657833ec0d380d46065f019f00ccc06880e7f816d108008ffe100f01fd50caa0a3f106e08340203418c10ffc04b0088b222380a18089f426a2134509900601464b051c847ba3ff810fe0a560417a227d08900481450301170099a8f2e42fb030983aca301e0802847c45ada16b90c608ffe029802ebc40d407f5432a8148814760a3e051f8136818bc878c46f7237bd0df08d5e06af81ac40d5c0d7f06fb0361c0de80c0742fb017e818fe90d24325082150cec8cee4677a19600cb40cb7065781a700d52067c0e7f816d10c728fb644a78281c0a780b4e0266a1045122c843e0231016702494100116b68ffe1026a253c129c05b4469f274ec0cbc0fb6465d829d8080c87e14258203485ada19b119b68658065b819d81a2c0d3b02da273203b9c130216b6863047ff03ffc177c1e1c0c8d270d01f6c8cb7053b035580fc2916d0314218a50c321c2c031ca13013d680c1604a7016d10d38865803448345814ae15120c6084c04e6425519400434ee1ffc04da04db81e310efca01e3c2308e744732100111ee8b5b445b011643522048142da2732008ca094f0d6a84c084bfa25ed3990869c469d234ed1a7c8658032d032dc0cbc06640330032ecb8dc455c203419b119b68658065b819d81a761cc8323f1fe84c7498938358036b8dbdc18c122da0639430d0c4e865b8199819b67976385805d944af097f832901868314411f11276049c122d1cc812ff0668466b219601974069c033c07320f5f426dc3bf432dc140e0d560c73070642189dfd8ec48edf85d79e4086130c5f8df10916857b1e148553a15b024942ce8f32c23d908f2842508230658065d01aa41a9e70d6082290700537854884d71477820321194240c2ef83222191a465b8199819f40cfe03440355822da08f74318269b40c50862948bc214480a18050d0240a42ad0c72844004cf9c45820c0411831f031f829129e214df10de782d721ff8181c0c0f07af83f6c1fee87ce4291028fc09b804da04db83b990f2087824ebd03fed162e16030c5b07fe07ff87e8d1ebe0fdb07fba3eb90f9c893e02c6028fc09b804da04db83b990f2087824ebd16048f0f19478fcfa397c0f4a893e3e371f97472f01e913bc4093e3e35054c0aa1050602cc91298200a11f10ffc0fff049f07d1c3eec8454022a8243c0e6c8741439a21630147e04dc023ca1ca10d788d7b46bf27d201abc06b106b381d191bec0dcf037d031790b588b5a464f105c83ff03ffc3eda07d203eaa1c500ea807b60e169c1b8f9c07d8d0f7807c942c60637109f004fa03b727d203f841ff83eae1f5b03e081f310ee2858c027c18dc82c4028fc09b819261dad07fe0fa407790202a1f4e03e081ff10f9884fa31b90a3f0c9301ed01d4c0f9e4a60169a84f31f4087ff81c641cee0f7703e8a1f21147e7c5e0ffc1f3943a0a1368136e0e574c82072a8f9ba7c6c71341ff83e2c9f3043f6252b93af404da1e2f040142d721ff83e380ebe03e081f310b18102a0ad921ac40d600dae0dbda4a2c08228867029d0152914b42dfe3e32858c051f999884db81368edc41630c6a41ff81ffe07d203eaa1d500f6c745a10fe265e11ee863047ff03ffc08a488a6448f012050b2c84943d6d0b5b4f7b87b5122da86520354a355938580658065b813010d2c0d3b0e4f0acf820022d6d0c60860c0307030580b68869c469da34f90cb00cb7032f0199019cc0676068701a580d4a0cdb06ab032ec12fe84c04c49845b40c729ec643142193408040420028e2255d0992227e16b686294352a1a991a9e8658032d032e80d380d2e033c016d1159e85c8098104004f6101019082a15a208008b5b4417017208ad42d6d195e069c0f5a85b486eb240a90d6206c13c4306440a391eb208010b5b42e11de184bfa13010964726216b686a546a7a19601974069c033c016d1231a799a0cd08cd6432c032e8195e069c033c04634f36c45b50cb01aa609e8276a12fe84c042580253820344518240c19b119b68cde432c032dc0cbc06a5069d8355c22f86dda0894759e165c154232348cb72157117c0f0b815193ba676aa0d4a8d4f432c032e80d38068d08be054582c10eda85bfa17e4165c79a212fe9cd2098109670e6985448334233590cb00cba065781a700cf01cc80260272744bfc74ec3ba09cc83c2f052e0aa105b4425484c08200a1108154e883b0925040142d722938149e2a3a3126114a3990738e1d1e875543a4a3b1d135e78723a76055c0e641d8184f31d85838681c400e320722070721c911c4c87084f0e07168e64025984bfc697462f431fd1bec8d5e036b1e408358836b80a582a3a31b83a9a11ee863047ff8164054b410050b5c8a4e038881ed10a9486d646d7235780d620d7f0f1095b282850e1685ada18c13c200c170e9205b4826e07728767a10c4ef1435781afe78860862058c0f91047c449d0127848b41ac86d7c296854742798322275c2196e1c1d0c510b2e15b5055c0e9a814c82a2c3ff83ba00b060fc30b160feb117c08b68183409e218a613cc042e02161dfc820021a711a7c8658032f019a0197608e64234040683b4a10c40b183d9e0b181c4a080084064657a32d919768658065b819781a1c06a5066d835581a7c189305ada18c1231a116d02da218a50c50851c43050193431cc16300b1a3e7a0b181e92171e13020b1a1d16089476d216b6863042ae074ec3a6a05464ee9a18140c0c0c4f4ee49c4885ada7278ebc4163476342d6d0ab8767a0b9015120cd09c38432c01a70e64428dc31268628433621960352c12c010fe04064803232ed0cb0065e033b034f8231a647e10fe04b0080d0f0f4ebd077a85870ed682d089168872845285ada19910ccc8658065b81a700d1805b44ecc8a8685ada1dc81c9e07060e9d874d40b689da102c28eda85ada14c43b32750e3a761d350ea1a14c40b688b860a8b05a03a7d055c07ff0112808a48664432c033ec0d200d3704d3a2ab9155e850c02988b3e8218816307cb42d5d168c245a32081c2a134e8cb719fd046108f3093702790738d196e0666066d9a978e958c7f84f3190486af8def84f30624039c684c04c49832dc0cec9ad339ff189336db05600200a15290a928a5b36eb06b103608916857d1d45826a274dc2294697462fc142828e414b0165c2b6e0a62057c02a122d6d1ffe0629489302e3852bc10011ffe1c3a0473a2399082c0468052ba101935a61a2609ac09ae0ee9055c3a7b09ae04db87828203221fc266c1ac80dd016b20d5c44ba13bc42023a281f863a6a055c02988a86835901ba092a418888694747522f88d3b4e63a32dc19b6624e0cc8865819f70d16434621960196e0caf03360624ce7fc13c8e94c31790c40667a0d6237de13cc1cfd4c49a336d196e0d3b39c706180c730df646fba35780d6206bc03581d1482be070710a62189342a2a6a48336430b856fc2798e7ec295820341005225c08f6423d2118011bc10460d528d5646aba1960196e065e0332032d819bc451612de17661abc0d5f03668367c84942818240c199819b645161ffe09760e5f22bd838368ab702b102af80f8c8f9f4e638732039c68cb703330336c352e53f622da051c44e78c4e85ada3ffc16bc053204b3073304abc100116b68cb6067781a3012fe84c04e6b816d1221c85c804230a878200214c812ce0a8744170406820022d6d095004a902032259c2da42a1d13760a5742b309c68d9f0b5b834e234ed1a7c8658065b819780cc80cdb065d914587ff872e438fe3ebe0ac40b0e38370fff0e4b872d00f8c8bd639070b5b47ff87211156e0abe07cfa716d196e0666066d84515195e8cbb432c019780cec0d16069f013010a8a85464299017202da4100116b684b10258016d10954101a16b68fff02ed0720d0bbc05dc02da21a711a768d3e432c032dc0cbc0664066d832ec228a0f9f455f02c3ce0dc3ffc0f8c8562058b9b7f8e3d2176824f8856205871b7f847ba3ffc388c8ab702b102af80f8c8f9f4db68712038b68cb703330336c1aac1c57445321149228a916d0224832bd0c528481432c01828182e087e0673019d812ae13020d180545429902998887423dd0c608666066d81a201aac08a64229245b40c7284490314219340902848e0a3906a54db38d4e82c41c1b864304cc8318219a119ae8658032f01aa40d50116d377f0a760ab10966373710a4446708e68334269ac66b419e04bfc45b431442d6d0d4a8d4f432c032e80d38067831d5058c0f8d0b5b4318219d90cf08658065d01a700d520d4f02da245b40c72860a0c530cb70314a35588b6c1570db943ffc37229bfd45178146036fe84dc076ba27981f5e9bea449f01ba51bac8d5e035881b980d820df702d622d6916761b7407cfa13680ab80788422506d7d0a626e7a36fe8fff02ed028fc09b80ed744d786f9d3126866c466da1960196e0676069d81368136e07884c8f8ef682d7217980bc22dfe1ffe1bbd07d7a26bc0a446f861abc35fe1ffe04da04db81e211dec9b6d0c88864691f3e8cb703390355822da1ac00d3686f1c0b5886e646af035d80db006dc054b8156920d684452e6d063047ff81688167e0c7f43e8219000af80639430c862882d723ffc17ae05e602f083b5d16fe89af0374a37591abc06b1037301b041bee1b8102d622d6916761b7407cfa13680ab8078842250114936be8666429902998196e443a0fa085a102d01299825485b485ad219251b9c8d5f0dfd05ae42f722dfd0ddc8d5e0dd30fff03e326dfd206c86e946eb235780d6206e60360837dc370205ac45ad22cbc344431fe1274049e20ad0522051f9b5e86af01b985ad41005151c8549441b0219c208c45b4314c14e8208c2d180b444a660a62057c087f211240b3c6d7e32221b5832350afe045b88e78334219a90cb00cb70657819b00ccc451622da1472094c0500138f0fff36591a830d4206d5d1bce86f54d309a2a88729a9787ff813701dae89af04db83bd935f01af507d7a6c0c364607c6426d02d6d1ffe07884d9e2624d0cd88cdb432c032dc0cec0d3b0c8fa17700bbc16d21ffe1b2646af037d818fe8c074aa6816b1167605a002d101f411f3e844a02988157008a48664432c034780d200a960aad06f106f70542062fc6c611abc06e606f7016b116b48c5e464f031fd1bee86b12a23040142d72369c0dd20df605bfa31fd180e954d02e6017340b588c5f42d0016880df286b206d781529151c884e14fd1b010cab8b5a82d721b991b9e8d5e035881ba40df00b7f460f0c5f87ff8217c08626b4a080088f7431823ffc3222191a4c49832dc0ccc0cfe03440355822da04da0d55a1e21177c1ad14320018e50a1a051c4503012050890089f443f81320099204d14260212c00cec8406432c0caf8ccc07c6831823ffc09b409b703c423bd93222191a465b819980ce4068806ab06a5c22da0f9f4d53223dd08f88df646fd235781ace06bc037301b080b588b5a459d82d1820ac891702488120508f2850c02240119024ac3ffc09b409b703c42641077b431fd0c9405a2031ca16b1140e06e6428e235780a1806d8036e042ad152e04450ab508f742ae01149114c8449215106581a2d0400434e234ed1a7c8658065b819780cd00cbb047321019107e046521570fff34f105ae47ff817440b6a1a5c432006984136e0ef644d7069dd33a85bf61ffe16fd47ff825d834ce0faf4cf321be10d620dcf34bd06a546a7a19601974069c033c191f87ff811c4333007c6493e010c4d1041bd50d6406e805978b5a885606f487ff811c409b81998076ba67d40f8c89af0218867501f5e97350d160692418fe8df646af01bc4136e66ea0c608fff03250301d09b409b703c423bd90bfc98ee4c7481bc9196e189306af81a201aac0dce08b6818e50b588a0702d1016800a388f9f43e8214300af843fa1bce86f546af01ac81afe0df60374031fd0b588b5a45a38166082b43ffc29fa88f7431823ffc31dc98e9065b8624c0ccc0cfe03440355822da06394603a323c0c9004da05ad21e210dcc8dce46e7a14341abc0d5f03588147122f00d7f06c381ad81af60500050301e51301e048143ce2249820ac845e208309b70cf3237b91bde86f846af0357c0d620df603790373c0de80b5a4cdd82cbc63fc317918be8c3b0cec8301d1bce86f546af01ac81bec06e8063fa32385ad4191818fe85fe46fb23578378c16b91ffe09e60278013b81f5e879443ce226dc337285b50310031791bdc8def437c235781abe06b106fb01bc81b9e06f405ad265b50c7405fe180f047c42d7266791bdc8def437c235781abe06b106bf81ba41bec0d9f06e781bd016fe85ac45ad228f80c241957063fa2d1c20ac8c074248817384e7416b918bc8c5f461f018400c24452a0ffc0fff053f864d00fa207d207d381f500faa87d6071381c500e6a0ea703aa01e981e9c07b503db065290d6206c106e7837980de80df702d622d6909aa04dc026d026dc1dae8788477b265891b5e86b2035f01be4329665ba0c242dfe32d8195718ff047c47ff83278168e0c5e082b23ebd09221904442b88f682d723ffc32ac155607d7a641110ae054a4cab8301d0b9a17fa191e301e1ffe09e60278013b81f5e879443ce2651c18bc8c5f461f194884f3194986d7193c8aab0faf83080c7f8200a37b90df48d5e06b381ab81afc17e90208a10d8117e23da080286b006bd85fa40822843602a5220ec47b464990e1c0e9f07a385808c6742a7c603c10050dd286ec46af0359c0d7806d606b318ca8200a11f12512638e18bc8c5f4309018805bfc2d6d0980897f44a7812c42da41001196c0cef069d863b9231a04c044bfa2538c82c10010cd88cdb4c74a62410cb00cb705db825380cec0cb604bfa259c20346401196e0cdb0c4998fb8677834ec31dc918d0258897f83330336c0d28181d42240199819fc0688034a035582156916d0286174685ada33bc1a76118d088f85b485ada336d31208cb704a7834ec2da410050b5c98dc45270293c0f780f7f253b05ae43ff0635116f40fee4a44a63390d621bd208f898c90c6721ac41b9e11a32b6504014358035ec1b5c17e92519040142d721ff8127e094604a3812900e080726074f01d440eb00759075d03af90ec2081705bb826dc0e9289ae0ad921ac41af60da6036a836b80df0112a4c4383b1d13cc18a70bf88e97828001298311218900c4985c48098086764677a13680cb00cb7074b21aa40ccc0688034a045b4303a850c0a3908f7424d024d8240c19b119b68658065b819d81a76118d098108570296054a862f2317d14760a3e026d030bc0c120e964c392215c2e2888f64657a22bc0cb006820c39a140009e004a6138f18061d2f08f74c2ca1268126c0a27028b014600902866c466da1960196e0676034101a0030ba0e9743080604c0e98895f302b04a60271225ed12be26ee307c97120280013c0094c04c0433b233b919de8658032d032dc0cd80cff0342034180ccc069404e3a1389303a88af04dda143008f2895f023204e9874ba11f11af606d006d301b541b5c06f80272a139118bc8610022f030bc300c181303a6213b80a14095f0c0aa32dc0ccc0cdb034a06075124c0916498a035fd18fe8d5e064f17b5847ba1ff81ffc0fff0855a1205089404402b6f068003431807861f0275d18fe88da262904ee02850257c12fe8676432c033fc0d0809ba09d108570b8a2152508f48659432e211900aea065a065d029f90d0a06810b10a26e80dcc8d5e08b581d310a14095f09d50a3e092a237391abe0d9f023084e4832c06768ba588f78a3304018200a11f10dcc8dcf499e235780d6208bf022f01ab81afe0d7b0208a245910ce046c08f504dc1dcd07fe0bdb038fc1d7c0f5e03e083f5c0fd80fee03fe23cbd0ee2917c434e234ed1a7c8658065b819780cc80cdb065d845141f74962143732373d1abc06b10357035ec225c046111ed04dc2f6906e60b590401422701da01d1e076e03b501d99147c0461059702d690dcc8dce46e7a35781abe06b10366836ec1b3e06e0035b035ec11ec84794212810e1106c041a056da1391158e88df137d0b5b43ff025d82e6217354bb281e651f3c87fc4723817700bbc043102da21a711a748d3e432c019680cbc06640330032ec09b40791420021005089c0461059702d691b9e86b1035b035ec11ec8479423201094087084120203222380960084742a00452847ba1ff8177c118d44f3049dc0e2407cc434e234e91a769730032c01968196e09b70332034381a4c067e066d835580ef4916d026d03c3d2e8c850c0240a42ad08805ca611ee863043ff03ff81ffe051c4503828180c72848142240227d08a484c8055d218004d3c2498855c3ffc24f83ebe1ff68bbe0f9d12791fbf04310b8a23e791976918d432f0d3e844fa1128ade45c9823e442a026641440143e0c7f448b2166408bc4176080088f74220021fc226412060800894e025e01019111c0534089791278200210b896d4100508f88fff04df85c1d08a80455039b2162008f296021af70fff0a1c05a240b1011a20b4201ff81ffe16fc03eaa137076bc1ff82df087c1426e076a83ff05bd52468383a0ffc16a00b67a31d818ee05990a5f840a816b486e646e72373d1abc0d5f035881ab80d900d7b036601be02dbe168a0ff9040142d721ff818bc8c5f43230307816fe85d8060381dc5225c098744db023d9107412ba080285ae43ff05a7c1ebc07ec03b8a1ff12054169642da85ab91abc06ae06bf81b281bec112e0807231fd1b9e86b1026c835ec0d9806f8023d2317918be8c3e05cf8261d085212ea08f886bc0373037b80b588c5e464f031fd1bee93144358824bc0d60112e08f5123f1d1f168a4b4d85a6909b81da209b81dba297e102a0b4b217e4603c16b916fe95a546af035fc1bec100e463fa373d187606b1037c0c5e826e0ee78278016201ffe11a20b41a58107d7410050b5c87fe07ff859bd149c0a4f070f81c441e8e07b643de01f05136e0779428001298253c9546026d0f0e8b342599513ec070d074f01ea42c441eca1ffe07a60a8295768a8281ff82c901628438601c381d3e0f5e43d883d99297684a60b2a81e952a8c04da0f0b125442d721b991b9e933c46af01ac40dd20dae037c0317d18bc86112c57047c42d721ff80b220592038c01c680eb207ec47ef01fc1295c8b5a4859212980dcc8dcf46af01ac40dd20dae037c0317d09b40f174aa301f250c22133c45bfa2ebc0ad82a3a0ffc16040b00038fc1d7c07fc4815161282d622d69168c05a202cc84c5063fc18445bfc100508f8859a084c02a9d08228490083808f682d722cb816b486e646e7a35780d620df6037c0317d18bc861105bfa30eca47452310df086b106e792548abf026dc2b840e47039203b1c1fbe0f064815012982bb80b2e05ad21b991b9e8d5e0358837d81b5c0c7f4af403e792a8c04da0f2305ae4a3b24cf114760b470603a17e421a48b7f45d78152510ce43620c80059902fd02d691b9c8a3e026d0357c0f2286fe0aa3019251f3c8609099e222bc138e86824683a1960196e0caf033601aa419f406a2266915b642cc817e816b48dce451f14da83ff03ff81ffe0664069302ae845345624205415b0435881b041b9e40921b5c06de037081be018be8c5e43048569018fe8df646af01b9892a416b90c3c0c3e061d8301d158e04da02fc82dfd0e080749474b21d31165c04a60aa30257c1d4c852c056da1529115e085704e3a25ed1a0c865a19dd0401423e210e40878087b03842129809b4070a4aa304a1c7134379d0de886f5480aa35780d6206b20aaf072483ff03ffc0fa407d403eaa3eb81c4e071407a703ebd136e0ef64253013680f10954603e3255591bce86f4437aa35780d6206b206fb01be00dd00c5f462f216b116b48c9e29f9154f46e7a1ac40df00c5f4a3d05534603c16b12a642d6a1b9c8dcf46af81ac40de406f80a838c5f820022d6d0bb805de0218816d10d388d3e432c019780cc80676067b832ec12f684b00203221fc113e899e09950401423e216b92a2286b10360837981bee0b2f063fa16880b400c9e05a38301d18bc891642ff217341bdc86f9437d212440b6a0d5e03590359c1b4e0daf06bf02a3908f2842a14fd06f8062fa3179191c0c9e063fa37d91abc06f10603a16b90b9817fa0ffc0fff04ff814040a0405000a7d81f55136e3bda191c31fe11ee8b5b431821ff8295c14b90a5b052ec29ae0ff7071f03f5c1fdc07fc43c021f310bb805de02da234ed196e0cdb06ab012050c728926032504c5018fe859905fd02d691b9c8d5f037f0307c324c468811ee8b5b4318252fc136e078203bd23be81c1e05dc02ef016d11a768cb7066d835580902863944930192826280c7f42fd0c07837a240550d6206f8291907fe0a3b8f5e83ff038fd136e1c220ffc14b2075f03f5ca55c52c1136e1d26295689b71df507fe03f6226dc77dc11f128f2848504930495111ee863043ff01b991b9e86e846af01ac40d640df6037c01bd42918148d071f03fb80ff88481462fa33790cbc0d57031ca1928183e31fe2912521e0b5c8c0e062f8ffb82d7217d0603c23dd0c6089b707832383c18be8481466f219781aae06394325031fd0c8c301e28c6947644db8eef8200a11f1165c0b5a43732373d26788d5e035881ab81afe0d7b06d70245911760411443381525085411ea0ffc0ff707af03fb80ff88780498a040a828a20c7f4a29016b1201c8c9e06bfa31791abc37ba280811f20802847c42d72166417f40b5a4373237391b9e933c46af0357c0d6206ae06bf81bf81b5c09164324a22ec183c041145bfa219c0a74152611ee847c431821ff81ffe04f1091f049d427c60ff7071f038fc1d7c07ae07af01f041fae07ec07f701f550ee28bbe05dd846350f98869c469da34f90b180658065b8197819ee0682068701a800d580cdb067b03558197613ff4280814080902863944930192826280c7f42cc82d690dcc933c46af035fc117c245a0c6087fe07ff8147127d205f803c024fd00c72850d026c0f1e8200a305c24a68645425401650208a8b5a441f01b992520373e0ffc0fff025304a5d24a68c1717df0fff04db813682618077003b403b5d1db6076e077301da81c1c0e8f076781c180ec8876542800162011ee863049dd84e3d19ee867c432c019680d3806a90687845f00a388ed64286814280a1806394240a1100267e4da208008b5b431821ff80cd88cda466da33790cb0065a065b819780d040d0e069f81ab00cfc0cb60340034ec1aae051c48be014340a140ed6431ca26ec182e09c64271222bc170e0956099e01781080c8b5a45d301748111c059404d32263c322c100111ee93504286814280a180481422004de41dac917c48b0034ed1a7c8cb7032f042ad1976088e04cf8101912ac132a0c608ffe07ff84cfc26d006394354a35590cb00cb7066f81a080d340680048fa26ec21ea165608028c1709ab8247d0b280b5a43732373d2678852c06af01ac408c006ae06d70104510ce152a19be8670432c032dc19fe0d0704dd89c6828e234391a1e8658032d032bc19f6069c0354834180d42117c08cb83b5926688c1704e3a22bc2678495208901352080286e646e7a35780d6206ae06bd84a0c47b42d6d0c6087fe07ff818e50c94132b0266a17045f7c1001080288f7421f0110010fe0481420322498107c1314063fa16640bf40b5a4373237391abc0d5f0357036d808228a5b154f047c46fb237e91abc0d67037301b089494166848b423dd0c608bbe05db82eec231a869c469d234ed0d3c8d3e432c01968196e0cba032f019900cec0cf70341034381a4c0d3f035001ab00cfc0cdb067b035580d020cbb097584a6c96cc10010c6087fe07ff838bc0c640f16477d22fbc0a0004a604cb21471099a84ce043f840e90858101a11ee863043ff03ff81ffe12c54280814080a240500031ca383c0ee8848142620112009a289a744bd01800852c1ff81ffe051c495d22fbd0bf08c1702530494d2306850a0e130400447ba4ad10874087702660e0f847ba18c1252e07744285014300a1a09bb0240a18e5182e0645424689c68200a16b9149c0a4f038883d1c1efe0f87094e927e83da22a3922ac1b5a13ee04fc0a391056459b0c7f847ba1298132c84cd494084c5848b216685ad435780d6206ae06d701045086c0a5b0a95043c043d82cb80a580b5a486f85518433810d8208c143085441db9177c1f260ed48bbe0f690fff076ba2ef83e343b6d177c1f221d9e8bbe0f4907fe091a81ff824680401423e21ff81ffe123f026e03d780fd807d542c4049510dcc8dcf46af01ac40d5c0d7f06bd844b811ec847a445f01180122c846c08230916463fa1b091ace37ea165c2d6a11ee8b5b431821ff81ffe051c44e3a460d142c050a050b81205098a06394246812300c8a84ca02e085f8850b048183ff1237828a028b80c4c122e0919848c9246c487609b83afa0ffc04dc0f8304dc1c7f07a2243b1230243b11c122db0f7708e1876a8200223dd11fe048004030101022da86a946ab21960196e06620332034ec2272917c08c68432847ba18c10ac811c008e3a1620241689fa047d03b3d231a869c432c033380d0404e244e3212a045d446281ffe09b7026d047850d5286aa46ab219600cb40cb70341019f8196c0d3b08be046341dae876e076b21d910eca8b2e02960465c16b489c74373237391b9e88af06af0357c0d620dbb0370035ec1b5c0adb423ca2a390ae82b1e1ffe116d43e8a3b6d1df48f16459702ef8176e0bbb08c6a129816b487c8434e2460d1b9e852c032c0257c0d620676069f836b8207488570a9507fe03d703f5c0ee2916d48c6a44106ab41ff8236e917c469da32dc1aac04dc03d703f5c8b6c13700ffc0fff03eaa1f310b100b2e0296021bc16b4854a46e7a1ac46d7424bc48b42cb80a580ada45ad21b811abe373a0b222d6a0b5c87fe07ff817d01fdc87d44603a1620165c06f548320b5a820022d6d170e095602da21019174c05d2044704d4825a040685ada2edc177616d216b68fdb0773245b5176e0bbb08828d56834e21a790cb00cba034101a041376138a16b68bb605dd05b482150411847ba18c10a388a060503812050c728448064b8227d0990269e222e18c21abc37da08f88d7f06fb040391b9e86b106bd811e911ec88da022f0916820022d6d176c0bba0216821780b688406469f2197865dc36b91abc06b106bf837d81b9e403a09b81da60890089f424aa21fc11ac101a18fe8b7f46fba1ac46eb4112044fc100111ee855c088a81149114c84490203221f8240c11b8208c161411be4342080088f7421d021d844fc2878188c19460b982dfe08900406429a02358423c100510cc04350823107f0ab304dc1d1f06140c9304dc1dbd1115222d06304657a32d922068658065b8186488dc253c260418e5194c0a070a3906a506ab018e5194c441a0ca4417e111c444a0ab8088f08a5088e080d07fe067b033f80d48437608008b5b465b033bc1a7604064260212a82da43058314c16d1196e34ee195e9089432c019480d4a18a20ab80531087a2223c08a485454333232dc346431184ed418384e34100111ee855c0298815151a2c868c432c032dc195e066c0333010190902887e114d0cb70ccd052c151f08db0af30479486c047a82a8242506e742ef84bfc42ac098804d144d321434300c1005083208ee0208a16b1217e1aba1bec0dff213905ac423d2373d0d6235ee156c90c442c28236c0b588498437323578362c42f90a7c847506d3a16b11abc1b9a156c8498429f236390d621b560b0805ac485921b990c3c0d5e06fb0c7f82d6242b462f419e819f604c409a30dcf435886f8847ba199819b6429e0880120609028440113f0aba08a50400447ba239d11cc8459045b011a080e41098208c194463fc1bb108228d671acd1061422103739154e8d5f1b6d0cb719b709be09c910740b5d05ae4227017540bac0651455b21440226418c1195e8cb6432c032dc0d4a0d560627a305831cc11a4473411f10db88dba46af0357c0dcc06c00830891686bfa35780dcc41960b9205ca0c93084f08f50ac715b5040142120213855b4100510dc417a0802844e02ac21569085011320bf22dfe165c16a60d641ba20ab085a218ff049e02cd0b5786530639821a04118443849282cc8c7f82e005b48200a11f110f4087b0ab5047c47ff81c500e6c245a08f88f4f038b039bc48b441280ed40e8f081b0ed682d7217b0179e0ea603da0b7f820021ff80ebc07c0080d04014227011e511ec849242370106021c41ff812fc897b44f30bbf82d722f380bc42dfe0ffc0fff04db813701ddc8ecf426621329129e2fbe0dd28dd646af01ac40dcc06c106fb900e8200223dd1ffc075a07ab03de81f9c048142032336d196e32da186c16d20b5c8bc6200f0de7437aa35780d640d7f06fb01ba008f885ac45ad216640b340c7f45a3891685e78b7f8200223dd195e066c020321e840f741206

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 14535 18630 == neg 8 ||| neg 32 ||| neg 76 ||| neg 88 ||| neg 96 ||| neg 106 ||| pos 119 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 76 ||| neg 88 ||| neg 96 ||| neg 106 ||| pos 119 ||| neg 125) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 14535 18630 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 43, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 63, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 3 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 76 ||| neg 88 ||| neg 96 ||| neg 106 ||| pos 119 ||| neg 125)) (b8 : f 8 = true) (b32 : f 32 = true) (b76 : f 76 = true) (b88 : f 88 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b119 : f 119 = false) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 153, 177, 193, 213, 238, 251] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 76 ||| neg 88 ||| neg 96 ||| neg 106 ||| pos 119 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 177/2=88 by decide, show 177%2=1 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 238/2=119 by decide, show 238%2=0 by decide] at ek; simp [b119] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (23, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 23 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b119 : CertH5.Sinz.extAssign p w 119 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (119 : Nat) = CertH5.slot 54 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, false, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b125 : CertH5.Sinz.extAssign p w 125 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b76 b88 b96 b106 b119 b125
