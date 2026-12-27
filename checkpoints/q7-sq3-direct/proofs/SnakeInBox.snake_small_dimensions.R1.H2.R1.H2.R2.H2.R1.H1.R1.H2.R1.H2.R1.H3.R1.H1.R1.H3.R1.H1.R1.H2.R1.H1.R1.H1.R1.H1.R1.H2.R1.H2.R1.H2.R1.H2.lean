import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939850883)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20341569134595))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (.fork (leaf 90718904295555) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 21442020302851)))))) (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (.fork (leaf 1122313) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110511187370117) (leaf 110512261111941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 85221614641283) (.fork (leaf 1155085) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 95118293082253) (.fork (leaf 119691183188135269071143044) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370723237347941498886))) (.fork (.fork (leaf 81605370723245044590043146) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 83418980840614172431630340))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 117110136316053) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615582834823) (leaf 100615985488007))) (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119309428007063) (leaf 101715094446217))))) (.fork (.fork (.fork (leaf 119309428007061) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 10671579283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 52228882915343))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606218076311)) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 123708011454623))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 126945623549545180858433668))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (.fork (leaf 127550160291368085293949090) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128105521160329) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059277) (leaf 130304812884133)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996532878) (leaf 35737416622125)))) (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 106114751733905) (leaf 132504104607913)))))) (.fork (.fork (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195878797998850196) (leaf 1499191))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558553))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (leaf 132990990575935767857922200))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 106115557073053) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 64) (leaf 4362592317))) (.fork (.fork (leaf 4362592305) (leaf 4362575921)) (.fork (leaf 4362575905) (leaf 4362477601)))))) (.fork (.fork (.fork (.fork (leaf 8657575969) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953559225) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856))) (.fork (.fork (leaf 54430859288579) (leaf 124807926014083)) (.fork (leaf 124808731320451) (leaf 1613893))))) (.fork (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 117111478853765) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (leaf 56629748359175)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113812943986823) (.fork (leaf 137221566992417901101244610) (leaf 137221566992414602499211398))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 44535120453701)))) (.fork (.fork (leaf 57729259986953) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 58829174317131)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (.fork (leaf 51132727140421) (leaf 59928820162629)) (.fork (leaf 44535388872717) (leaf 100344827939109294114947140)))))) (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (.fork (leaf 131406606491847) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 132506252353743))) (.fork (leaf 123709085573265) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (.fork (leaf 1744981) (leaf 64327672045589)) (.fork (leaf 102762974726248130400518164) (leaf 141452438435198677238186132))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684))) (.fork (leaf 65427317907527) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (.fork (leaf 48934106505241) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 1810525) (leaf 51132995575837))) (.fork (.fork (leaf 105181121531399715726983196) (leaf 123709890928797)) (.fork (leaf 143871470688569400049107100) (leaf 52232641437727)))))) (.fork (.fork (.fork (.fork (leaf 69825364418591) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 57731139264549))) (.fork (.fork (leaf 59930162520101) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 128108474425541)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 61029808365607))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 1908841) (leaf 57731273269289))) (.fork (.fork (leaf 57731139051561) (leaf 108807751488355205487820840)) (.fork (leaf 132506789404873) (leaf 132506789404841)))))) (.fork (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 132506789159081))) (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (leaf 149916247450678124873384112))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 138005152948451))) (.fork (leaf 138005018599635) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434528969722038816768052) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 69826975162455) (.fork (leaf 65427854778423) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (.fork (leaf 8523833435) (leaf 8255266907))) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114816755)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 68727732084829) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 2089087) (leaf 140204578889967)) (.fork (leaf 140204578889951) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141303419248833)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4227349) (leaf 4243733))) (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4325657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4358447)) (.fork (leaf 4210995) (leaf 4276531)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4243789))) (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (leaf 4342095))))) (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4325725) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4227429))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433))) (.fork (leaf 4211055) (.fork (leaf 4243829) (leaf 4211067)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4243837) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4424077))) (.fork (.fork (leaf 4440461) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4407703))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4538779) (leaf 4440477)) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4522399) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4473257)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4424109) (leaf 4440493))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4407731) (leaf 4440501))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 4473273) (leaf 4424125))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 4407755) (leaf 4440523))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4407763))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (leaf 4440533)))))) (.fork (.fork (.fork (.fork (leaf 4424153) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))) (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4407803) (leaf 4440571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4407807) (.fork (leaf 11543085067) (leaf 11677319179)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 15033524320))) (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 10939924496))) (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 100065222246416)))) (.fork (.fork (leaf 12550537232) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 123154966773776) (leaf 15771762704)))))) (.fork (.fork (.fork (.fork (leaf 131951059927056) (.fork (leaf 16308633616) (leaf 136349106503696))) (.fork (leaf 10201751576) (.fork (leaf 1204259) (leaf 11274616851)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 1532051) (leaf 13422362643)) (.fork (leaf 13825064979) (leaf 1794195))))) (.fork (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 92369177608216) (leaf 10201030680))) (.fork (.fork (leaf 12550602776) (leaf 109961363914776)) (.fork (leaf 10201292824) (leaf 131951596797976)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12214255651)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1532067))) (.fork (leaf 13423108168) (.fork (leaf 14228414548) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 15033720928) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (.fork (leaf 12550733864) (leaf 113260972589096)) (.fork (leaf 11275034664) (leaf 123156577386536)))))) (.fork (.fork (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 136350717116456) (.fork (leaf 11543207980) (leaf 15771992108)))) (.fork (.fork (leaf 131952938975276) (.fork (leaf 136350985551916) (leaf 113261375242286))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 12080472116) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12550848566) (.fork (leaf 113261912113206) (leaf 12214558774))) (.fork (leaf 136351656640566) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 14227767355) (leaf 1531995))) (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (leaf 16107044923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 14228676692) (leaf 1597531))) (.fork (.fork (leaf 15033983072) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 13422649416) (.fork (leaf 131954818023496) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 13825171534) (leaf 13825302606))) (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 136353267253326) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (.fork (leaf 15034179680) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 16643981403))) (.fork (.fork (leaf 16644792440) (leaf 15772418144)) (.fork (leaf 131956428636256) (leaf 16309289056))))) (.fork (.fork (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (.fork (leaf 16644989048) (leaf 113)) (.fork (leaf 97) (leaf 17)))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x8c243fe82a310ff48290016e01fd83aba9afd11851d4741f401d3c3aaa08c2454621ff03a9028ba0ffc07ff0408a1cf9074086cc01b401b740d9e0d6b01dc00f28281e1d7a3a88732a0f3408c241f41be982c301f180f9e077703cd01d3837d2820042f6213b83a0484c70132013280ecc078a01e406fb0282e1ca903c1a74643a52140e0a0b24f1839e40c820ab4853c029d01e190f0e8547022f233ad0d9686cf436600da00e6c03a0032127428190415690dba86e24e4c21b300dac053c029d01cf80e76078643c3a1909064085470316818cc19e803c2428b80aa009fe88fe051107ec0e7d21db00f760bfa03be272650a64733a0fd603bc0a5b073d10a641c9b2a35140e0e4c1ccb8e6d028e10bda8ceb421b01b2d0d9a86cf436601b3806d006f601cc00de807400d82467a00be0060404f64ab5a13b504a01cd3398d0392439321b300d9c03820e0aa1b34675c09510aa60a38421e010d8ab64503839301c710b601cc98df303ec822f23e28278c729e0bda832849e30505906409c9d022f233ad086c06cb4366a0da90d9806ce036b01c0c07040398039300e680e5e0d82467a00be00c7a956b41980094014da15ae305699bc19d70ceb421e010d80d9686cd4cde01b300d9c03980393193681d024f107434131805b803fa392d06dd4b748a4f83fe81ff838f0856a0408a1cf9074086cc01b401b740d9e1c8843e62199c3e741ff80ffe1c7e433381d2c077003ca03af2503c36061e7e0ffa07ff01d301dd80f2e1be407610a2e4df2a13b80a3e07ec03fe01f1ce374306507048ac42db307f601f401d3c0778079a02e6071950ffe1bec0ec7074f0e0c01ff00fec05ed43ff871150c340622030f82309077803e803cd01fec0ec682fc47c501cb10e5a872e486281b300d9c0368036e81c9c07300736039301bac35b8117e0ffc07ff0e10214f00a7407de41de00fa007f0879a03fd81d8d07e087af41ed216c80af4047c0e15210b019d69c084cf28163d298c19bc0af514528c158709c28c4117a096e10c54776033dc28a49c084a6315ea81f400ef01184879a0e0d210b0b6e41fec37f85b620ffe05bc0e04876382f6a0ca10dec0398027d25ead0604072e41b400e801b048507131903bc380f19e5347107fc03fb00fa00f3407fb03ef216c8282e1bf10c1586fb919ee83344335a19bd0cd4066c019c019f406a406b7035994a38216033ad3378145042be15c38a0b85d282ea8503e07a49b030df0878282c318808d8183d28a0781ff436061e8e0ff8074f03fe81ffc37ae8811433381dd8076090b010c307ff0de786f2d0ed804a201d62641417e230660ffe076f03aea2e9c6bd42a3107781b3242c306d44145c9a3b4dac86e281a6c85ce0dd886590320a0d0f412a2215c0d9806ea4375a0e600d9c0368039301cb8154a24da080485ed4128022701a461b104159014ec091c02480545a1b750dbc86e2436601b380dac06cb01b600dd00de6038601c901cf80dae0732039d86b7014048893475fa4cf00c7602fc42c1013b0060005ff01060d6c8db286e1d0b9c324e0bda83284d82209400a9c022a022fa1b750dbc8370437121b300d9c06d3036b01cb00e7c03a2037681bec0708073b068f818fd0bfc02fc41962184836d209d1126b0562069b22400143a198e0a7a0c8642a582a0010ae05ce044a211c804540d2305012179c49b4166c08bc86dd436601c480e2e0d3142cd171f810d021dd0d9686cd4367a1b300d9c036801c101c9c07300736038700e300e4c06eb01c500e80145c8845044826ce904a06c4a065082544552a17990a9c066202b5a124866c41ff40ffe1b2903bfa0f000efa87524333816d8d67c1ffc0ec68d7705172199c36261b1c42b100ac80a76053d0c82a09405e842e9c0bd69b150516a217c15c80c8d04a9044203eb8cd882e783ec812a212f8853c17b506508857042921b30072411ed049b217990cbe063f42ff09d28c828c5882ad21ff8090e05370d7e20fe1098c2a320e9e074e046121fb007d007c703cd00ef0151887fd0d7220b601aee8f3a07a120b70086407f701dd01e580f7e07cd03f901730d17435ac35920a2e414800fb10ff81ad706781ad9812a208a80966514e3108085435a106cb41b521b300dac0736039782200107068ee347688384397a1b5806d40cf010a907fd02c3010c83568851d028d80a400fee03ba03cb01efc0f9a07e603f900f510f5885cc0c8b042e41da610c033bd03cc051721f3c0ff603fa03bb86a610c3415d7435da1af50d7c866a0337019cc0cfa06830339017300934855a485d06a690938049d026116dd8441820ecd18c1f180fd61a7742e501ff00bda83284b7606a0d0628062c044021cd90e6e86cc036700dd00df602544b75215386af408010934855a42f6268fd2e46840302b9816c81dba82c8469715b58d2b210280ae61a7103fe034d4d1ac10090bda83284315018ac11008736439d21ced0d9806d3036b01b2c06e80717039581b88040885eb442ba109808ba85ae025981f7104a884b7321105ed419421730348082fa018a018b0110096ec039b21cdd0e7486cc036701b4c06e806fb0395809510bd6825a06af16ea83fe05c8d040085b20acf0d3483e780f300e9c68de0b644e8e0ff61a31151916e70cf28575c14de5c8e098c074f01de1a2a8bc5067940af415d70b1f055a4cec0688d0b9410e8429b81730cee467f40eee1a1e01fd06744cdfc15690a64029a03f581e09338207c601fd00fb10fbc87af46432173832d410e741a9219a806801a02443ba1b2d0d9e86cc01b401c9c0e6c03a0052e889085400647510ae04aa0cb808678100212690ab485ec4243814dc33b884320c94867990460046203b901db9091485b2033ea19fd0cd40338035d81a9c2bae349e07f4677606a486a7433500ce006680340033f852c0c9341f18cdfc1edc0eda07d201f519b48c8d210f419e086cb4367a5d50337866ea0ab4877b4cdf01e990a3419c101ee2671c0f6e84423235058606742173832d407ba48ae0a708baa021dcb92c1faccda460ad10ee86cb4b791962836600da00e6c06eb0c990657012a466190e6c8737439d21ced0d9806ce036981b580d960374037701cf80db8072b037106629090e199d442ba6621085805ca3253199102f5a17a910ae99940b77210090b36025021311567425e812f86c04172808bc842c0678064792ace992c07d90857443b87828194220f02f54658d19b085ca02e78173832e68877421d81b2d0d9a97540cb101b300d9c072701cc01c9832640aa51121182b0b92865b81f64177c141c26fa0ab4996a03d52146894ac186c0c3807de4459815e80b64353204a0642632981e0a0d9e836a41b401b580740072f32190cf0421b81b2d0d9a86cf41b521b300d9c0368036b01b740730072601d001cbc321864d2324a842c0c98a33c1087a04370365a1b350d9e836a4baa01b300d9c0368036b01b7407300726037580e800e5e190c0c9900951154a151908bb02503215191f01f6264b03252192b322f19162dd915010c8a95678ba505d3c2ea85df62f180802305617250c8d0648108640fb2323c85cc07d9191707d904024c81a1018c324100931a88406320510db4bc515d781ba21bad0dd886cc01b401b580e6c072e03a1819092f600c820b365ce2320a2a020b9816e70aeb8edd82b100ac8699c438c12a417b531e894cd01902185c30d884a20c7ca17345a4c11790dba8a594366016b0c334100931d2064241ce21ced06d006d601c401b880b26841608bf040242f6a0ca10b36045e436f21b7d0d9c0368037d81cc807100593420b0180c082e18d542a1815180a1418ca30ca360a080485ed4a6f8631c040886cb4366a5d500d9806ce039b05e650e1c2b1a0bda8328422f21b750dbc86df41b821b892a02174a036601b3806d006d3036b00db00dfc038001c901cb00e66073e037901bfc0e64070201c400e100e56073b032120c812e4e10b2067a033cd1bde05cf0c4d2094014b484bd032f818f526722b86080485ed41942166c30c88aa5017a209680964032c431920cc00c06056b42c9a085008541886414e00a48295414fd0a460a620ffc07ed44402131842bc17b50ffc07ff02770188c30ea85f703b981fb50ebe84c62ab3187303e3986d83ff01ffc0f2607e243aea1318993c614c461417b50c2e045e436ea5d280d980386058515011a11059b012a20dd10dd686ec436600da00dac06db036e81cd80e5c0743022fa1909064097b008ad040242f6a1ffc309284cb013301d4d098c0443040c04f781de060e50986026202b38095106e886eb436600da00dec0736036781cb80c84978f2f5707ff0bd1860d508861d8e0ffe17a60bd705e840ec694fa429d014f029be18240f050857032120c8110a486cc039601cf8bd84215c065086424190218b40c6608524366060610b9405eb4a7005ea8100215690e58073e067a05ec02f7807fb03bb81f18079807cf01fd01fac0f5e83da43d521f7907e087ad42a3811b40a2e047c015405fa12fbe864e0bf7219a80cfa069601222098029608eec0a8a21a090838041b033601a70289c17b10bda8328435d817bd0bf4241209349505024525cd0093e867d4a580177c04584cfa0bd897d40122219f52f8e866a032381a880d7605ef4273052e81002156904c014b0477600d010d04866a033601a580d461514420e052e8100219f50cfc866a033601a8806a0052e4293a107009a6543a0400849a42ad208900894044b03a320e910e94874742a380aa0a72c17b5159c0ca20e5686d301b80a8b82f6a09f109f49339018102fc829901ffc29f41d8e2e9417542f3705cf066c814f80b9e0a310593049783ff8503c3b1c17b50b36070a038781cd80b2682ca43212180c0b9a15de0804843f021d02048245a58b8727408010d7686bd435f252f50cd4066e0339811ec0cfa06830339058b810145d140778176e4a0785dbc0f9e07aa41e921ddc0f8c03cc01fd01fac2e6c0fb2087a117a0650845d422f25bbd19e005e20b908166c2b2c8642436601b6c0e14071e01c800e6008ac8bef0859012cc095e05eb41742170d0b7694b20e3906cb4367a1b3006d00736296307274395a1b300da6073a2b2d06dd437121b300dac073b2b2d059b0a80856550e6c86cc038901c5c0e7c173a02cd05c8019441009044c11760db606dd1a3516e70b941340810020d010d06866a0337019f40cda048a4236811b02acc8272040507fb2baf05ed418104db842b85bc422f45bb02e3a2a3210a01cda0658863a02f105af8b6d21f792e0a97130b8b8505c1e9459d508f614bd0a6316f3824d20cd10cda866a0337019f40d0610ba0a580127d048c848b411a011f099ac5be10d9806cb01ba0565904a8873b436b01b8808bc845d4675808a8b76c1b740e6c15950b76a52d022f415f8b5fc1b3039b41b750d98565a1fde3ede10a211762b2e0f4a096e025022dd13400f4f06cc03658ceb835da1af50d7c866a0337019cc0cfa06830339052c02db608020ff65b6a2c5c3d520f8e5b6219d62aea0e9e07eb0b0c05a550ffe076342bf011ec297a14c60b4e05afc07a4940e0b6001f790b640d7e41a921a9d0cd4033801a0019fcb4b4505ca5ac12690bd887ff0acf05a9c143e867d433fa42e40cd40338033b00cf00d6c06a702c7215c8057005ef42dd0138c247a8422425d845c82ad217b10abe14b041a0219a80d1c035202792163909c62d960668866d4335019b80cfa06830a580a1f824d20ca10ffe07634b17a565d2cea83344336a19a80cdc067d0341842e82960049f41232122d09540234023e045b80f5e83da412a2152c06e886ec436601b58070407431ad302004101215cc2cd2857d0761a0d490d4e866a019c00d000cfe58ba0ab485ec4b2d058b9068086834335019b80d1c06bd02f7a13482c5a84f3423e0e3d824d215690bd887ff033ea19f90cfe90b90335019b0067007ad419e00d000d0c069e035101aec067403480353852c00bde8ec3456a81348057807de422d8588509e6863c023e015701a00844e0207a4d4808d6049f4291012f105c414b62c320f4a2c2c126a09349621099b042e8093e83404341243000cd4066c034700d18b0d419f50cfe90b9033500ce00d160348027382788a0b9602830d057e4b0ac4cd88a940801093487ff03b1a580807a495d7435da1af50d7c94bd4335019b80ce6023c033e81a0c0ce413aa093f05ed419425038282c83204a5a8513d063015de1471020043ff8100c0ec6857e023d852f4298c15d701e9250382bd415d442d9052d43ef415c805700d574a85a16e80cd414c1433e81add143e866c034114b08675a1b3d06d48368036b00e800e5e24120bd8861b030e05ef824d20b1906a486a7433500ce00680067f0a580091922da14ae024fa12b02b1c861b030e0d4c824d20fc1116602c641a921a9d0cd4033801a0019fc2960024648b6811a824fc359c06a486a741aa2126c04c0066a019c019cc26be0340034581ab40cfe0692013c2352c09168e550273a12e804b8057b21c905b20697016c81c1c8edd4353a356c8b6c4d003d541cf854ec17b506508642419020c600c74031c1add07fe0aac8557d2ab803d2421b010f019d6940e0365a1b350d9e836a436601b3806d006d6036e81c0c07040398039301bac0740072f054e80fe10650956b412800cb10558056b4536a3ab822ec095108ba822a0552951988608254834121a0d0cd8066e035181a7c0a4414b20fd6155a0a7da0f490a781ebe09fa55560bda8328418a050583d141d382aa0154e43b3a531c1da40f41298e1eba07a4953b4217833dd0668866d4335019b80688069601a5054400f5e853c0a0b228dc0c5a045f42270d7c8a9ca14c851c41ebd0a781416451b818b408be844e0a97834d42a5c514210a852aa040084030a90a19a8068006930a580287d0cfc866c034501a5c2a2035f20ab4867d01a201a582a20028242af8a1f8a5b078282012114809660204459702f481002080929f2040b050505ec42fd84d6810021ffc15ce10ce0bd88358035b01aec0bde85ba2983022802ad2130808d453d60bda8328436ea1b890d9806d629d114f008bd044314710200424d2113c045020560bb602464257219f90cd80d0a0bda8328436ea1b89149e06cc036b01e6d0e58073e039d8ad082ad2145c29c288fe0a0508850ab5065f1127032842e6852f90bba14c44a68a33c10d9686cf436600da00e4e03a0042c85ea8194222700bd482f210c50736439da1b300dac06cb0371131c829e0a3881ac252ec35942f7804a88cf010bf05ec41820182817244c882f5c1aed0d7a866a0337019f40d0614b00917022015550a384675a1b3d06d003a0153b049a48a8855a810020cd0068014a70405140e0190218e854c4126922da0246411a049f846120f49290a0a2e43ff81d3c0ec68667016e01ff00778148e0a48217b5065085f602fb80c501b16505a07d0079a1471053a029e00f690f5e87eb03ef229c00b74057a28cb055a43fe81ffc0588074f01de01d8d0fd607de43fe01e6807d007fa43fb035ac05b80a38429d014f007b487af4a352098008ee02444236816e8a34c11f0776414e80a7803da43d7a11f00b8e85df1dd906dd436f20dc10dc486cc036701b4c0dac037401c901cc80e56073b012a21774154a0bd20eee03fa03fd808010bd887fd03ff81ea90ec687c603f581f790ff4829002d9050c1286a03d2430d818700bde86bb435f219a80ce603520339008090ae64e8e0400849a4a15a08a0089e4f8a04008d2e0a1520809089e04ee285310db07a507aa43fe81ff80ffe1406431681d3c0778076343fe00fe10f3403e803fd21fd81ad602dc0a0b23e286c0c19090e6c873b436601b580d9606e20675845e839b20e710d980368036581cb00dee0ceb145713a903e3008010bd8864f49e104fa10c4c0627032981f6d0b6413eb434b21a5d0698869a4335019b006700673019a00d000cfc06ba035604ccc101415690a06855d05010200424d21fac0fbc85b209ee008090668866d4335019b80cfa4df60ae613d8433500d489d1c126906800693024fa4f450cd8067e2175055a43ff00ce80d2e06ab01ae0103d1af882d24236015282ee41bad10be836803678ceb8100215690bd8864f415204ec405048503428b8189c09f6869341a5219a80cdc067d033693aa810021a590d2e866a033600cd00cfc13360405049a42ad24e290938049d026113a282bd02c68100217b10ff603fa03ef216c8271a85ee02bd84e490cd403340101215cc266c8d5d058d067d01a204cd8048c823409ad020042f624d409c0408010bd8937c03fd81f180fd603fa03ef24d400b6402024697217ec6abc1a0c8a941f790b64057b03e3008010934855a42f621fac26be02c642c7a15cc0c0e0202419a219ad0cda866a0336019b80cfa06ae03418127d04c0048b425d009702d5c08010934855a41a921a9d0cd40338019a00d000cfe0202424fa08186794119c1dae4cda0400849a42ad217b1040c026a02f7a1aed0d7a866a0337019f40d06133601232098024fc15690a344c6e0978866a0d0d03284196218dc861417b50614030c064110c30ab507af414e03da8100212690ab487fe024fa0980048c840e02360168905a0862f0bb907ff03b781d750fa68d7a4393a1cad0d9806d3036580dc019e0117a0b0c077703e780801093485ec43fd84c05098e04ca01e201e3c09e6868e4347a0d210cd4066c019c00d000d2e067f08a921569045002a409fd049a42f62193d258212f109772113c099e04f34347a19b00d2e0280427f20c4805404a560c9e832a03f192958100212690c9e92cb415001ef40938049e08ae0441925aa058e42b900ae00b3a059e096524a840cd404f2419a00d000d7602024271884e8969013c91aa24af20d1c868f4335019b01d9086970317086581fd1295833d019f40d2c035202c7a16390b3c02b809528502824d217b10c9e8542031392958100212690ab485ec4327a1838042011100101217bd109003344336a0c480c4e066a0337019f40d2c0683085d0127d0450449a0ab4855e02a380a9094b415690d1e8348433600ce00cf60697033f814090abc0547011c0246887d0457024d6123e42b980860089e04cf02c7213cd0d1c868f4335019b00d54033a035580d7006c0040f424d217b10c9e927842e9017580b46862e02be85ef8166012690bd8864f43ff015f4224a05ef4317017f50b4684ad032d05dc8100212690ab4864f435da1af10d7a91104335019b00cdc042e033e81a380d2c0687034180d2806c804f2468500840083e041e027d816390b1e82b802ce816780a04855e02ad80a900a94048b08b804908093e8656417804bc83fe81ffc0f2407cb21e507eb2477047b02bf05c7890e04418244a842c06a720cd10cd4068e03c121e680fd8122c08b180fa023bc484a0ffa07ff02e7022cc22e087de41f411ff82f620b210b1e857202f7a3b210c1c066a034704f288e0210b008640d4e42c500cd10cd4068e08f4216f090341ffc22ca116c08f321d8d0ffa0cd803f982e9c0bd485eb42f1089383fe81ffc0f0487de41f401e680fd807c701de01d8d0fec07fa48628215023ea0857042991ed829d814f407b487af426702bed09de864715d70328439f01179153a883c126b117008b191e283fe81ffc0eb48cd80fbb078243cd00fa022f0916508b6043140fbc832843ff847380bd485eb42f10177404a886ec48e101b580ebe2c460e4e872b436601b4c06e8071b01b8009510b76116802ee811cc5f641ff419b01fea0400849a42f62454022e88572015c016700b3a059e02c3817bd2316868e4347a19a80cd80334033b00d000d260358035b01b080d8e067b01a101a5c0d8c06ca0101216e809c6119a024fa11f4084484bb0b8f055a4327a0a90050485024267013ed08de0324025720ac00cb60656419300c68307c0801093485ec4279234f009c6030601012399d0cd6866f433600ce00cf806b70359811fd0b7404ba0b8d07fd03ff81d6d19b01f7e0bd8858e4559015f4765c1e090b9c0fc2212c3d4e19da156a0ffa07ff03f3a33603aec1ffc0ec6843b08bd07ff087603a883fe81ffc0f1607b601f020eb119b01df2040085ec41a920d510cd40673019a01aec0d240d4e219910ba093f026022850200424d215692282868e41a4219a80670033401a0019fc040490ba050fa130824fc08010934855a42f62354409e485ef4271815f4060c0d050101216390668866d415c016740b3c066a03370399d0d2c068301a5008f009f6049f4152050282f620860089e04cf02c7213cd0afa068e4347a17bd0cd4066c031701aa8067406ab01b0017f50598040f42de85a3810021aed0d7c866a033981a380ce40d4e01012133c279c08010bd8843201642163d0ae40ec8433501a3809e4860e01080d8c886ba10c81a9c8334433500d4807d0079a21df07e643ae233603bf41ffc0ec690e9145d07fd03bb233601d94439c19b01e0a0f0485ce04598a6f830585ab820120dd10dd686cc01b401b740d9e0f7608bd07aa42ad214680fbc820042f6216c81a5c10c741a920d510cd40673035d81a481aa204f24279a17bd099e221204008cf915b504b701280f5382610a2084400ebf8115045d81a021a0d0cd4066e034701af472ac341c2ad419f50cfe866a019c00cd00d7603481cab05ed42cd890583fe81ffc1022866701d020ec10efe83680367887783fe821dd0d9686cd4367a1b300d9c0368039b02ad10dde03a0025e8360111001fce08ba820808ad048707ba841b420be856602b101f790ffa05e30845a3f083f9c100920f00a2e4841a082020f806dd022e8a8c87cc03edd0d9806da039b0088904f42a760d9806e3037703e087f6410090b3604230213012fd0dde8378436701b4c0e26071a1503040243fe81ffc0ad40811433381cf90fe603b043eea1b300bc606dd06788f9883ff828b9205c85e30179012f4097c07dc03ad20a40209a8ceb4366a1b3d0d9c0368037780e806c041009208c0e7f436601b680dba0cf1044504024203008481cc205ed41942166c0db606dd01c101cd808ba856b422b20a100a0c0642431fa0cb10610073f436701bf4073429460804855a43ff840790ac60a164148014700a3e053703af81d690eac8e9b03aba404c7c143fac1f8407de4201215690ffe0ff4080500ea90a6e100f436601b68088c8406088f07ff07c103b6c0eae8e9a0ead0402480203e200804832842cd8fff820120ca10b360f82436601b6c0dba0382039b011750ad68208022b20a101f300a9b0c7f0a8c4675a10f01f1406cb47cc01b300e6c2a76048412fe0ab487ff02ab00ab00aa60fc207e181d690eae8756429983a6c07548d314366010090b3606f6039b03f11080c041207e621cb50e5c86ce01b401c380718038a02cd0eca84dc82a75064084f6439fa0c700d9c037a09db0f9906510fb91f830fb20fb9032847d501ec90f568e9b03cea33ad1a641b3e0ab4853307b5040242cd81b2c0e2407171f1b05ed4194218a80c56088042d7a1cd90d981c5e0804859b07cf21b30070c0712038b816680b5e85ad418e010982c1c1009065086dd022ea08200658840242cd81cfd07408742436700da00da6038c036781c580408859a021305ad8675a20784dcc1b300dc606ee07bda12fd080c090a0bda859b037700e180e24071707490e8d820121b2c0ddc0204421184bf86788204824d215690b640d2e076e828581afc83524353a19a806700340033f8127d1cc004c207aba14c80a6c0d6b054620f690f5e83d242a9810d819d6843c0365a3ab868140801048c8467050f820283fe81ffc1e9687f343afa199c05b80290149b0ed542990159805680562079b21ff4151882dc0ff507fd03ff83cf4076085b30eb507fd016e00b683eec1ff40ffe07e6416e075c879a22178546412690c9e8edc07812174c05d405d6032901f690b640f1c429f014e80efc87b342bd011f00b8e86b6435ba19a80cd8035203358d7e83cf23c6416941dfa0ffa07ff0219034b81c1c83524353a0d510cd40338033980cf00d5a06bb01b1019fc0d240e5507220116805a885aa42bd8636877003b85093487de41e9216c80af4053c029d01ebd07b4847c0776033dc0b1e83524353a19a806700340033f8398024fc12690ab483344336a19a80cdc067d03418127d0984023404890ab80f050ede05a5078283ef216c873e43a845464166c0e24071702cd0ebb8207a2b6c33f43a241d742a320bd883344339219a80ce6068e035f034141aa217be0b5a8a690b5f020042f620cd00d760aec0405020046a7008090ae6163a0bda8320431fa17f86c1418f02d7c28b905b802900757a12f4097c045e443081b750d9806ee1b010ea60fbd040242cd808110d9686cc036d80e081c68115a0650845e4750a1b75055821420bda859b022f22b2d0dba8a891d230432069ea1a390690866a019c00cd00680067f1a970483097f06cc01c301c480e2e059a02d6a16bd0c2e160e0b4c05b2073e8a2e839f20e810d980368037b01b3c0e5c28a20ddc073e1b0106671c8b0200424d215690864053706970383906a486a64353a0d510cd4066c019c019cc0680068a0355819fc0d240e5e093f066b4337a19b0067006b703598d3e8366085d82ad214cc6a2c1308091682464233808d0095a04ab01012107c726c08010ab485ec46850341405180e360405047b0405055a42f6213c904f0851a026ba15c80bf80b4a0fd638f20400855a42be00b51083c041d02792157c245c1ffc1c080e0d03b1a0b70052038ce09e684d20bdf054b0ad70a380100212690ab48a8001e921e0908640d2e070720d490d4c86a741aa219a80cd80338033980d000d1406ab033f81a48093e84c20245a091908ce02340256812ac040482d2420f815c804f08de509af0ad71ac3055a43ff81d8d05b80290051c02a0007a485370f0507ff0316837c50ac60556015601d8d0bda82dc022f21b750dc486cc036b01ccc0e760642431fa0c2031ec1ffc1bd61d8e0bda8328432e8185831ec0b7005200dce03d5218b81470020042ad217b107a48a80028d01e090a6e043206970374c1b2e020242f7a2b5d09c6035446d884f281002100c099e0d61455004f382ad217b51b42085703d6a18fd0c848308051c00f4915000782429b810c81a5c045e436ea36c10d98041a037701cf81ac28d8041aa2120c0ce603da43490d3d833986928201217b50dba86de436601b380d96037c039601bec040884fc017e2114c09b40a1a0650845e436ea1b890d9806d6039f01cec0658863b0c7f0200435da1af90cd4067301a9019c804048ad702be035ec3bd4359c2f7c36050bda832843ff00c500fda82dc0333821506ba4166c319421504dcc0ca110b212fe19ee0ad61ac30d5a0ab50cf70b1f032842eb80bb017a41ff405b805b70fad05ed4194226e505b8062a042b863f817e234c8397410ac10241ff40cce1fea0ad682aa065906bb435f219a80ce6035203390080104048cf71a33022a0a1d067f419c06a7819c067f81412140d0a2e13ee0bd887fd02f7a18750d76866a0d87055a428d009a0279c080104302276155217b20934855a421903514093e847719d9020042ad2130809168246423d0119c101416e8172434c02ad415690a3404f34279209a0099e2bae190c324e0b981e0a1a5c080a0a7a2e8206d021ce109e0ca2051804dd09e505ec419a219c90cd4067301a901af80590858f42b9015ec2f7c1cb11a3086cc010d085282f6a0c200c7c02fc41800cf8822b045d82b982c8820121cb10e5e86cc036b01b7406d40204443b897181ba01cf81808881102b10b2882ad20a305284114c22fc09800478122e0ab4828c026f84f2836601b7422ec166c08ba86dd436601c480e2e059a0b5d05b215af054e0a1f02004216810bc10142674194423ec2f6c09801234082022ec1009086e043d040904760130048b8201210d80878081219cc876f192b032841de03218192688774365a1b3d0d980368039381cd80bd4888017a50bf906510402419423228197e8463011901198094c04a703b981dad0a76049641b921b9d0d98036801c001cf80e5405ea462f00ca10a5e865e06590402419423218192a0ca642a180a8807b0853b02b5a0e090e0e8384436600da00da606cb037380dc010ee045f41262125d0826048204090c93443ba1b2d0d9e86cc01b401b740e4407270375817a90bd68c1c012a23171097c02b21741032842eb8be2855503231174e0c0342f5a14ec0966317618b88562165b052b061883138185e832842cd814f4174e05ea42f5a0bb018e084a2060ca0e090e0c8707436601b3806d006cb039181b9c10ee05de411d024c819423171174e02a602f5217ad09660c5d443ba1b2d0d9e86cc01b400e080e6c03a002b5a22000cc40cb2143228c6174e05ea462b821dc10be3012065086cb4367a1b3006d00736037580e801100216a080483284231808c8094c04a703b9809480ed4853d024b20dc90dcc86e7436601b3806d00392039f01cc80e0e072a01ce017a90658866202f1015ad0a962a960a4c03bc01942305910ee86cb4367a1b3006d006dd01c101c880e4e0736037580e800bd485eb444000bb0183685dd11110c0705afa0ca10a8602a20ad703284607a150c054404a206038206c2b5c303109460aaa1807032846038217c180885d717510562015901fb05d042a0012a40ca104a00ba702f5217ad0bba04b3012d02f845da40880561c0dc90dce86cc01b401cf80e54039c043905ea81c122e941c2417b50b3608fd0aed05ed42cd817ad072886ce038581c7c05c085bf4303057685d385eb842b819881100224e065086cb4367a0da90d980368036b01c9c0e6c072f02f5220e010e8865f06410ba702f6a0ca10bd485eb4259012cc0bba0bb642f90195c0fae8442043e2117d0d9806de436fa1b8c072406ce01b4023dc0e1606e705d8824a85da211081f64215c08be88801755040242cd81799090c82c00203015dc2c94224d0bc427ea113817ae0e4e872b436601b4c0d960370043b845e83fe82d290924048f03fd217b5065087fe03ff8166c16bc0b84432180c880be407ef43b1210ec10ee86cb436601c280e3c07220393815d80bd685c20bbd0a8c421d821dd0d9686cf436921b3006d006d3036d81b740df4070a038f01c880e4e0736039e01bac0740071d044001ff807f085ea42f5a0ca10b360b5f42a302d902ef415c82f7c16ec08ba859b022b22cd85994216819441009065087fe03ff811080438043e01d601d790ebe0762010221b2d0d9e86cc01b401c9c0dd603a0042d05ea83e38b2d822f210090b3606dd436f21b7d06e086cc036700da00da606cb039180e200e56020442f5a16590574177a0bda8318032120c00285c10090b36064b04db05c2856606cb83fe81ffc165087f34526875f83fe02c0854642c7c04a88374436601c9c0e6c0b100bd505ed4120012f40bd48727439521cad0d980368036980e180e7c0388039d0afe83a1832c8194209510dd486eb437621b3806d006d6039301cb80e860838019022a7440fc2b8d091c07fe057683f8816520c81153a2b360400855a428d0133809de84f341380086004048aeb419a218b80bfa866a0d7f0ae41129057f0bdf020042f6209c009c422620404867743350334825e88f583ff02b801fc4185c215c225108bc86dd436601bb8516419b019d408090ae602180591042e02be058f8100216c80af40a6f454f058f819021909063024120c2e0b0a0d981c9e0bc6045e425fa1b750d981bba05848617064106cc0d97032843ff8150c054403e201d621e710a7c056b41c1228d4383c1ffc07a487fc05550763839101c9c534408010d1c86924335019cc06680354054d0202829f0a478504a17bd06a4866a0d7705ed41942166c0bcc865f113706924339835482b9889d819420c810c740cb2085c057e0b1d05ed4194226e40c848320418e00bf10604032c427d21cf90d981bda0ffe1d8e0ffe045e0ec7040242cd8085008bc86dd436601c480e2e059a0b5b07fe01280299d097a045e436ea1b7906e086cc036701b4c0e7c072303958204414d00fe2057005b202bd058b82f6a0ca10c848a560641031c0b07059b143907fd03fd223090cce08524516a17380d9806ee05268a5c85290320852d212f8516411790b3606de4526037081962153d0c6e031805f908710651028a0c7b04de09e506dd45178a37842b8880836701b4c0e46072b02ef02f4842b81ff40ffc08610408828fc0fda0a380fdd07fd051e01fcc51d4199c110028e2145c8667022f21b750dbe86cc01b401cb00dee28ae049884b20bd70891102307fd0ff50a1a092f085d097f09b9013e220d427d410090bda827c427d213a804e802fc41360204823382468216811ec245c179c25b417a9113c0bd2102e1b9e08be86e741b406df83fe828490a3c02900f4707fd03ff80ec10a3e0eaa06508320432f8179910a60e4a040085ec42c5a0b190c38021802170898822fa1b750dbc86cc036700dd00dda04b604a9040242f6a0ca10b3606dd436f21b7d06e086cc036700da00da606e301ba00df00df80392037901bec0e6406e70395809510bcc85eb432f812cc0964063f4190209290bfc048643192101c080c0427026e0145809f8142a08bc832842cd81b750dbc8370436601b380da6037401c901cc80708025442f32197c0cc4063f42b5a15383194240811e803e803ff026d41fc417b50c3e062205f904160aed079a02ad20ca1130806424190222990c6606cc01ba01cb00e7c025444c5026510a76096a01ed20f4907d8855202d9026700f5a863b0659055a411600a3009ba05ab4289a1abd0ce61a760650845e41b821b4c0708072b017a20968065883300ad705ed419422619060424120a7c081809f505ed42cd8186812e088c142e7017fc0bd4872741ca21cad0d9806ce036980dd00e160370012a215d908a4117e12d6872c436601c9c10f80bd212d2857a07d90936429d814f40a7c03ec42d9025850b960fc2040085ec41942162d06a486a64335019b006680676036380d6810a486cc039f0117906e086d3039580bd10bb408704196215b00b2e065c01002193d079807fb01f820f490f5e83da432b2191808fc05be42370080908ae042e01380422822f210090bda832842cd81b750dbc86df41b821b300d9c0368036981b8c06e8037c037f01cf80de406fb037f81cc80e7a06e701c201cac04a882f44259809680964056b4249a0cb1066005570155018fd09f804864149017f8080c02fc4319219280c3e050a414a04dc83010632817e218dc19641ff811ec0fe2049002580ad708640d2d060302ff864282cb20b290c06061705f90817071105cf044e05ea8201217b50ffc056f0470823150794840702f9823040f1c82b801e32173c119285ea416121c9d0d980e1a080485ed43ff015b40adc07cc446480f91057007ca42e7017a90e4e83944395a1b300d9c06d301ba01c7c06e00254422fa12bc45ac173c0b2485ea445a0388845882309118222ce0ffc0fe20b9c05ea4393a0e510d9806ce01ba01c6c0e3e025442dd811cc0bba16fe06d01caa07e082b807d907fe01fc2173c0bd48727439521b3006d0072c01c4020e02cb4166c0dba072203938117d05e885ea4259817382ef410b810142068395c18fd064085fe0c65020242f7a19c90ce61afa10be09520650885010f906cc0e7d08774365a1b300dba0722017a217a90b9c059b02ef212cc22ec145c2894138c101412690f7c03f2093f05ed419420c500c5418fe0b3606dd03910117d0966177a0804821a021d8204819420e8019640c810cbe0cb206a486a64335019b00d5a06ab02d3a167d0c662162093487eb10c7026809ff066a0d3707c6093f032c422f2207039f4214c1ba4214c06508374039f0095105e40cb20c5a18fe0e7686d60371045e839621b300dba117a096609520d98073e0659049a42f622120093e87e301fa05ef82f621ef40f8417be0bda884042c1a0c700c260c820b36059a0194216b50bc40cb2093487c303f5049f82f6a0c400c3c0bf2080485ed436581cb0104e02044105009b008be82fc437120c300dac073b064105ed42758117905f886e2418101b580e76190a0cbe179a06d486d60e5f06cc0dbb0384436980dc022f41bdd06d006df08bd0202424fa19b50cdc1a0e065087fd03ff0201c0fda07ee43f781ef00fc403320659032843fe819980cce03fc01f001f9c0fe60cb2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2048 code 5479 7526 == neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 124 ||| pos 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 124 ||| pos 126) := by
  have hr := Replay.Compact.run_sound f s0 2048 code 5479 7526 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩⟩, ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 6] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 18] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩, ⟨⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 11, 35] (by decide)), ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩, ⟨(m.upC 4 1 [5, 0, 12] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 2, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [14, 2, 26] (by decide))⟩⟩, ⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)), ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [13, 14] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩⟩, ⟨(m.upC 15 1 [13, 31, 47] (by decide)), ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [18, 0, 48] (by decide)), ⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩⟩, ⟨(m.upC 17 0 [21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)), ⟨(m.upC 17 1 [21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 0 [19, 26, 2] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [22, 26, 2] (by decide)), ⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.sepC 19 (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.upC 19 1 [27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), ⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 28 0 [29, 12, 60] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.pinC 31 0 (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩, ⟨(m.upC 33 1 [35, 41, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 34 1 [35, 38, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)), ⟨(m.upC 35 0 [33, 39, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.upC 36 0 [37, 38, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨⟨(m.sepC 41 (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.upC 42 0 [46, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 0 [40, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 58] (by decide)), ⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩, ⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩, ⟨(m.upC 54 0 [50, 62, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩, ⟨(m.upC 56 1 [60, 48, 40] (by decide)), ⟨(m.upC 57 0 [61, 41, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩, ⟨(m.upC 58 0 [62, 50, 42] (by decide)), ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.pinC 60 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 60 1 (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [44, 28] (by decide)), ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.sepC 62 (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩, ⟨(m.conC 2 (by decide)), (m.bitC 0 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 3 (by decide)), ⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩⟩, ⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 3 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩, ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩, ⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 0 3 (by decide)), ⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩⟩, ⟨(m.bitC 20 0 2 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 3 (by decide)), ⟨(m.bitC 21 0 4 (by decide)), (m.bitC 22 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 22 0 1 (by decide)), (m.bitC 22 0 4 (by decide))⟩, ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩, ⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 37 0 4 (by decide)), (m.bitC 38 0 0 (by decide))⟩, ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 38 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 0 (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩⟩, ⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 45 0 3 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩, ⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 49 0 1 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 51 0 0 (by decide))⟩⟩, ⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 61 0 1 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 1 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 2 1 0 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 5 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩, ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 1 (by decide))⟩, ⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 1 3 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩, ⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩, ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩, ⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩⟩, ⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 35 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 1 2 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 1 (by decide))⟩⟩, ⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 36 1 3 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 1 1 (by decide)), ⟨(m.bitC 38 1 3 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 40 1 2 (by decide)), (m.bitC 40 1 3 (by decide))⟩, ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 43 1 0 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩, ⟨(m.bitC 46 1 0 (by decide)), ⟨(m.bitC 46 1 1 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩, ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 60 1 2 (by decide)), ⟨(m.bitC 60 1 3 (by decide)), (m.bitC 60 1 4 (by decide))⟩⟩, ⟨(m.bitC 62 1 0 (by decide)), ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 25 0 (by decide)), ⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 59 0 (by decide)), (m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 8 1 (by decide)), ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩, ⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 7 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 11 0 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 59 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 59 0 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩, ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 11 0 56 1 (by decide)), ⟨(m.pairC 11 0 59 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 44 1 (by decide)), ⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 47 0 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 59 0 (by decide)), ⟨(m.pairC 16 1 59 0 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩, ⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 59 0 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 59 0 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩⟩, ⟨⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 59 0 (by decide))⟩, ⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 28 1 (by decide)), ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 59 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩, ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 28 0 59 0 (by decide)), (m.pairC 28 1 59 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩, ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 59 0 (by decide)), ⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 0 (by decide)), ⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 59 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩, ⟨(m.pairC 38 0 59 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 0 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 44 1 59 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩, ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 59 0 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 52 0 59 0 (by decide)), ⟨(m.pairC 52 1 59 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 55 0 56 1 (by decide)), ⟨(m.pairC 55 0 59 0 (by decide)), (m.pairC 56 0 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 56 1 59 0 (by decide)), extraU0⟩, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 124 ||| pos 126)) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b124 : f 124 = false) (b126 : f 126 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 87, 120, 142, 155, 193, 214, 248, 252] := by
    by_contra hno
    have : (neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 124 ||| pos 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek
  · rw [show 252/2=126 by decide, show 252%2=0 by decide] at ek; simp [b126] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : assign p 124 = false := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b126 : assign p 126 = false := by
    rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, false, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b38 b43 b60 b71 b77 b96 b107 b124 b126
